/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.ReserveDomain
public import DeGregorio.Stability.Refined.InteriorTerm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The refined nonlocal domain from finite energy and the Hilbert law

The translated Hilbert pairs and sharp primitive Hardy domains control the
velocity remainders. Applying the paper's Young bounds to both signs then
proves absolute integrability of the nonlocal pairings. Together with the
boundary-vector memberships, this gives the differentiated velocity
pairing in refined Lemma 4.2.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Lemma 4.2; supplementary material, Section 8, the splittings (8.16) and (8.18) and the
  Cauchy–Schwarz and Hardy bounds (8.17) and (8.19).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.Hardy
open scoped NNReal

namespace DeGregorio.LinearStability.Refined

/-- The profile factor `Aω` is in `L²` from the completed square and compact
Lipschitz oddness. -/
theorem memLp_profile_product_of_energy
    {L : ℝ} {A AX phi omega : ℝ → ℝ} {K : ℝ≥0}
    (hA : Measurable A) (homega : LipschitzWith K omega)
    (hc : HasCompactSupport omega) (hodd : Function.Odd omega)
    (hphi : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ phi x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ boundaryWeight L A AX phi x)
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L)) :
    MemLp (fun x ↦ A x * omega x) 2 (volume.restrict (Ioo 0 L)) := by
  have hR := memLp_hilbertRemainder_of_energy hA
    homega.continuous.measurable.aestronglyMeasurable hphi hW henergy
  have hq := (memLp_div_id_of_lipschitzWith_zero homega hc hodd.map_zero 2).restrict (Ioo 0 L)
  have hm : MemLp (fun x ↦ x * omega x) 2 (volume.restrict (Ioo 0 L)) :=
    ((continuous_id.mul homega.continuous).memLp_of_hasCompactSupport hc.mul_left).restrict _
  apply ((hR.add (hq.const_mul (11 / 100 : ℝ))).sub
    (hm.const_mul (13 / 10000 : ℝ))).ae_eq
  exact Eventually.of_forall fun x ↦ by dsimp [hilbertRemainder]; ring

private theorem integrable_left_pairing
    {L : ℝ} {v AX omega : ℝ → ℝ}
    (hv : Measurable v) (hAX : Measurable AX) (homega : Measurable omega)
    (hv3 : MemLp (fun x ↦ v x / x ^ 3) 2 (volume.restrict (Ioo 0 L)))
    (hv2 : MemLp (fun x ↦ v x / x ^ 2) 2 (volume.restrict (Ioo 0 L)))
    (hd : IntegrableOn
      (fun x ↦ AX x ^ 2 * stepLeft x * omega x ^ 2 / leftDenominator x) (Ioo 0 L)) :
    IntegrableOn (fun x ↦ v x * AX x * stepLeft x * omega x) (Ioo 0 L) := by
  have hm : Measurable (fun x ↦ v x * AX x * stepLeft x * omega x) :=
    ((hv.mul hAX).mul measurable_stepLeft).mul homega
  apply (((hv3.integrable_sq.const_mul (225 / 8 : ℝ)).add
    (hv2.integrable_sq.const_mul (9 / 80 : ℝ))).add hd).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h := left_young (v := -v x) (a := AX x) (w := omega x) hx.1.ne'
    simpa only [Pi.add_apply, neg_div, neg_sq, neg_mul, neg_le] using h
  · exact left_young hx.1.ne'

private theorem integrable_right_pairing
    {L : ℝ} {v AX omega : ℝ → ℝ}
    (hv : Measurable v) (hAX : Measurable AX) (homega : Measurable omega)
    (hv2 : MemLp (fun x ↦ v x / (x - L) ^ 2) 2 (volume.restrict (Ioo 0 L)))
    (hd : MemLp (fun x ↦ (x - L) ^ 2 * AX x * stepRight x * omega x)
      2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn (fun x ↦ v x * AX x * stepRight x * omega x) (Ioo 0 L) := by
  have hm : Measurable (fun x ↦ v x * AX x * stepRight x * omega x) :=
    ((hv.mul hAX).mul measurable_stepRight).mul homega
  apply ((hv2.integrable_sq.const_mul (27 / 400 : ℝ)).add
    (hd.integrable_sq.const_mul (100 / 27 : ℝ))).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h := right_young (v := -v x) (a := AX x) (w := omega x) hx.2.ne
    simpa only [Pi.add_apply, neg_div, neg_sq, neg_mul, neg_le] using h
  · exact right_young hx.2.ne

/-- Finite energy and the quotient Hilbert law give absolute integrability
of the left primitive pairing. Local origin regularity permits endpoint corners. -/
theorem integrable_left_pairing_of_energy
    {L : ℝ} {A AX phi omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (hAX : Measurable AX) (homega : LipschitzWith K omega)
    (hc : HasCompactSupport omega) (hodd : Function.Odd omega) (hzeroL : omega L = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hphi : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ phi x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ boundaryWeight L A AX phi x)
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L)) :
    IntegrableOn
      (fun x ↦ (u x - hilbertPV omega 0 * x) * AX x * stepLeft x * omega x) (Ioo 0 L) := by
  have hsecond := Calculus.memLp_div_sq_of_contDiffAt homega.continuous hc
    hregular hodd.map_zero hderivzero 2
  have hd := interactionHardyDomain_of_hilbertPV hL homega hc hodd hzeroL hsecond hu hu0
  have hv : ∀ x, HasDerivAt (fun y ↦ u y - hilbertPV omega 0 * y)
      (hilbertPV omega x - hilbertPV omega 0) x :=
    fun x ↦ (hu x).sub (hasDerivAt_const_mul _)
  have hv0 : u 0 - hilbertPV omega 0 * 0 = 0 := by rw [hu0, mul_zero, sub_zero]
  have hq : MemLp (fun x ↦ (hilbertPV omega x - hilbertPV omega 0) / x ^ 1) 2 volume := by
    simpa only [sub_zero, pow_one] using
      (isHilbertPair_div_sub homega hc hodd.map_zero).memLp_right
  have hv2 := memLp_primitive_div_pow (by norm_num : 0 < (1 : ℕ)) hv hv0 hq hL
  have hvm : Measurable (fun x ↦ u x - hilbertPV omega 0 * x) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hv x).continuousAt).measurable
  exact integrable_left_pairing hvm hAX homega.continuous.measurable hd.origin_memLp hv2
    (integrable_left_density_of_energy hAX homega.continuous.measurable.aestronglyMeasurable
      hphi hW henergy)

/-- The reflected Hilbert quotient gives absolute integrability of the right
primitive pairing from the same finite energy and reserve certificate. -/
theorem integrable_right_pairing_of_energy
    {L : ℝ} {A AX phi omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (hAX : Measurable AX) (homega : LipschitzWith K omega)
    (hc : HasCompactSupport omega) (hodd : Function.Odd omega) (hzeroL : omega L = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hphi : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ phi x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ boundaryWeight L A AX phi x)
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L)) :
    IntegrableOn
      (fun x ↦ (u x - u L - hilbertPV omega L * (x - L)) * AX x * stepRight x * omega x)
      (Ioo 0 L) := by
  have hsecond := Calculus.memLp_div_sq_of_contDiffAt homega.continuous hc
    hregular hodd.map_zero hderivzero 2
  have hd := interactionHardyDomain_of_hilbertPV hL homega hc hodd hzeroL hsecond hu hu0
  have hum : Measurable u :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt).measurable
  have hvm : Measurable (fun x ↦ u x - u L - hilbertPV omega L * (x - L)) := by fun_prop
  exact integrable_right_pairing hvm hAX homega.continuous.measurable hd.right_memLp
    (memLp_right_density_of_energy hAX homega.continuous.measurable.aestronglyMeasurable
      hphi hW henergy)

/-- The two primitive pairings and the boundary-vector norms give the velocity
derivative term in `DerivativeDomain`, without the trace-fourth estimate. -/
theorem integrable_velocity_derivative_of_energy
    {L : ℝ} {A AX phi omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (hA : Measurable A) (hAX : Measurable AX) (hphim : Measurable phi)
    (homega : LipschitzWith K omega)
    (hc : HasCompactSupport omega) (hodd : Function.Odd omega) (hzeroL : omega L = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hphi : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ phi x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < boundaryWeight L A AX phi x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L A AX i x / √(boundaryWeight L A AX phi x))
      2 (volume.restrict (Ioo 0 L)))
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * phi x) (Ioo 0 L)) :
    IntegrableOn
      (fun x ↦ transportProfile (-u L / L) u x * AX x * omega x) (Ioo 0 L) := by
  have hW0 := hW.mono fun _ hx ↦ hx.le
  have hb := memLp_boundaryWeight_of_energy hA hAX hphim
    homega.continuous.measurable.aestronglyMeasurable hphi hW0 henergy
  have hl := integrable_left_pairing_of_energy hL hAX homega hc hodd hzeroL
    hregular hderivzero hu hu0 hphi hW0 henergy
  have hr := integrable_right_pairing_of_energy hL hAX homega hc hodd hzeroL
    hregular hderivzero hu hu0 hphi hW0 henergy
  have hR2 : IntegrableOn (fun x ↦ r2 AX x * omega x) (Ioo 0 L) :=
    integrable_mul_of_memLp_div_sqrt hW (hn (1, true)) hb
  have hR3 : IntegrableOn (fun x ↦ r3 L AX x * omega x) (Ioo 0 L) :=
    integrable_mul_of_memLp_div_sqrt hW (hn (2, true)) hb
  apply (((hl.add hr).add (hR2.const_mul (-u L / L + hilbertPV omega 0))).add
    (hR3.const_mul (-u L / L + hilbertPV omega L))).congr
  apply Eventually.of_forall
  intro x
  have hnormal : -u L / L * L = -u L := by
    exact div_mul_cancel₀ _ hL.ne'
  dsimp only [Pi.add_apply, r2, r3, stepRight, transportProfile]
  linear_combination -(AX x * (1 - stepLeft x) * omega x) * hnormal

end DeGregorio.LinearStability.Refined
