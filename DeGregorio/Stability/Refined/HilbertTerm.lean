/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Boundary
public import PDE.Analysis.Fourier.HilbertTransform.MomentCancellation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The first refined velocity term

Equation (8.15) follows from the Hilbert cancellations. Completing the
boundary square produces exactly the first numerator `R₁`; localized Plancherel
then bounds the remaining pairing, with `d₈ = 0.0004`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, equation (8.15) and the estimate with `d₈` after (8.21).
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal

noncomputable section

namespace DeGregorio.LinearStability.Refined

/-- Equation (8.15) as an identity, with its nonpositive square term.
The regularity assumptions permit nonzero endpoint slopes of the vorticity. -/
private theorem integral_hilbert_profile_eq
    {L : ℝ} {omega u A : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hA : MemLp (fun x ↦ A x * omega x) 2 (volume.restrict (Ioo 0 L)))
    (hgc : IntegrableOn (fun x ↦ VelocityMoments.gc L x * omega x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, (-u L / L + hilbertPV omega x) * A x * omega x) =
      (∫ x in Ioo 0 L, hilbertPV omega x * hilbertRemainder A x * omega x) +
        (-u L / L) * (∫ x in Ioo 0 L, r1 L A x * omega x) -
        (11 * Real.pi / 400) * (hilbertPV omega 0 + (7 / 11 : ℝ) * (-u L / L)) ^ 2 := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  let c := -u L / L
  have hzero : omega 0 = 0 := by simpa using hodd.map_zero
  have hp := IsHilbertPair.of_lipschitzWith_compactSupport homega hc
  have hq2 := (memLp_div_id_of_lipschitzWith_zero homega hc hzero 2).restrict (Ioo 0 L)
  have hm2 : MemLp (fun x ↦ x * omega x) 2 (volume.restrict (Ioo 0 L)) :=
    ((continuous_id.mul homega.continuous).memLp_of_hasCompactSupport hc.mul_left).restrict _
  have hB : MemLp (fun x ↦ hilbertRemainder A x * omega x) 2
      (volume.restrict (Ioo 0 L)) := by
    apply ((hA.sub (hq2.const_mul (11 / 100 : ℝ))).add
      (hm2.const_mul (13 / 10000 : ℝ))).ae_eq
    exact Eventually.of_forall fun x ↦ by dsimp [hilbertRemainder]; ring
  have hHA : IntegrableOn (fun x ↦ hilbertPV omega x * A x * omega x) (Ioo 0 L) := by
    apply ((hp.memLp_right.restrict (Ioo 0 L)).integrable_mul hA).congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  have hHB : IntegrableOn (fun x ↦ hilbertPV omega x * hilbertRemainder A x * omega x)
      (Ioo 0 L) := by
    apply ((hp.memLp_right.restrict (Ioo 0 L)).integrable_mul hB).congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  have hHq : IntegrableOn (fun x ↦ hilbertPV omega x * omega x / x) (Ioo 0 L) := by
    apply ((hp.memLp_right.restrict (Ioo 0 L)).integrable_mul hq2).congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  have hHm : IntegrableOn (fun x ↦ hilbertPV omega x * omega x * x) (Ioo 0 L) := by
    apply ((hp.memLp_right.restrict (Ioo 0 L)).integrable_mul hm2).congr
    exact Eventually.of_forall fun x ↦ by dsimp; ring
  have hAi := hA.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hqi := hq2.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hmoment := integral_Ioo_div_id_eq_hilbertPV_zero homega hc hodd hsupport
  obtain ⟨_, hmean, _⟩ := VelocityMoments.coefficient_moments_of_lipschitzWith
    hL homega hodd hsupport (fun _ ↦ rfl) hu hu0
  have hR : (∫ x in Ioo 0 L, r1 L A x * omega x) =
      (∫ x in Ioo 0 L, A x * omega x) +
        (7 * Real.pi / 200) * hilbertPV omega 0 + (49 * Real.pi / 4400) * c := by
    have heq : (fun x ↦ r1 L A x * omega x) =
        (fun x ↦ A x * omega x - (7 / 100 : ℝ) * (omega x / x) +
          (49 * Real.pi / 4400) * (VelocityMoments.gc L x * omega x)) := by
      funext x
      dsimp [r1]
      ring
    rw [heq]
    have hi := hAi.sub (hqi.const_mul (7 / 100 : ℝ))
    change IntegrableOn (fun x ↦ A x * omega x - (7 / 100 : ℝ) * (omega x / x))
      (Ioo 0 L) at hi
    rw [integral_add hi (hgc.const_mul _), integral_sub hAi (hqi.const_mul _)]
    simp only [integral_const_mul, hmoment, hmean, c]
    ring
  have hH : (∫ x in Ioo 0 L, hilbertPV omega x * A x * omega x) =
      (∫ x in Ioo 0 L, hilbertPV omega x * hilbertRemainder A x * omega x) -
        (11 * Real.pi / 400) * hilbertPV omega 0 ^ 2 := by
    have heq : (fun x ↦ hilbertPV omega x * A x * omega x) =
        (fun x ↦ hilbertPV omega x * hilbertRemainder A x * omega x +
          (11 / 100 : ℝ) * (hilbertPV omega x * omega x / x) -
          (13 / 10000 : ℝ) * (hilbertPV omega x * omega x * x)) := by
      funext x
      dsimp [hilbertRemainder]
      ring
    rw [heq]
    have hi := hHB.add (hHq.const_mul (11 / 100 : ℝ))
    change IntegrableOn (fun x ↦ hilbertPV omega x * hilbertRemainder A x * omega x +
      (11 / 100 : ℝ) * (hilbertPV omega x * omega x / x)) (Ioo 0 L) at hi
    rw [integral_sub hi (hHm.const_mul _), integral_add hHB (hHq.const_mul _)]
    simp only [integral_const_mul,
      integral_Ioo_hilbertPV_mul_div_id homega hc hodd hsupport,
      integral_Ioo_hilbertPV_mul_id homega hc hodd hsupport]
    ring
  have hexpand : (∫ x in Ioo 0 L, (c + hilbertPV omega x) * A x * omega x) =
      c * (∫ x in Ioo 0 L, A x * omega x) +
        ∫ x in Ioo 0 L, hilbertPV omega x * A x * omega x := by
    rw [← integral_const_mul, ← integral_add (hAi.const_mul c) hHA]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  change (∫ x in Ioo 0 L, (c + hilbertPV omega x) * A x * omega x) = _
  rw [hexpand, hH, hR]
  change _ = _ + c * _ - _ * (hilbertPV omega 0 + (7 / 11 : ℝ) * c) ^ 2
  ring

/-- The `T₁` estimate in (8.15). Its norm comparison is the localized
Hilbert isometry, and its boundary factor is the logarithmic velocity moment. -/
theorem integral_hilbert_profile_le
    {L : ℝ} {omega u A : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0)
    (hA : MemLp (fun x ↦ A x * omega x) 2 (volume.restrict (Ioo 0 L)))
    (hgc : IntegrableOn (fun x ↦ VelocityMoments.gc L x * omega x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, (-u L / L + hilbertPV omega x) * A x * omega x) ≤
      (1 / 2500 : ℝ) * (∫ x in Ioo 0 L, omega x ^ 2) +
        625 * (∫ x in Ioo 0 L, (hilbertRemainder A x * omega x) ^ 2) +
        (-u L / L) * ∫ x in Ioo 0 L, r1 L A x * omega x := by
  have hc := hasCompactSupport_of_odd hodd hsupport
  have hp := IsHilbertPair.of_lipschitzWith_compactSupport homega hc
  have hzero : omega 0 = 0 := by simpa using hodd.map_zero
  have hq := (memLp_div_id_of_lipschitzWith_zero homega hc hzero 2).restrict (Ioo 0 L)
  have hm : MemLp (fun x ↦ x * omega x) 2 (volume.restrict (Ioo 0 L)) :=
    ((continuous_id.mul homega.continuous).memLp_of_hasCompactSupport hc.mul_left).restrict _
  have hB : MemLp (fun x ↦ hilbertRemainder A x * omega x) 2
      (volume.restrict (Ioo 0 L)) := by
    apply ((hA.sub (hq.const_mul (11 / 100 : ℝ))).add
      (hm.const_mul (13 / 10000 : ℝ))).ae_eq
    exact Eventually.of_forall fun x ↦ by dsimp [hilbertRemainder]; ring
  have hHi := hp.memLp_right.restrict (Ioo 0 L)
  have hyoung : (∫ x in Ioo 0 L, hilbertPV omega x * hilbertRemainder A x * omega x) ≤
      (1 / 2500 : ℝ) * (∫ x in Ioo 0 L, hilbertPV omega x ^ 2) +
        625 * ∫ x in Ioo 0 L, (hilbertRemainder A x * omega x) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hHi.integrable_sq.const_mul _) (hB.integrable_sq.const_mul _)]
    apply integral_mono_ae
      (by
        apply (hHi.integrable_mul hB).congr
        exact Eventually.of_forall fun x ↦ by dsimp; ring)
      ((hHi.integrable_sq.const_mul _).add (hB.integrable_sq.const_mul _))
    filter_upwards with x
    have h := two_mul_le_add_mul_sq (a := hilbertPV omega x)
      (b := hilbertRemainder A x * omega x) (by norm_num : 0 < (1 / 1250 : ℝ))
    norm_num at h
    simp only [Pi.add_apply]
    nlinarith
  have hn := hp.integral_sq_Ioo_le hodd (hilbertPV_even_of_odd hodd) hsupport
  rw [integral_hilbert_profile_eq hL homega hodd hsupport hu hu0 hA hgc]
  have hsq : 0 ≤ (11 * Real.pi / 400) *
      (hilbertPV omega 0 + (7 / 11 : ℝ) * (-u L / L)) ^ 2 := by positivity
  linarith

end DeGregorio.LinearStability.Refined
