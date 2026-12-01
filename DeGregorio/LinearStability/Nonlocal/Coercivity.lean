/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Fourier.HilbertTransform.WeightedCancellation.OriginJet
public import DeGregorio.LinearStability.Nonlocal.Interaction
public import PDE.Spaces.Sobolev.Inequalities.Hardy.PrimitiveDomain
import CAS.ExactTactic

/-!
# Hardy domains and trace-controlled nonlocal coercivity

The interaction identities, profile hypotheses and trace certificate give
weighted coercivity for the De Gregorio equation. Origin-jet regularity supplies
the singular second quotient. Primitive Hardy estimates then derive the velocity
domain and boundary flux conditions from the Hilbert law.

Support length, reference functions and certificate hypotheses remain explicit.
The canonical profile and its numerical verification are supplied by the
application.

## Main results

* `linearEnergy_le_of_hilbertPV_and_trace`: the weighted coercivity (4.35).
* `linearEnergy_hilbertPVVelocity_le_of_origin_jet_and_trace`: the same bound for the normalized
  principal-value velocity, with the Hardy domain derived from an origin jet.

## How it works

Chen, Hou and Huang split the interaction term `I` of (4.7) into interior terms near the origin and
near `x = L` (Sections 4.2.1 and 4.2.2) and a boundary part (Section 4.2.3). By (4.23) to (4.25) the
boundary part is `u_x(0) ⟨ω, g₁⟩ + c_ω ⟨ω, g₂⟩ + u_x(L) ⟨ω, g₃⟩`, where `u_x(0)`, `c_ω` and `u_x(L)`
are themselves moments of `ω`, and (4.30) bounds this sum of three products of moments by
`C_opt ⟨R, ω² φ⟩`; (4.31) collects the result as `I ≤ ⟨A, ω² φ⟩ + C_opt ⟨R, ω² φ⟩`. We prove the
splitting as an identity, `interactionTerm_eq_interior_add_boundary`, bound the interior terms with
`interior_interaction_le`, and bound the boundary form with
`exists_boundary_form_bound_of_trace_lt_sixteen_of_lipschitzWith`, which turns the trace certificate
`tr(X⁴) < 16` into a constant `C < 1`. `linearEnergy_le_of_hilbertPV_and_trace` then adds the
damping term and uses the reserve `R = -D - A - 0.3` to obtain (4.35).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equations (4.23) to (4.25) and (4.30) to (4.35); Section 4.3, the trace bound
  (4.36) with `p = 4`.
-/

/-!
## Weighted coercivity from interaction and trace bounds
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal Topology

noncomputable section

namespace DeGregorio.LinearStability

open VelocityMoments

/-- The two interior terms are absolutely integrable on the singular Hardy domain. -/
theorem integrable_interiorInteractionIntegrands {L : ℝ}
    {omega u omegaBarX chiOrigin chiRight phi : ℝ → ℝ} {K : ℝ≥0}
    (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume : Measure ℝ))
    (hHardy : InteractionHardyDomain L u (hilbertPV omega))
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn (originInteriorIntegrand u (hilbertPV omega) omegaBarX omega phi chiOrigin)
        (Ioo 0 L) ∧
      IntegrableOn (rightInteriorIntegrand L u (hilbertPV omega) omegaBarX omega phi chiRight)
        (Ioo 0 L) := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hA0 := (isHilbertPair_div_sq homega hcompact hodd hsecond).memLp_right.restrict (Ioo 0 L)
  have hA1 := (isHilbertPair_div_sub homega hcompact
    (hsupport L le_rfl)).memLp_right.restrict (Ioo 0 L)
  have hU0 : MemLp (originInteriorCoefficient u (hilbertPV omega)) 2
      (volume.restrict (Ioo 0 L)) :=
    ((hA0.const_mul (1 / 5 : ℝ)).sub hHardy.origin_memLp).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, originInteriorCoefficient]; ring)
  have hU1 : MemLp (rightInteriorCoefficient L u (hilbertPV omega)) 2
      (volume.restrict (Ioo 0 L)) :=
    ((hA1.const_mul (1 / 3 : ℝ)).sub hHardy.right_memLp).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, rightInteriorCoefficient]; ring)
  constructor
  · exact (hU0.integrable_mul hG0).congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply, originInteriorIntegrand]; ring)
  · exact (hU1.integrable_mul hG1).congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply, rightInteriorIntegrand]; ring)

/-- The interior energy density is integrable under the square-integrability
hypotheses used by Young's inequality. -/
private theorem integrable_interiorInteractionCoefficient {L : ℝ}
    {omega omegaBarX chiOrigin chiRight phi : ℝ → ℝ}
    (hphi : ∀ x ∈ Ioo 0 L, phi x ≠ 0)
    (h0 : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume.restrict (Ioo 0 L)))
    (hminus : MemLp (fun x ↦ omega x / (x - L)) 2 (volume.restrict (Ioo 0 L)))
    (hplus : MemLp (fun x ↦ omega x / (x + L)) 2 (volume.restrict (Ioo 0 L)))
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * phi x * omega x)
      2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn (fun x ↦ interiorInteractionCoefficient L omegaBarX chiOrigin chiRight phi x *
      omega x ^ 2 * phi x) (Ioo 0 L) := by
  refine ((((h0.integrable_sq.const_mul (1 / 6 : ℝ)).add
    ((hminus.integrable_sq.add hplus.integrable_sq).const_mul (7 / 1250 : ℝ))).add
    (hG0.integrable_sq.const_mul (3 / 50 : ℝ))).add
    (hG1.integrable_sq.const_mul (625 / 126 : ℝ))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.add_apply, interiorInteractionCoefficient]
  have hp := hphi x hx
  have hxm : x - L ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hxp : x + L ≠ 0 := (add_pos hx.1 (hx.1.trans hx.2)).ne'
  have hx0 := hx.1.ne'
  generalize omegaBarX x = b, chiOrigin x = d, chiRight x = e,
    phi x = p, omega x = w at *
  cas using hp

section WeightedEnergy

variable {L c cEll cOmega : ℝ}
variable {omega u omegaBar omegaBarX chiOrigin chiRight R ubar ubarX phiX : ℝ → ℝ}
variable {K : ℝ≥0}

local notation "φ" => energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX
local notation "A" => interiorInteractionCoefficient L omegaBarX chiOrigin chiRight φ
local notation "D" => dampingCoefficient cEll cOmega ubar ubarX φ phiX
local notation "ℛ" =>
  interactionReserve L cEll cOmega ubar ubarX omegaBarX chiOrigin chiRight φ phiX

/-- The integrated interaction is exactly the two interior terms, the three
boundary moments, and the correction canceled by the sharp interior estimate. -/
private theorem interactionTerm_eq_interior_add_boundary
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume : Measure ℝ))
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) (huL : u L = -c * L)
    (hHardy : InteractionHardyDomain L u (hilbertPV omega))
    (hpartition : ∀ x ∈ Ioo 0 L, chiOrigin x + chiRight x = 1)
    (hprofile : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x ≠ 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hn : ∀ i, IntegrableOn
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight φ i x * omega x) (Ioo 0 L)) :
    interactionTerm L c c u (hilbertPV omega) omegaBar omegaBarX omega φ =
      (∫ x in Ioo 0 L, originInteriorIntegrand u (hilbertPV omega) omegaBarX omega φ chiOrigin x) +
      (∫ x in Ioo 0 L, rightInteriorIntegrand L u (hilbertPV omega) omegaBarX omega φ chiRight x) +
      (hilbertPV omega 0 * (∫ x in Ioo 0 L, g1 omegaBarX chiOrigin φ x * omega x) +
        c * (∫ x in Ioo 0 L, g2 L omegaBarX chiOrigin chiRight φ x * omega x) +
        hilbertPV omega L * (∫ x in Ioo 0 L, g3 L omegaBarX chiRight φ x * omega x)) +
      a3 L * (c + hilbertPV omega L) ^ 2 := by
  obtain ⟨hI0, hI1⟩ := integrable_interiorInteractionIntegrands homega hodd hsupport
    hsecond hHardy hG0 hG1
  obtain ⟨hB, heqB⟩ := integral_boundaryMomentDensity (c := c) (uX := hilbertPV omega) hn
  obtain ⟨hC, heqC⟩ := integral_momentCancellationDensity omegaBarX chiOrigin chiRight φ
    hL homega hodd hsupport hsecond hu hu0 huL hn
  unfold interactionTerm
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦
    interactionIntegrand_eq_interior_moments_cancellation hx huL
      (hpartition x hx) (hprofile x hx))]
  have hs1 := integral_add ((hI0.add hI1).add hB) hC
  have hs2 := integral_add (hI0.add hI1) hB
  have hs3 := integral_add hI0 hI1
  simp only [Pi.add_apply] at hs1 hs2 hs3
  rw [hs1, hs2, hs3, heqB, heqC]

/-- The nonlocal bound from (4.31) and (4.34) follows from Hilbert vorticity and the
six-vector trace certificate. -/
private theorem exists_interactionTerm_bound_of_trace_lt_sixteen
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume : Measure ℝ))
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) (huL : u L = -c * L)
    (hHardy : InteractionHardyDomain L u (hilbertPV omega))
    (hpartition : ∀ x ∈ Ioo 0 L, chiOrigin x + chiRight x = 1)
    (hprofile : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < R x * φ x)
    (hn : ∀ i, MemLp (fun x ↦ numerators L omegaBarX chiOrigin chiRight φ i x / √(R x * φ x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 L))
      (fun x ↦ R x * φ x) (numerators L omegaBarX chiOrigin chiRight φ) momentPairSwap ^ 4) < 16)
    (homegaW : MemLp (fun x ↦ omega x * √(R x * φ x)) 2 (volume.restrict (Ioo 0 L))) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
      interactionTerm L c c u (hilbertPV omega) omegaBar omegaBarX omega φ ≤
        (∫ x in Ioo 0 L, A x * omega x ^ 2 * φ x) +
          C * ∫ x in Ioo 0 L, R x * omega x ^ 2 * φ x := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hphi : ∀ x ∈ Ioo 0 L, φ x ≠ 0 := fun x hx ↦
    (energyWeight_pos (singularKernel_neg hx) (hprofile x hx)).ne'
  have hi := interior_interaction_le hL homega hodd hsupport hsecond hu hu0 huL
    hHardy hphi hG0 hG1
  have hnint := integrable_numerator_moments hW hn homegaW
  have heq := interactionTerm_eq_interior_add_boundary hL homega hodd hsupport hsecond
    hu hu0 huL hHardy hpartition (fun x hx ↦ (hprofile x hx).ne) hG0 hG1 hnint
  obtain ⟨C, hC, hClt, hbound⟩ :=
    exists_boundary_form_bound_of_trace_lt_sixteen_of_lipschitzWith
      omegaBarX chiOrigin chiRight φ R hL hW hn htrace
  have hb := (le_abs_self _).trans
    (hbound omega u (hilbertPV omega) K homega hcompact hodd hsupport (fun _ ↦ rfl) hu hu0 homegaW)
  have hcnorm : -u L / L = c := by rw [huL]; field_simp
  have heqW : (∫ x in Ioo 0 L, omega x ^ 2 * (R x * φ x)) =
      ∫ x in Ioo 0 L, R x * omega x ^ 2 * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by ring
  rw [hcnorm, heqW] at hb
  refine ⟨C, hC, hClt, ?_⟩
  linarith

/-- Paper (4.35), with the nonlocal interaction bound proved. The numerical
hypotheses concern this exact profile weight and its six vectors. -/
theorem linearEnergy_le_of_hilbertPV_and_trace
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume : Measure ℝ))
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) (huL : u L = -c * L)
    (hHardy : InteractionHardyDomain L u (hilbertPV omega))
    (hpartition : ∀ x ∈ Ioo 0 L, chiOrigin x + chiRight x = 1)
    (hprofile : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hreserve : ∀ x ∈ Ioo 0 L, 0 ≤ ℛ x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < ℛ x * φ x)
    (hn : ∀ i, MemLp
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight φ i x / √(ℛ x * φ x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 L))
      (fun x ↦ ℛ x * φ x) (numerators L omegaBarX chiOrigin chiRight φ) momentPairSwap ^ 4) < 16)
    (homegaW : MemLp (fun x ↦ omega x * √(ℛ x * φ x)) 2 (volume.restrict (Ioo 0 L)))
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * φ x) (Ioo 0 L))
    (hdamping : IntegrableOn (fun x ↦ D x * omega x ^ 2 * φ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, D x * omega x ^ 2 * φ x) +
      interactionTerm L c c u (hilbertPV omega) omegaBar omegaBarX omega φ ≤
        -(3 / 10 : ℝ) * weightedEnergy L (1 / 200) (1 / 250)
          chiOrigin chiRight omegaBar omegaBarX omega := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  obtain ⟨C, _, hClt, hinteraction⟩ := exists_interactionTerm_bound_of_trace_lt_sixteen hL
    homega hodd hsupport hsecond hu hu0 huL hHardy hpartition hprofile hG0 hG1
    hW hn htrace homegaW
  have hphi : ∀ x ∈ Ioo 0 L, φ x ≠ 0 := fun x hx ↦
    (energyWeight_pos (singularKernel_neg hx) (hprofile x hx)).ne'
  have hminus := memLp_div_sub_of_lipschitzWith_zero homega hcompact (hsupport L le_rfl) 2
  have hzero : omega (-L) = 0 := by rw [hodd L, hsupport L le_rfl, neg_zero]
  have hplus : MemLp (fun x ↦ omega x / (x + L)) 2 volume := by
    simpa only [sub_neg_eq_add] using memLp_div_sub_of_lipschitzWith_zero homega hcompact hzero 2
  have hA := integrable_interiorInteractionCoefficient hphi (hsecond.restrict _) (hminus.restrict _)
    (hplus.restrict _) hG0 hG1
  exact linearEnergy_le_of_interaction_bound hprofile hreserve hClt.le
    henergy hdamping hA hinteraction

/-- Weighted coercivity for the normalized PV velocity constructed from the input.
The velocity law and the coefficient moment identities are proved. -/
private theorem linearEnergy_hilbertPVVelocity_le_of_trace
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 (volume : Measure ℝ))
    (hHardy : InteractionHardyDomain L (hilbertPVVelocity omega) (hilbertPV omega))
    (hpartition : ∀ x ∈ Ioo 0 L, chiOrigin x + chiRight x = 1)
    (hprofile : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hreserve : ∀ x ∈ Ioo 0 L, 0 ≤ ℛ x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < ℛ x * φ x)
    (hn : ∀ i, MemLp
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight φ i x / √(ℛ x * φ x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 L))
      (fun x ↦ ℛ x * φ x) (numerators L omegaBarX chiOrigin chiRight φ) momentPairSwap ^ 4) < 16)
    (homegaW : MemLp (fun x ↦ omega x * √(ℛ x * φ x)) 2 (volume.restrict (Ioo 0 L)))
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * φ x) (Ioo 0 L))
    (hdamping : IntegrableOn (fun x ↦ D x * omega x ^ 2 * φ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, D x * omega x ^ 2 * φ x) +
      interactionTerm L (-hilbertPVVelocity omega L / L) (-hilbertPVVelocity omega L / L)
        (hilbertPVVelocity omega) (hilbertPV omega) omegaBar omegaBarX omega φ ≤
        -(3 / 10 : ℝ) * weightedEnergy L (1 / 200) (1 / 250)
          chiOrigin chiRight omegaBar omegaBarX omega := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hnormal : hilbertPVVelocity omega L = -(-hilbertPVVelocity omega L / L) * L := by
    field_simp
  exact linearEnergy_le_of_hilbertPV_and_trace hL homega hodd hsupport hsecond
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport homega hcompact)
    (hilbertPVVelocity_zero omega) hnormal hHardy hpartition hprofile hG0 hG1 hreserve hW
    hn htrace homegaW henergy hdamping

end WeightedEnergy

end DeGregorio.LinearStability

end
end

/-!
## Origin jets and singular Hilbert quotients
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis
open scoped NNReal Topology

noncomputable section

namespace DeGregorio.LinearStability

open VelocityMoments

variable {L cEll cOmega : ℝ}
variable {omega omegaBar omegaBarX chiOrigin chiRight ubar ubarX phiX : ℝ → ℝ}
variable {K : ℝ≥0}

local notation "φ" => energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX
local notation "D" => dampingCoefficient cEll cOmega ubar ubarX φ phiX
local notation "ℛ" =>
  interactionReserve L cEll cOmega ubar ubarX omegaBarX chiOrigin chiRight φ phiX

/-- Weighted coercivity for a locally C² perturbation with fixed origin slope.
The second quotient is derived from the origin jet. Endpoint corners are allowed;
the two velocity Hardy primitives and boundary traces are domain hypotheses. -/
private theorem linearEnergy_hilbertPVVelocity_le_of_contDiffAt_and_trace
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hHardy : InteractionHardyDomain L (hilbertPVVelocity omega) (hilbertPV omega))
    (hpartition : ∀ x ∈ Ioo 0 L, chiOrigin x + chiRight x = 1)
    (hprofile : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hreserve : ∀ x ∈ Ioo 0 L, 0 ≤ ℛ x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < ℛ x * φ x)
    (hn : ∀ i, MemLp
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight φ i x / √(ℛ x * φ x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 L))
      (fun x ↦ ℛ x * φ x) (numerators L omegaBarX chiOrigin chiRight φ) momentPairSwap ^ 4) < 16)
    (homegaW : MemLp (fun x ↦ omega x * √(ℛ x * φ x)) 2 (volume.restrict (Ioo 0 L)))
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * φ x) (Ioo 0 L))
    (hdamping : IntegrableOn (fun x ↦ D x * omega x ^ 2 * φ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, D x * omega x ^ 2 * φ x) +
      interactionTerm L (-hilbertPVVelocity omega L / L) (-hilbertPVVelocity omega L / L)
        (hilbertPVVelocity omega) (hilbertPV omega) omegaBar omegaBarX omega φ ≤
        -(3 / 10 : ℝ) * weightedEnergy L (1 / 200) (1 / 250)
          chiOrigin chiRight omegaBar omegaBarX omega := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hsecond := Calculus.memLp_div_sq_of_contDiffAt homega.continuous hcompact
    hregular hodd.map_zero hderivzero 2
  exact linearEnergy_hilbertPVVelocity_le_of_trace hL homega hodd hsupport
    hsecond hHardy hpartition hprofile hG0 hG1 hreserve hW hn htrace homegaW henergy hdamping

end DeGregorio.LinearStability

end
end

/-!
## Deriving Hardy domains and weighted energy production
-/

@[expose] public section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.Hardy
open scoped NNReal Topology

noncomputable section

namespace DeGregorio.LinearStability

/-- The Hilbert law gives all four singular Hardy domain conditions. The second
origin quotient of the vorticity is a weighted hypothesis. -/
theorem interactionHardyDomain_of_hilbertPV
    {L : ℝ} {omega u : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega) (hcompact : HasCompactSupport omega)
    (hodd : Function.Odd omega) (hzeroL : omega L = 0)
    (hsecond : MemLp (fun x ↦ omega x / x ^ 2) 2 volume)
    (hu : ∀ x, HasDerivAt u (hilbertPV omega x) x) (hu0 : u 0 = 0) :
    InteractionHardyDomain L u (hilbertPV omega) := by
  let v : ℝ → ℝ := fun x ↦ u x - hilbertPV omega 0 * x
  let vX : ℝ → ℝ := fun x ↦ hilbertPV omega x - hilbertPV omega 0
  have hv : ∀ x, HasDerivAt v (vX x) x :=
    fun x ↦ (hu x).sub (hasDerivAt_const_mul _)
  have hv0 : v 0 = 0 := by simp only [v, hu0, mul_zero, sub_zero]
  have hq0 : MemLp (fun x ↦ vX x / x ^ 2) 2 volume :=
    (isHilbertPair_div_sq homega hcompact hodd hsecond).memLp_right
  let w : ℝ → ℝ := fun t ↦ u (L - t) - u L + hilbertPV omega L * t
  let wX : ℝ → ℝ := fun t ↦ -hilbertPV omega (L - t) + hilbertPV omega L
  have hw : ∀ t, HasDerivAt w (wX t) t := by
    intro t
    simpa only [w, wX, Function.comp_def, mul_neg_one] using
      (((hu (L - t)).comp t ((hasDerivAt_id t).const_sub L)).sub_const (u L)).fun_add
        (hasDerivAt_const_mul (hilbertPV omega L))
  have hw0 : w 0 = 0 := by simp only [w, sub_zero, sub_self, mul_zero, add_zero]
  have hqL := (isHilbertPair_div_sub homega hcompact hzeroL).memLp_right
  have hqW : MemLp (fun t ↦ wX t / t ^ 1) 2 volume := by
    apply (hqL.comp_measurePreserving (Measure.measurePreserving_sub_left volume L)).ae_eq
    apply Eventually.of_forall
    intro t
    simp only [Function.comp_def, wX, pow_one]
    rw [show L - t - L = -t by cas, div_neg]
    ring
  have hreflect : MeasurePreserving (fun x : ℝ ↦ L - x)
      (volume.restrict (Ioo 0 L)) (volume.restrict (Ioo 0 L)) := by
    have hpre : (fun x : ℝ ↦ L - x) ⁻¹' Ioo 0 L = Ioo 0 L := by
      ext x
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    simpa only [hpre] using
      (Measure.measurePreserving_sub_left volume L).restrict_preimage
        (s := Ioo 0 L) measurableSet_Ioo
  have hwrefl (x : ℝ) :
      w (L - x) = u x - u L - hilbertPV omega L * (x - L) := by
    dsimp only [w]
    rw [show L - (L - x) = x by cas]
    ring
  have hright : MemLp
      (fun x ↦ (u x - u L - hilbertPV omega L * (x - L)) / (x - L) ^ 2)
      2 (volume.restrict (Ioo 0 L)) := by
    have hwm := memLp_primitive_div_pow (by norm_num : 0 < (1 : ℕ)) hw hw0 hqW hL
    apply (hwm.comp_measurePreserving hreflect).ae_eq
    apply Eventually.of_forall
    intro x
    change w (L - x) / (L - x) ^ 2 = _
    rw [hwrefl, show (L - x) ^ 2 = (x - L) ^ 2 by cas]
  have hreflectionLimit : Tendsto (fun x : ℝ ↦ L - x) (𝓝[<] L) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self, id_eq] using
        ((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 L) (𝓝 L)).mono_left
          (nhdsWithin_le_nhds (s := Iio L))).const_sub L
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr hx
  have hrightTrace :
      Tendsto (fun x ↦ (u x - u L - hilbertPV omega L * (x - L)) ^ 2 / (x - L) ^ 3)
        (𝓝[<] L) (𝓝 0) := by
    have ht := ((tendsto_primitive_sq_div_pow_zero 1 hw hw0 hqW).comp hreflectionLimit).neg
    simp only [neg_zero] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro x
    change -(w (L - x) ^ 2 / (L - x) ^ 3) = _
    rw [hwrefl, show (L - x) ^ 3 = -(x - L) ^ 3 by cas, div_neg, neg_neg]
  exact ⟨memLp_primitive_div_pow (by norm_num : 0 < (2 : ℕ)) hv hv0 hq0 hL,
    hright, tendsto_primitive_sq_div_pow_zero 2 hv hv0 hq0, hrightTrace⟩

/-- Local C² regularity and a fixed zero origin slope suffice for the Hardy domain
of the normalized PV velocity; no regularity of the vorticity derivative is needed at `L`. -/
theorem interactionHardyDomain_hilbertPVVelocity_of_contDiffAt
    {L : ℝ} {omega : ℝ → ℝ} {K : ℝ≥0}
    (hL : 0 < L) (homega : LipschitzWith K omega) (hcompact : HasCompactSupport omega)
    (hodd : Function.Odd omega) (hzeroL : omega L = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0) :
    InteractionHardyDomain L (hilbertPVVelocity omega) (hilbertPV omega) :=
  interactionHardyDomain_of_hilbertPV hL homega hcompact hodd hzeroL
    (Calculus.memLp_div_sq_of_contDiffAt homega.continuous hcompact
      hregular hodd.map_zero hderivzero 2)
    (hasDerivAt_hilbertPVVelocity_of_lipschitzWith_compactSupport homega hcompact)
    (hilbertPVVelocity_zero omega)

section WeightedEnergy

open VelocityMoments

variable {L cEll cOmega : ℝ}
variable {omega omegaBar omegaBarX chiOrigin chiRight ubar ubarX phiX : ℝ → ℝ}
variable {K : ℝ≥0}

local notation "φ" => energyWeight L (1 / 200) (1 / 250) chiOrigin chiRight omegaBar omegaBarX
local notation "D" => dampingCoefficient cEll cOmega ubar ubarX φ phiX
local notation "ℛ" =>
  interactionReserve L cEll cOmega ubar ubarX omegaBarX chiOrigin chiRight φ phiX

/-- The linear quadratic energy production is at most `-3/10` times the weighted energy.
The nonlocal interaction bound and the singular velocity Hardy domain are derived.
The certificates concern the exact profile weight, reserve, and six numerators. -/
theorem linearEnergy_hilbertPVVelocity_le_of_origin_jet_and_trace
    (hL : 0 < L) (homega : LipschitzWith K omega)
    (hodd : Function.Odd omega) (hsupport : ∀ y, L ≤ y → omega y = 0)
    (hregular : ContDiffAt ℝ 2 omega 0) (hderivzero : deriv omega 0 = 0)
    (hpartition : ∀ x ∈ Ioo 0 L, chiOrigin x + chiRight x = 1)
    (hprofile : ∀ x ∈ Ioo 0 L,
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0)
    (hG0 : MemLp (fun x ↦ x ^ 3 * omegaBarX x * chiOrigin x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hG1 : MemLp (fun x ↦ (x - L) ^ 2 * omegaBarX x * chiRight x * φ x * omega x)
      2 (volume.restrict (Ioo 0 L)))
    (hreserve : ∀ x ∈ Ioo 0 L, 0 ≤ ℛ x)
    (hW : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 < ℛ x * φ x)
    (hn : ∀ i, MemLp
      (fun x ↦ numerators L omegaBarX chiOrigin chiRight φ i x / √(ℛ x * φ x))
      2 (volume.restrict (Ioo 0 L)))
    (htrace : Matrix.trace (pairedMomentMatrix (volume.restrict (Ioo 0 L))
      (fun x ↦ ℛ x * φ x) (numerators L omegaBarX chiOrigin chiRight φ) momentPairSwap ^ 4) < 16)
    (homegaW : MemLp (fun x ↦ omega x * √(ℛ x * φ x)) 2 (volume.restrict (Ioo 0 L)))
    (henergy : IntegrableOn (fun x ↦ omega x ^ 2 * φ x) (Ioo 0 L))
    (hdamping : IntegrableOn (fun x ↦ D x * omega x ^ 2 * φ x) (Ioo 0 L)) :
    (∫ x in Ioo 0 L, D x * omega x ^ 2 * φ x) +
      interactionTerm L (-hilbertPVVelocity omega L / L) (-hilbertPVVelocity omega L / L)
        (hilbertPVVelocity omega) (hilbertPV omega) omegaBar omegaBarX omega φ ≤
        -(3 / 10 : ℝ) * weightedEnergy L (1 / 200) (1 / 250)
          chiOrigin chiRight omegaBar omegaBarX omega := by
  have hcompact := hasCompactSupport_of_odd hodd hsupport
  have hHardy := interactionHardyDomain_hilbertPVVelocity_of_contDiffAt hL homega hcompact
    hodd (hsupport L le_rfl) hregular hderivzero
  exact linearEnergy_hilbertPVVelocity_le_of_contDiffAt_and_trace hL homega hodd
    hsupport hregular hderivzero hHardy hpartition hprofile hG0 hG1 hreserve hW hn htrace
    homegaW henergy hdamping

end WeightedEnergy

end DeGregorio.LinearStability

end
end
