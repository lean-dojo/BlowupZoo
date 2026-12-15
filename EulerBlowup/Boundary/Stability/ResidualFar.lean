/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualFarTerms
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The jet-corrected lower order part of the residual away from the origin

## Motivation

The lower order part of the residual difference is a product of the velocity difference of the
two profiles with derivatives of the truncated profile. Away from the origin the profile
decays, but the weights of the energy grow and are singular on the axis. Is this part small in
every norm `Xᵢ` there? (step 4 of the Euler outline, the comparison of Part I, Sections 6.4.5
and 6.4.9; question `bb-euler`)

## The idea

Beyond `|x| = 1/2` the jet-corrected lower order part `F̄_R - Σₖ jₖ F̄_{χ,k}` of the residual
difference (`residualLowerCorrected`) is a sum of products of the velocity difference
`δū = u(Ψ̄) - ū`, its gradient, the rate difference and the wall factor `r⁻⁴ - 1` with
derivatives of the truncated profile, and of the jets with the ranges `F̄_{χ,k}`. The velocity
comparisons of the profile (the fields `profileVelocity`, `profileVelocityHolder`) control
`δū` pointwise relative to the axes and its gradient in the two-point forms, and the profile
derivatives decay, so the far part `(1 - ζ) R'`, `ζ = radialCutoff (1/2)`, is `O(δ + ν^{-γ})`
in every norm `Xᵢ` (`exists_isComponentBounded_residualFar`).

* Terms without a derivative of `δū` (all of the vorticity component, and the transport and
  rate terms of `η`, `ξ`): value and gradient bounds `(A ⟨x⟩^{1/3}, A ⟨x⟩^{-2/3})` give the
  Hölder seminorm by the homogeneous criterion (`isComponentBounded_far_of_pointBounds`).
* Terms `∂δū · ∂θ̄₀` of `η`, `ξ`: `ψᵢ (1 - ζ) ∂δū ∂θ̄₀ = [ψ₁ ∂δū] · [(1 - ζ)(ψᵢ/ψ₁) ∂θ̄₀]`, the
  first factor Hölder by the far and near two-point comparisons, the second `C¹`
  (`abs_holderWeight_mul_sub_le_of_far_near`).
* The axis factor `x₀^{1/2}` of the sup weights: from the vanishing of a profile factor on the
  axis and the mean value inequality from the foot (`abs_le_mul_of_foot_of_pointBounds`), or for
  `∂ₓ(δū)₁ ∂ᵧθ̄₀` from the vanishing of `∂ₓ(δū)₁` on the axis and its two-point bounds
  (`IsVelocityPairComparison.abs_le_of_foot`).
* The hypotheses are collected in `IsProfileVelocityComparison` (the profile velocity
  comparisons inside `|x| ≤ 2ν + 1` with an error `ε`); `exists_isComponentBounded_residualFar`
  instantiates them at the comparison times.

## Main results

* `exists_isComponentBounded_residualFar`: for `γ ≤ 1/32` there are `K` and `ν₁` such that at
  every comparison time of every bootstrap history with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹`, the far part
  `(1 - ζ) R'ᵢ` is bounded by `K (δ + ν^{-γ})` in every `Xᵢ` (all profiles with `P.Spec`, all
  data, budgets, `χ` and `ν₂`).
* `exists_isComponentBounded_residualFar_of_comparison`: for `ν ≥ 16` the far part is bounded
  by `K ε` in every `Xᵢ` under `IsProfileVelocityComparison` with the error `ε` (all profiles
  with `P.Spec`, all truncation cutoffs). Its three parts are
  `exists_isComponentBounded_residualFar_omega`, `exists_isComponentBounded_residualFar_eta`
  and `exists_isComponentBounded_residualFar_xi`.
* `residualLowerCorrected_temperature_eq`: the temperature components of the jet-corrected
  lower order part, expanded on the open upper half-plane;
  `temperatureResidualLower_eventuallyEq_zero`: the temperature part vanishes near the points
  beyond `2ν`.
* `hasPointBounds_one`, `foot_mem`: the constant `1` and the foot of a point of the quadrant.

## Relations

The terms and the hypotheses `IsProfileVelocityComparison` are in `ResidualFarTerms.lean`, with
`SplitHistory.exists_isProfileVelocityComparison` at the comparison times. The criteria
`isComponentBounded_far_of_pointBounds`, `abs_holderWeight_mul_sub_le_of_far_near` and
`abs_le_mul_of_foot_of_pointBounds` are in `ResidualFarCriteria.lean`. The lower order part
`residualLowerCorrected` is defined in `ResidualComparison.lean`.

`exists_residualComparison` (`ResidualEstimate.lean`) uses
`exists_isComponentBounded_residualFar` for the far part of the residual comparison. No other
module uses the results.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.81), (6.82), (6.87),
  Sections 6.4.5 and 6.4.9.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_congr_nhds)

open PDE (partialDeriv_const)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative)
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The far part in the norms `Xᵢ` -/

section Far

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- The constant of a term without a derivative of the velocity difference is monotone. -/
private theorem smooth_bound_le {Gi Gm B V G Gp W : ℝ} (hGi : 0 ≤ Gi) (hGim : Gi ≤ Gm)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hVW : V ≤ W) (hG : 0 ≤ G) (hGp : G ≤ Gp) :
    (48 + 576 * Gi) * (8 * (2 + B) * V * G) ≤ (48 + 576 * Gm) * (8 * (2 + B) * W * Gp) := by
  have hW : 0 ≤ W := hV.trans hVW
  have h1 : 48 + 576 * Gi ≤ 48 + 576 * Gm := by linarith
  have h2 : 8 * (2 + B) * V * G ≤ 8 * (2 + B) * W * Gp :=
    mul_le_mul (mul_le_mul_of_nonneg_left hVW (by positivity)) hGp hG (by positivity)
  exact mul_le_mul h1 h2 (by positivity) (by linarith)

/-- The constant of a term with a gradient of the velocity difference is monotone. -/
private theorem rough_bound_le {Gi Gm B e e' G Gp : ℝ} (hGi : 0 ≤ Gi) (hGim : Gi ≤ Gm)
    (hB : 0 ≤ B) (he : 0 ≤ e) (hee : e ≤ e') (hG : 0 ≤ G) (hGp : G ≤ Gp) :
    48 * (8 * e * G) + Gi * (6000 * e * (100000000 * (1 + B) * G)) ≤
      48 * (8 * e' * Gp) + Gm * (6000 * e' * (100000000 * (1 + B) * Gp)) := by
  have he' : 0 ≤ e' := he.trans hee
  have h1 : 8 * e * G ≤ 8 * e' * Gp := mul_le_mul (by linarith) hGp hG (by positivity)
  have h2 : 6000 * e * (100000000 * (1 + B) * G) ≤ 6000 * e' * (100000000 * (1 + B) * Gp) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hGp (by positivity)) (by positivity)
      (by positivity)
  have h3 : Gi * (6000 * e * (100000000 * (1 + B) * G)) ≤
      Gm * (6000 * e' * (100000000 * (1 + B) * Gp)) :=
    mul_le_mul hGim h2 (by positivity) (hGi.trans hGim)
  linarith

/-- The constant `1` has the point bounds `(⟨x⟩^0, ⟨x⟩^{-1})`. -/
theorem hasPointBounds_one (x : ℝ^2) :
    PDE.HasPointBounds (fun _ : ℝ^2 ↦ (1 : ℝ)) x (1 * (1 + ‖x‖) ^ (0 : ℝ))
      (1 * (1 + ‖x‖) ^ ((0 : ℝ) - 1)) :=
  (PDE.HasPointBounds.const (x := x) (1 : ℝ)).mono (by simp)
    (by positivity)

/-- The foot of a point of the quadrant lies on the axis in the open upper half-plane. -/
theorem foot_mem {x : ℝ^2} (hx : x ∈ quadrant) :
    (EuclideanSpace.single 1 (x 1) : ℝ^2) 0 = 0 ∧ 0 < (EuclideanSpace.single 1 (x 1) : ℝ^2) 1 ∧
      (EuclideanSpace.single 1 (x 1) : ℝ^2) 1 = x 1 := by
  refine ⟨by simp, by simpa using hx.2, by simp⟩

end Far

section FarConstant

/-- The common constant of the terms of the far part. -/
private def farConstant (B Gm Gp J : ℝ) : ℝ :=
  (48 + 576 * Gm) * (8 * (2 + B) * (256 * (1 + J)) * Gp) +
    (48 * (8 * 5 * Gp) + Gm * (6000 * 5 * (100000000 * (1 + B) * Gp)))

private theorem farConstant_nonneg {B Gm Gp J : ℝ} (hB : 0 ≤ B) (hGm : 0 ≤ Gm) (hGp : 0 ≤ Gp)
    (hJ : 0 ≤ J) : 0 ≤ farConstant B Gm Gp J := by
  unfold farConstant; positivity

/-- The smooth terms are within the common constant. -/
private theorem smooth_le_farConstant {B Gm Gp J Gi V G ε : ℝ} (hB : 0 ≤ B) (hGm : 0 ≤ Gm)
    (hGp : 0 ≤ Gp) (hε : 0 ≤ ε) (hGi : 0 ≤ Gi) (hGim : Gi ≤ Gm) (hV : 0 ≤ V)
    (hVε : V ≤ 256 * (1 + J) * ε) (hG : 0 ≤ G) (hGGp : G ≤ Gp) :
    (48 + 576 * Gi) * (8 * (2 + B) * V * G) ≤ farConstant B Gm Gp J * ε := by
  have h := smooth_bound_le hGi hGim hB hV hVε hG hGGp
  have h2 : 0 ≤ (48 * (8 * 5 * Gp) + Gm * (6000 * 5 * (100000000 * (1 + B) * Gp))) * ε := by
    positivity
  unfold farConstant
  nlinarith

/-- The rough terms are within the common constant. -/
private theorem rough_le_farConstant {B Gm Gp J Gi e G ε : ℝ} (hB : 0 ≤ B) (hGm : 0 ≤ Gm)
    (hGp : 0 ≤ Gp) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hGi : 0 ≤ Gi) (hGim : Gi ≤ Gm) (he : 0 ≤ e)
    (heε : e ≤ 5 * ε) (hG : 0 ≤ G) (hGGp : G ≤ Gp) :
    48 * (8 * e * G) + Gi * (6000 * e * (100000000 * (1 + B) * G)) ≤
      farConstant B Gm Gp J * ε := by
  have h := rough_bound_le hGi hGim hB he heε hG hGGp
  have h2 : 0 ≤ (48 + 576 * Gm) * (8 * (2 + B) * (256 * (1 + J)) * Gp) * ε := by positivity
  unfold farConstant
  nlinarith

end FarConstant

section FarComponents

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- The constants of the far part: the cutoff `B`, the profile `C`, the ranges `C_F`, the gap
weights `Gm ≥ Gᵢ` and the jets `J`. -/
private theorem exists_farConstants (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ B C CF Gm J : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ CF ∧ 0 ≤ Gm ∧ 0 ≤ J ∧
      (∀ x : ℝ^2, PDE.HasPointBounds (fun y ↦ 1 - radialCutoff (1 / 2) y) x 1
        (B * (1 + ‖x‖) ^ (-1 : ℝ))) ∧
      (∀ x : ℝ^2, ‖x‖ < 1 / 2 → (fun y ↦ 1 - radialCutoff (1 / 2) y) =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
        PDE.HasPointBounds (truncatedProfile P χ ν).1 x (C * (1 + ‖x‖) ^ (-(1 / 3) : ℝ))
            (C * (1 + ‖x‖) ^ (-(4 / 3) : ℝ)) ∧
        (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (truncatedProfile P χ ν).1) x
            (C * (1 + ‖x‖) ^ (-(4 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(7 / 3) : ℝ))) ∧
        (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (truncatedProfile P χ ν).2) x
            (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
        ∀ i j : Fin 2, PDE.HasPointBounds (∂[j] (∂[i] (truncatedProfile P χ ν).2)) x
            (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(8 / 3) : ℝ))) ∧
      (∀ k : Fin 3,
        (∀ x : ℝ^2, PDE.HasPointBounds ((nonlinearRange k).component k) x
          (CF * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (CF * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
        (∀ x : ℝ^2, 15 < ‖x‖ → (nonlinearRange k).component k =ᶠ[𝓝 x] fun _ ↦ 0) ∧
        ∀ p : ℝ^2, p 0 = 0 → (nonlinearRange k).component k p = 0) ∧
      (∀ i : Fin 3, holderGapBound i ≤ Gm) ∧
      ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, 0 ≤ ν → IsProfileVelocityComparison P ν c ε Ψ →
        ∀ k, |residualDifferenceJet P c Ψ k| ≤ J * ε := by
  obtain ⟨B, hB, hη, hη0⟩ := exists_hasPointBounds_one_sub_radialCutoff
  obtain ⟨C, hC, hQ⟩ := exists_hasPointBounds_truncatedProfile hP hχ
  obtain ⟨CF, hCF, hF⟩ := exists_hasPointBounds_nonlinearRange
  have hG := holderGapBound_nonneg
  refine ⟨B, C, CF, holderGapBound 0 + holderGapBound 1 + holderGapBound 2,
    |P.state.originJet 0| + |P.state.originJet 1| + |P.state.originJet 2| +
      4 * |xxDerivAtOrigin P.temperature|, hB, hC, hCF,
    by linarith [hG 0, hG 1, hG 2], by positivity, hη, hη0, hQ, hF, fun i ↦ ?_,
    fun ν c ε Ψ hν h k ↦ abs_residualDifferenceJet_le hP h hν k⟩
  fin_cases i <;> simp <;> linarith [hG 0, hG 1, hG 2]

end FarComponents

section FarOmega

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The vorticity component of the far part**: `(1 - ζ) R'_ω` is bounded in `X₁` by `K ε`
under the profile velocity comparisons with the error `ε`, for `ν ≥ 16`. -/
theorem exists_isComponentBounded_residualFar_omega (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, 16 ≤ ν → IsProfileVelocityComparison P ν c ε Ψ →
      IsComponentBounded ν 0 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (residualLowerCorrected P χ ν c Ψ).component 0 x) (K * ε) := by
  obtain ⟨B, C, CF, Gm, J, hB, hC, hCF, hGm, hJ, hη, hη0, hQ, hF, hGi, hjet⟩ :=
    exists_farConstants hP hχ
  set T := farConstant B Gm (C + CF) J with hT
  have hT0 : 0 ≤ T := farConstant_nonneg hB hGm (by positivity) hJ
  refine ⟨6 * T, by positivity, fun ν c ε Ψ hν h ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hG0 := holderGapBound_nonneg 0
  have hGp : 0 ≤ C + CF := by positivity
  have hJε : 0 ≤ 256 * (1 + J) * ε := by positivity
  have hQ' := hQ ν hν1
  have hsupp := truncatedProfile_derivatives_eq_zero (P := P) hχ hν0
  have hax := fun {x : ℝ^2} (hx : x ∈ quadrant) ↦
    truncatedProfile_axis hP hχ hν0 (foot_mem hx).1 (foot_mem hx).2.1
  have hpa : ∀ a : ℝ, a ≤ -(1 / 7) → a ≤ -envelopeExponent 0 := fun a ha ↦ by
    norm_num [envelopeExponent]; linarith
  have hεle : 2 * ε ≤ 256 * (1 + J) * ε := by nlinarith
  -- the five terms
  have hA1 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0)
    (g := ∂[0] (truncatedProfile P χ ν).1) (V₀ := 2 * ε) (G := C) (p := 1) (a := -(4 / 3))
    (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num) (hpa _ (by norm_num))
    (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx hxR 0).1)
    (fun x hx ↦ ((hQ' x hx).2.1 0).mono le_rfl (by norm_num)) (fun x hx ↦ (hsupp x hx).2.1 0)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hP hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hA2 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1)
    (g := ∂[1] (truncatedProfile P χ ν).1) (V₀ := 2 * ε) (G := C) (p := 1) (a := -(4 / 3))
    (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num) (hpa _ (by norm_num))
    (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx hxR 1).1)
    (fun x hx ↦ ((hQ' x hx).2.1 1).mono le_rfl (by norm_num)) (fun x hx ↦ (hsupp x hx).2.1 1)
    (fun x hx _ _ _ ↦ Or.inr (hax hx).2.1)
  have hA3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun y ↦ 1 / radius c y ^ 4 - 1) (g := ∂[0] (truncatedProfile P χ ν).2)
    (V₀ := 256 * c * (ν + 1)) (G := C) (p := 0) (a := -(2 / 3)) (R := 2 * ν)
    (by have := h.scale_pos; positivity) hC le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x hx hxR ↦ h.hasPointBounds_wallFactor hx hxR)
    (fun x hx ↦ ((hQ' x hx).2.2.1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.1 0) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.1)
  have hA4 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun _ ↦ 1) (g := (truncatedProfile P χ ν).1) (V₀ := 1) (G := C) (p := 0)
    (a := -(1 / 3)) (R := 2 * ν) zero_le_one hC le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x hx ↦ (hQ' x hx).1.mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).1) (fun x hx _ _ _ ↦ Or.inr (hax hx).1)
  have hA5 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 0).component 0) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x _ ↦ ((hF 0).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 0).2.1 x (by linarith)) (fun x hx _ _ _ ↦ Or.inr ((hF 0).2.2 _ (foot_mem hx).1))
  -- the constants
  set d := profileVorticityRate P c Ψ - P.vorticityRate with hd
  set j := residualDifferenceJet P c Ψ 0 with hj
  have hdε : |d| ≤ 256 * (1 + J) * ε := h.rate.trans (by nlinarith)
  have hjε : |j| ≤ 256 * (1 + J) * ε := (hjet hν0.le h 0).trans (by nlinarith)
  have hcε : 256 * c * (ν + 1) ≤ 256 * (1 + J) * ε := by
    have := h.scale_le_error; nlinarith
  have k1 := hA1.mono (smooth_le_farConstant hB hGm hGp hε hG0 (hGi 0) (by positivity) hεle hC
    (by linarith))
  have k2 := hA2.mono (smooth_le_farConstant hB hGm hGp hε hG0 (hGi 0) (by positivity) hεle hC
    (by linarith))
  have k3 := hA3.mono (smooth_le_farConstant hB hGm hGp hε hG0 (hGi 0)
    (by have := h.scale_pos; positivity) hcε hC (by linarith))
  have k4 : IsComponentBounded ν 0 _ (T * ε) := (hA4.const_mul d).mono (by
    rw [show |d| * ((48 + 576 * holderGapBound 0) * (8 * (2 + B) * 1 * C)) =
      (48 + 576 * holderGapBound 0) * (8 * (2 + B) * |d| * C) by ring]
    exact smooth_le_farConstant hB hGm hGp hε hG0 (hGi 0) (abs_nonneg _) hdε hC (by linarith))
  have k5 : IsComponentBounded ν 0 _ (T * ε) := (hA5.const_mul j).mono (by
    rw [show |j| * ((48 + 576 * holderGapBound 0) * (8 * (2 + B) * 1 * CF)) =
      (48 + 576 * holderGapBound 0) * (8 * (2 + B) * |j| * CF) by ring]
    exact smooth_le_farConstant hB hGm hGp hε hG0 (hGi 0) (abs_nonneg _) hjε hCF (by linarith))
  have hsum := ((((k1.neg.sub k2).add k3).add k4).sub k5)
  refine (hsum.congr fun x _ ↦ ?_).mono (by linarith)
  simp only [residualLowerCorrected_omega_eq, hd, hj]
  ring

end FarOmega

section FarTemperature

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- The temperature part of the lower order part vanishes near the points beyond `2ν`. -/
theorem temperatureResidualLower_eventuallyEq_zero (hχ : IsTruncationCutoff χ) {ν c : ℝ}
    (hν : 0 < ν) (Ψ : ℝ^2 → ℝ) {x : ℝ^2} (hx : 2 * ν < ‖x‖) :
    temperatureResidualLower P χ ν c Ψ =ᶠ[𝓝 x] fun _ ↦ 0 := by
  set U : Set (ℝ^2) := {y | 2 * ν < ‖y‖}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have h2 : ∀ y ∈ U, (truncatedProfile P χ ν).2 y = 0 := fun y hy ↦
    (truncatedProfile_eq_zero hχ hν (le_of_lt hy)).2
  have hd2 := partialDeriv_eq_zero_of_forall_eq_zero hUo h2
  refine Filter.eventuallyEq_of_mem (hUo.mem_nhds hx) fun y hy ↦ ?_
  simp only [temperatureResidualLower, advectiveDerivative_eq_sum_mul_partialDeriv,
    Fin.sum_univ_two, hd2 0 y hy, hd2 1 y hy, h2 y hy, mul_zero, add_zero, neg_zero]

/-- **The temperature components of the jet-corrected lower order part**, expanded on the open
upper half-plane: for `m = 0, 1` the component `m + 1` is
`-(∂ₘδū₀ ∂ₓθ̄₀ + δū₀ ∂ₘ∂ₓθ̄₀ + ∂ₘδū₁ ∂ᵧθ̄₀ + δū₁ ∂ₘ∂ᵧθ̄₀) + 2 d ∂ₘθ̄₀ - jₘ₊₁ F̄_{χ,m+1}`. -/
theorem residualLowerCorrected_temperature_eq (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    {ν c ε : ℝ} {Ψ : ℝ^2 → ℝ} (h : IsProfileVelocityComparison P ν c ε Ψ) (hν : 0 < ν)
    (m : Fin 2) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    (residualLowerCorrected P χ ν c Ψ).component m.succ x =
      -((((∂[m] fun z ↦ rescaledVelocity c Ψ z 0) x - (∂[m] fun z ↦ P.velocity z 0) x) *
            (∂[0] (truncatedProfile P χ ν).2) x +
          (rescaledVelocity c Ψ x 0 - planarStreamVelocity P.streamFunction x 0) *
            (∂[m] (∂[0] (truncatedProfile P χ ν).2)) x) +
        (((∂[m] fun z ↦ rescaledVelocity c Ψ z 1) x - (∂[m] fun z ↦ P.velocity z 1) x) *
            (∂[1] (truncatedProfile P χ ν).2) x +
          (rescaledVelocity c Ψ x 1 - planarStreamVelocity P.streamFunction x 1) *
            (∂[m] (∂[1] (truncatedProfile P χ ν).2)) x)) +
        2 * (profileVorticityRate P c Ψ - P.vorticityRate) *
          (∂[m] (truncatedProfile P χ ν).2) x -
        residualDifferenceJet P c Ψ m.succ * (nonlinearRange m.succ).component m.succ x := by
  have e1 : (residualLower P χ ν c Ψ).component m.succ =
      ∂[m] (temperatureResidualLower P χ ν c Ψ) := by
    fin_cases m <;> rfl
  rw [residualLowerCorrected, PerturbationState.sub_component, Pi.sub_apply,
    sum_smul_nonlinearRange_component, e1]
  congr 1
  by_cases hxR : ‖x‖ ≤ 2 * ν + 1
  · exact partialDeriv_temperatureResidualLower_eq hP hχ h hν m hx hxR
  · push Not at hxR
    obtain ⟨-, -, hQ1, hQ2⟩ := truncatedProfile_derivatives_eq_zero (P := P) hχ hν x
      (by linarith)
    rw [partialDeriv_congr_nhds m (temperatureResidualLower_eventuallyEq_zero hχ hν Ψ
        (by linarith)), partialDeriv_const, (hQ1 0).self_of_nhds, (hQ1 1).self_of_nhds,
      (hQ1 m).self_of_nhds, (hQ2 0 m).self_of_nhds, (hQ2 1 m).self_of_nhds]
    ring

end FarTemperature

section FarEtaXi

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The `η` component of the far part**: `(1 - ζ) R'_η` is bounded in `X₂` by `K ε` under the
profile velocity comparisons with the error `ε`, for `ν ≥ 16`. The term `∂ₓ(δū)₁ ∂ᵧθ̄₀` takes its
axis factor from `∂ₓ(δū)₁` (`IsVelocityPairComparison.abs_le_of_foot`), since `∂ᵧθ̄₀` does
not vanish on the axis in the annulus `ν ≤ |x| ≤ 2ν`. -/
theorem exists_isComponentBounded_residualFar_eta (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, 16 ≤ ν → IsProfileVelocityComparison P ν c ε Ψ →
      IsComponentBounded ν 1 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (residualLowerCorrected P χ ν c Ψ).component 1 x) (K * ε) := by
  obtain ⟨B, C, CF, Gm, J, hB, hC, hCF, hGm, hJ, hη, hη0, hQ, hF, hGi, hjet⟩ :=
    exists_farConstants hP hχ
  set T := farConstant B Gm (C + CF) J with hT
  have hT0 : 0 ≤ T := farConstant_nonneg hB hGm (by positivity) hJ
  refine ⟨7 * T, by positivity, fun ν c ε Ψ hν h ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hG1 := holderGapBound_nonneg 1
  have hGp : 0 ≤ C + CF := by positivity
  have hQ' := hQ ν hν1
  have hsupp := truncatedProfile_derivatives_eq_zero (P := P) hχ hν0
  have hax := fun {x : ℝ^2} (hx : x ∈ quadrant) ↦
    truncatedProfile_axis hP hχ hν0 (foot_mem hx).1 (foot_mem hx).2.1
  have hpa : ∀ a : ℝ, a ≤ -(2 / 3) → a ≤ -envelopeExponent 1 := fun a ha ↦ by
    norm_num [envelopeExponent, growExponent]; linarith
  have hεle : 2 * ε ≤ 256 * (1 + J) * ε := by nlinarith
  have h5 : ε ≤ 5 * ε := by linarith
  -- the gradient of the velocity difference
  have hD : ∀ k l : Fin 2, ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
      |(∂[k] fun z ↦ rescaledVelocity c Ψ z l) x - (∂[k] fun z ↦ P.velocity z l) x| ≤ ε :=
    fun k l x hx hxR ↦ (h.close x hx hxR).partialDeriv k l
  have hfar : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      ‖x‖ ≤ 2 * ν + 1 → ‖z‖ ≤ 2 * ν + 1 →
      |holderWeight 0 x * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x -
          (∂[k] fun y ↦ P.velocity y l) x) -
        holderWeight 0 z * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z -
          (∂[k] fun y ↦ P.velocity y l) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx1 hz1 hxR hzR ↦ (h.holder x hx z hz hxR hzR).far hx1 hz1 k l
  have hnear : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x - (∂[k] fun y ↦ P.velocity y l) x) -
        ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z - (∂[k] fun y ↦ P.velocity y l) z)| ≤
        ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx2 hz2 ↦ (h.holder x hx z hz (by linarith) (by linarith)).near hx2 hz2 k l
  have hpw : ∀ x z : ℝ^2, 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := fun x z ↦ Real.rpow_nonneg (norm_nonneg _) _
  -- the six terms
  have hB1 := isComponentBounded_far_roughTerm (ν := ν) hν2 1 hB hη hη0
    (D := fun y ↦ (∂[0] fun z ↦ rescaledVelocity c Ψ z 0) y - (∂[0] fun z ↦ P.velocity z 0) y)
    (g := ∂[0] (truncatedProfile P χ ν).2) (ε := ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    hε hC (by norm_num) le_rfl (hD 0 0) (hfar 0 0) (hnear 0 0)
    (fun x hx ↦ ((hQ' x hx).2.2.1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 0).self_of_nhds) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.1)
  have hB2 := isComponentBounded_far_roughTerm (ν := ν) hν2 1 hB hη hη0
    (D := fun y ↦ (∂[0] fun z ↦ rescaledVelocity c Ψ z 1) y - (∂[0] fun z ↦ P.velocity z 1) y)
    (g := ∂[1] (truncatedProfile P χ ν).2) (ε := 5 * ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    (by positivity) hC (by norm_num) le_rfl (fun x hx hxR ↦ (hD 0 1 x hx hxR).trans h5)
    (fun x hx z hz hx1 hz1 hxR hzR ↦ (hfar 0 1 x hx z hz hx1 hz1 hxR hzR).trans
      (mul_le_mul_of_nonneg_right h5 (hpw x z)))
    (fun x hx z hz hx2 hz2 ↦ (hnear 0 1 x hx z hz hx2 hz2).trans
      (mul_le_mul_of_nonneg_right h5 (hpw x z)))
    (fun x hx ↦ ((hQ' x hx).2.2.1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 1).self_of_nhds)
    (fun x hx _ _ hxR ↦ Or.inl ((h.toVelocityPairComparison hP).abs_le_of_foot hx (by linarith)))
  have hB3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0)
    (g := ∂[0] (∂[0] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε) (G := C) (p := 1)
    (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num)
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx hxR 0).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 0 0).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 0 0)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hP hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hB4 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1)
    (g := ∂[0] (∂[1] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε) (G := C) (p := 1)
    (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num)
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx hxR 1).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 1 0) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.2.1)
  have hB5 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun _ ↦ 1) (g := ∂[0] (truncatedProfile P χ ν).2) (V₀ := 1) (G := C) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hC le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x)
    (fun x hx ↦ ((hQ' x hx).2.2.1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.1 0) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.1)
  have hB6 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 1).component 1) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x _ ↦ ((hF 1).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 1).2.1 x (by linarith))
    (fun x hx _ _ _ ↦ Or.inr ((hF 1).2.2 _ (foot_mem hx).1))
  -- the constants
  set d := profileVorticityRate P c Ψ - P.vorticityRate with hd
  set j := residualDifferenceJet P c Ψ 1 with hj
  have hdε : |2 * d| ≤ 256 * (1 + J) * ε := by
    rw [abs_mul, abs_two]; have := h.rate; nlinarith
  have hjε : |j| ≤ 256 * (1 + J) * ε := (hjet hν0.le h 1).trans (by nlinarith)
  have k1 := hB1.mono (rough_le_farConstant hB hGm hGp hJ hε hG1 (hGi 1) hε h5 hC
    (by linarith))
  have k2 := hB2.mono (rough_le_farConstant hB hGm hGp hJ hε hG1 (hGi 1) (by positivity) le_rfl
    hC (by linarith))
  have k3 := hB3.mono (smooth_le_farConstant hB hGm hGp hε hG1 (hGi 1) (by positivity) hεle hC
    (by linarith))
  have k4 := hB4.mono (smooth_le_farConstant hB hGm hGp hε hG1 (hGi 1) (by positivity) hεle hC
    (by linarith))
  have k5 : IsComponentBounded ν 1 _ (T * ε) := (hB5.const_mul (2 * d)).mono (by
    rw [show |2 * d| * ((48 + 576 * holderGapBound 1) * (8 * (2 + B) * 1 * C)) =
      (48 + 576 * holderGapBound 1) * (8 * (2 + B) * |2 * d| * C) by ring]
    exact smooth_le_farConstant hB hGm hGp hε hG1 (hGi 1) (abs_nonneg _) hdε hC (by linarith))
  have k6 : IsComponentBounded ν 1 _ (T * ε) := (hB6.const_mul j).mono (by
    rw [show |j| * ((48 + 576 * holderGapBound 1) * (8 * (2 + B) * 1 * CF)) =
      (48 + 576 * holderGapBound 1) * (8 * (2 + B) * |j| * CF) by ring]
    exact smooth_le_farConstant hB hGm hGp hε hG1 (hGi 1) (abs_nonneg _) hjε hCF (by linarith))
  have hsum := (((((k1.neg.sub k2).sub k3).sub k4).add k5).sub k6)
  refine (hsum.congr fun x hx ↦ ?_).mono (by linarith)
  have e := residualLowerCorrected_temperature_eq hP hχ h hν0 0 hx.2
  simp only [Fin.succ_zero_eq_one] at e
  simp only [e, hd, hj]
  ring

/-- **The `ξ` component of the far part**: `(1 - ζ) R'_ξ` is bounded in `X₃` by `K ε` under the
profile velocity comparisons with the error `ε`, for `ν ≥ 16`. The axis factor is needed only on
`|x| < ν/2`, where `θ̄₀ = m_ν + θ̄` and `∂ᵧθ̄₀`, `∂ᵧ²θ̄₀` vanish at the foot. -/
theorem exists_isComponentBounded_residualFar_xi (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, 16 ≤ ν → IsProfileVelocityComparison P ν c ε Ψ →
      IsComponentBounded ν 2 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (residualLowerCorrected P χ ν c Ψ).component 2 x) (K * ε) := by
  obtain ⟨B, C, CF, Gm, J, hB, hC, hCF, hGm, hJ, hη, hη0, hQ, hF, hGi, hjet⟩ :=
    exists_farConstants hP hχ
  set T := farConstant B Gm (C + CF) J with hT
  have hT0 : 0 ≤ T := farConstant_nonneg hB hGm (by positivity) hJ
  refine ⟨7 * T, by positivity, fun ν c ε Ψ hν h ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hG2 := holderGapBound_nonneg 2
  have hGp : 0 ≤ C + CF := by positivity
  have hQ' := hQ ν hν1
  have hsupp := truncatedProfile_derivatives_eq_zero (P := P) hχ hν0
  have hax := fun {x : ℝ^2} (hx : x ∈ quadrant) ↦
    truncatedProfile_axis hP hχ hν0 (foot_mem hx).1 (foot_mem hx).2.1
  have hin : ∀ x ∈ quadrant, ((2 : Fin 3) ≠ 2 ∨ ‖x‖ < ν / 2) →
      (EuclideanSpace.single 1 (x 1) : ℝ^2) 1 < ν := by
    intro x hx hi
    have hx2 := hi.resolve_left (by decide)
    rw [(foot_mem hx).2.2]
    have := (le_abs_self (x 1)).trans (abs_apply_le_norm x 1)
    linarith
  have hpa : ∀ a : ℝ, a ≤ -(2 / 3) → a ≤ -envelopeExponent 2 := fun a ha ↦ by
    norm_num [envelopeExponent, growExponent]; linarith
  have hεle : 2 * ε ≤ 256 * (1 + J) * ε := by nlinarith
  have h5 : ε ≤ 5 * ε := by linarith
  have hD : ∀ k l : Fin 2, ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
      |(∂[k] fun z ↦ rescaledVelocity c Ψ z l) x - (∂[k] fun z ↦ P.velocity z l) x| ≤ ε :=
    fun k l x hx hxR ↦ (h.close x hx hxR).partialDeriv k l
  have hfar : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      ‖x‖ ≤ 2 * ν + 1 → ‖z‖ ≤ 2 * ν + 1 →
      |holderWeight 0 x * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x -
          (∂[k] fun y ↦ P.velocity y l) x) -
        holderWeight 0 z * ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z -
          (∂[k] fun y ↦ P.velocity y l) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx1 hz1 hxR hzR ↦ (h.holder x hx z hz hxR hzR).far hx1 hz1 k l
  have hnear : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |((∂[k] fun y ↦ rescaledVelocity c Ψ y l) x - (∂[k] fun y ↦ P.velocity y l) x) -
        ((∂[k] fun y ↦ rescaledVelocity c Ψ y l) z - (∂[k] fun y ↦ P.velocity y l) z)| ≤
        ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx2 hz2 ↦ (h.holder x hx z hz (by linarith) (by linarith)).near hx2 hz2 k l
  -- the six terms
  have hC1 := isComponentBounded_far_roughTerm (ν := ν) hν2 2 hB hη hη0
    (D := fun y ↦ (∂[1] fun z ↦ rescaledVelocity c Ψ z 0) y - (∂[1] fun z ↦ P.velocity z 0) y)
    (g := ∂[0] (truncatedProfile P χ ν).2) (ε := ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    hε hC (by norm_num) le_rfl (hD 1 0) (hfar 1 0) (hnear 1 0)
    (fun x hx ↦ ((hQ' x hx).2.2.1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 0).self_of_nhds) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.1)
  have hC2 := isComponentBounded_far_roughTerm (ν := ν) hν2 2 hB hη hη0
    (D := fun y ↦ (∂[1] fun z ↦ rescaledVelocity c Ψ z 1) y - (∂[1] fun z ↦ P.velocity z 1) y)
    (g := ∂[1] (truncatedProfile P χ ν).2) (ε := ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    hε hC (by norm_num) le_rfl (hD 1 1) (hfar 1 1) (hnear 1 1)
    (fun x hx ↦ ((hQ' x hx).2.2.1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 1).self_of_nhds)
    (fun x hx hi _ _ ↦ Or.inr ((hax hx).2.2.2.2 (hin x hx hi)).1)
  have hC3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0)
    (g := ∂[1] (∂[0] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε) (G := C) (p := 1)
    (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num)
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx hxR 0).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 0 1).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 0 1)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hP hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hC4 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun y ↦ rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1)
    (g := ∂[1] (∂[1] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε) (G := C) (p := 1)
    (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num)
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hP hx hxR 1).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 1 1)
    (fun x hx hi _ _ ↦ Or.inr ((hax hx).2.2.2.2 (hin x hx hi)).2)
  have hC5 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun _ ↦ 1) (g := ∂[1] (truncatedProfile P χ ν).2) (V₀ := 1) (G := C) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hC le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x)
    (fun x hx ↦ ((hQ' x hx).2.2.1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.1 1)
    (fun x hx hi _ _ ↦ Or.inr ((hax hx).2.2.2.2 (hin x hx hi)).1)
  have hC6 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 2).component 2) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x _ ↦ ((hF 2).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 2).2.1 x (by linarith))
    (fun x hx _ _ _ ↦ Or.inr ((hF 2).2.2 _ (foot_mem hx).1))
  -- the constants
  set d := profileVorticityRate P c Ψ - P.vorticityRate with hd
  set j := residualDifferenceJet P c Ψ 2 with hj
  have hdε : |2 * d| ≤ 256 * (1 + J) * ε := by
    rw [abs_mul, abs_two]; have := h.rate; nlinarith
  have hjε : |j| ≤ 256 * (1 + J) * ε := (hjet hν0.le h 2).trans (by nlinarith)
  have k1 := hC1.mono (rough_le_farConstant hB hGm hGp hJ hε hG2 (hGi 2) hε h5 hC
    (by linarith))
  have k2 := hC2.mono (rough_le_farConstant hB hGm hGp hJ hε hG2 (hGi 2) hε h5 hC
    (by linarith))
  have k3 := hC3.mono (smooth_le_farConstant hB hGm hGp hε hG2 (hGi 2) (by positivity) hεle hC
    (by linarith))
  have k4 := hC4.mono (smooth_le_farConstant hB hGm hGp hε hG2 (hGi 2) (by positivity) hεle hC
    (by linarith))
  have k5 : IsComponentBounded ν 2 _ (T * ε) := (hC5.const_mul (2 * d)).mono (by
    rw [show |2 * d| * ((48 + 576 * holderGapBound 2) * (8 * (2 + B) * 1 * C)) =
      (48 + 576 * holderGapBound 2) * (8 * (2 + B) * |2 * d| * C) by ring]
    exact smooth_le_farConstant hB hGm hGp hε hG2 (hGi 2) (abs_nonneg _) hdε hC (by linarith))
  have k6 : IsComponentBounded ν 2 _ (T * ε) := (hC6.const_mul j).mono (by
    rw [show |j| * ((48 + 576 * holderGapBound 2) * (8 * (2 + B) * 1 * CF)) =
      (48 + 576 * holderGapBound 2) * (8 * (2 + B) * |j| * CF) by ring]
    exact smooth_le_farConstant hB hGm hGp hε hG2 (hGi 2) (abs_nonneg _) hjε hCF (by linarith))
  have hsum := (((((k1.neg.sub k3).sub k2).sub k4).add k5).sub k6)
  refine (hsum.congr fun x hx ↦ ?_).mono (by linarith)
  have e := residualLowerCorrected_temperature_eq hP hχ h hν0 1 hx.2
  simp only [show (1 : Fin 2).succ = 2 from rfl] at e
  simp only [e, hd, hj]
  ring

end FarEtaXi

section FarMain

variable {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ}

/-- **The far part under the profile velocity comparisons**: for `ν ≥ 16`, the far part
`(1 - ζ) R'ᵢ` of the jet-corrected lower order part is bounded in every `Xᵢ` by `K ε`. -/
theorem exists_isComponentBounded_residualFar_of_comparison (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, 16 ≤ ν → IsProfileVelocityComparison P ν c ε Ψ →
      ∀ i, IsComponentBounded ν i (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        (residualLowerCorrected P χ ν c Ψ).component i x) (K * ε) := by
  obtain ⟨K₀, hK₀, h₀⟩ := exists_isComponentBounded_residualFar_omega hP hχ
  obtain ⟨K₁, hK₁, h₁⟩ := exists_isComponentBounded_residualFar_eta hP hχ
  obtain ⟨K₂, hK₂, h₂⟩ := exists_isComponentBounded_residualFar_xi hP hχ
  refine ⟨K₀ + K₁ + K₂, by positivity, fun ν c ε Ψ hν h i ↦ ?_⟩
  have hε := h.error_nonneg
  fin_cases i
  · exact (h₀ hν h).mono (by nlinarith)
  · exact (h₁ hν h).mono (by nlinarith)
  · exact (h₂ hν h).mono (by nlinarith)

/-- **The far part of the residual difference** (Part I, Sections 6.4.5 and 6.4.9, away from
the origin): for `γ ≤ 1/32` there are `K` and `ν₁` such that at every comparison time of every
bootstrap history with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹`, the far part `(1 - ζ) R'ᵢ`,
`ζ = radialCutoff (1/2)`, of the jet-corrected lower order part `R' = F̄_R - Σₖ jₖ F̄_{χ,k}` is
bounded by `K (δ + ν^{-γ})` in every `Xᵢ`. The input is the profile velocity comparison at the
comparison times, `SplitHistory.exists_isProfileVelocityComparison` (`γ ≤ 1/32`). -/
theorem exists_isComponentBounded_residualFar (hP : P.Spec) {ν₂ γ : ℝ} (B : Budgets D)
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
        IsComponentBounded ν i (fun x ↦ (1 - radialCutoff (1 / 2) x) *
          (residualLowerCorrected P χ ν (S.scale t) (S.profileStream t)).component i x)
          (K * (δ + ν ^ (-γ))) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨Kc, νc, hKc, hνc, hcmp⟩ :=
    SplitHistory.exists_isProfileVelocityComparison (D := D) (χ := χ) (ν₂ := ν₂) hP B hγ
  obtain ⟨Kf, hKf, hfar⟩ := exists_isComponentBounded_residualFar_of_comparison (P := P) hP hχ
  refine ⟨Kf * Kc, max νc 16, by positivity, le_max_of_le_right (by norm_num),
    fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hνc' : νc ≤ ν := (le_max_left _ _).trans hν
  have hδc : δ ≤ νc⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  exact (hfar ((le_max_right _ _).trans hν) (hcmp ν hνc' δ hδc S t ht) i).mono
    (le_of_eq (by ring))

end FarMain

end Euler.BoundaryBlowup
