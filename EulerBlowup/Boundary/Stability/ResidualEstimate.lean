/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualNear
public import EulerBlowup.Boundary.Stability.ResidualFar
public import EulerBlowup.Boundary.Stability.ProfileVelocityExpansion

/-!
# The residual comparison of the inner estimates (the field `residual`)

## Motivation

The residual of the truncated profile in the cylinder is a forcing of the Euler energy
estimate, and the bundle bounds only the Boussinesq residual. Is the difference of the two
residuals, with its jets removed, small in every norm of the energy? This module puts the three
parts of the answer together (step 4 of the Euler outline, the comparison of Part I,
Sections 6.4.3 and 6.4.5; questions `bb-steps` and `bb-euler`).

## The idea

At the comparison times of a bootstrap history, the jet-corrected difference of the residual
`F̄` of the truncated profile with the 3D velocity of its rescaled stream and of the Boussinesq
residual `F̄_2D` of the profile is `K (δ + ν^{-γ})`-bounded in every norm `Xᵢ`, for `γ ≤ 1/32`
(`exists_residualComparison`). The Boussinesq profile is a numerical approximation: `F̄_2D` is
not zero and stays in the equation of `W₁` as a forcing; only the difference is estimated.

On the open upper half-plane the jet-corrected difference is `T + ζ R' + (1 - ζ) R'`
(`jetCorrected_rescaledResidual_sub_residual_eqOn`), `ζ = radialCutoff (1/2)`:

* the truncation tail `T` costs `ν^{-1/6}` (`exists_isComponentBounded_residualTail`);
* the near part `ζ R'` follows from the second-order expansion of the profile velocity
  (`exists_isProfileVelocityExpansion`, `exists_isComponentBounded_residualNear_of_expansion`),
  which costs `δ + ν^{-1/4}`;
* the far part `(1 - ζ) R'` follows from the profile velocity comparisons
  (`exists_isComponentBounded_residualFar`), which cost `δ + ν^{-γ}` for `γ ≤ 1/32`.

A bound in `Xᵢ` passes to sums, so the constants and the thresholds of the three parts are
added.

## Main results

* `exists_residualComparison`: the field `residual` of `InnerComparisons`. For `γ ≤ 1/32` there
  are `K` and `ν₁` such that for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, bootstrap history and comparison
  time, the jet-corrected residual difference is `K (δ + ν^{-γ})`-bounded in every `Xᵢ` (all
  profiles with `P.Spec`, all data, budgets, `χ` and `ν₂`).

## Relations

The identity is `jetCorrected_rescaledResidual_sub_residual_eqOn` (`ResidualComparison.lean`).
The three bounds are `exists_isComponentBounded_residualTail` (`ResidualTail.lean`),
`exists_isComponentBounded_residualNear_of_expansion` (`ResidualNear.lean`) with
`exists_isProfileVelocityExpansion` (`ProfileVelocityExpansion.lean`), and
`exists_isComponentBounded_residualFar` (`ResidualFar.lean`). `exists_innerComparisons`
(`InnerInputs.lean`) uses the result for the field `residual`. No other module uses it.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants `K` and `ν₁` are not
computed. The Boussinesq residual itself is bounded by hypotheses of the bundle, not here.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.3, 6.4.5, 6.4.9,
  (6.81), (6.82), (6.87).
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open SobolevSpace.Approximation (radialCutoff)

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData}

/-- **The residual comparison** (the field `residual` of the inner comparisons, Part I,
Sections 6.4.3 and 6.4.5, (6.82), (6.87)): for `γ ≤ 1/32` there are `K` and `ν₁` such that for
every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, bootstrap history and comparison time, the jet-corrected difference
of the 3D residual of the truncated profile and of the Boussinesq residual is
`K (δ + ν^{-γ})`-bounded in every `Xᵢ`. With it the residual of the Euler profile is the
Boussinesq residual, which the bundle bounds, up to an error that the margins absorb. Proof: on
the open upper half-plane the difference is the truncation tail plus the near and the far part
of the jet-corrected lower order part; each has its own bound, and the constants and thresholds
are added. -/
theorem exists_residualComparison (hP : P.Spec) {χ : ℝ → ℝ} {ν₂ γ : ℝ} (B : Budgets D)
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t)
            (S.profileStream t) - P.residual)).component i)
          (K * (δ + ν ^ (-γ))) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, one_pos, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨KT, hKT, hT⟩ := exists_isComponentBounded_residualTail hP hχ
  obtain ⟨Cn, νn, hCn, hνn, hnear⟩ := exists_isComponentBounded_residualNear_of_expansion hP hχ
  obtain ⟨Kf, νf, hKf, hνf, hfar⟩ := exists_isComponentBounded_residualFar (χ := χ) (ν₂ := ν₂)
    hP B hγ
  obtain ⟨Ke, νe, hKe, hνe, hexp⟩ := exists_isProfileVelocityExpansion (D := D) hP (χ := χ)
    (ν₂ := ν₂)
  obtain ⟨Kv, νv, hKv, hνv, hvel⟩ := exists_profileVelocityComparison (D := D) hP (χ := χ)
    (ν₂ := ν₂) hγ
  set ν₁ := max (max (max νn νf) (max νe νv)) 1024 with hν₁
  have hν₁f : νf ≤ ν₁ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hν₁n : νn ≤ ν₁ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hν₁e : νe ≤ ν₁ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hν₁v : νv ≤ ν₁ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hν₁k : (1024 : ℝ) ≤ ν₁ := le_max_right _ _
  set A₀ := Kv + Ke + 1 with hA₀
  refine ⟨KT + Cn * A₀ + Kf, ν₁, by positivity, by linarith, fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hν1 : 1 ≤ ν := by linarith
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδν : ∀ ν', 0 < ν' → ν' ≤ ν₁ → δ ≤ ν'⁻¹ := fun ν' h0 h ↦ hδ.trans (inv_anti₀ h0 h)
  -- the stream of the truncated profile at the comparison time
  obtain ⟨_, _, _, _, _, T, hAd, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht.mem
  have hΨ := hAd.profileStream t ht'
  set c := S.scale t with hcdef
  have hc : 0 < c := hAd.solution.scale_pos t ht'
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hδ1 : δ ≤ 1 / 1024 := by
    have := hδν ν₁ (by linarith) le_rfl
    calc δ ≤ ν₁⁻¹ := this
      _ ≤ (1024 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hν₁k
      _ = 1 / 1024 := by norm_num
  have hc2ν : c * (2 * ν) ≤ 1 / 512 := by
    have : c * (2 * ν) ≤ 2 * (c * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 2 * ν ≤ 2 * (1 + S.support t) by linarith) hc.le
      linarith
    linarith
  have hcν : c * (2 * ν) < 1 := by linarith
  -- the error of the comparisons
  have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hσ : 0 ≤ δ + ν ^ (-γ) := by positivity
  have hγ4 : ν ^ (-(1 / 4) : ℝ) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  have hγ6 : ν ^ (-(1 / 6) : ℝ) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  set A := A₀ * (δ + ν ^ (-γ)) with hAdef
  have hexp' : IsProfileVelocityExpansion P c (S.profileStream t) A := by
    refine (hexp ν (hν₁e.trans hν) δ (hδν νe (by linarith) hν₁e) S t ht).mono ?_
    have : Ke * (δ + ν ^ (-(1 / 4) : ℝ)) ≤ Ke * (δ + ν ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKe
    have : Ke * (δ + ν ^ (-γ)) ≤ A := by
      rw [hAdef, hA₀]; nlinarith [mul_nonneg hKv hσ]
    linarith
  have hd : |rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity| ≤ A := by
    have h := (hvel ν (hν₁v.trans hν) δ (hδν νv (by linarith) hν₁v) S t ht).2
    have hvr : P.vorticityRate = P.spatialRate / 2 + strainAtOrigin P.vorticity := by
      rw [FrozenProfile.vorticityRate, hP.strain_eq]
    have e : profileVorticityRate P c (S.profileStream t) - P.vorticityRate =
        rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity := by
      rw [profileVorticityRate, hvr]; ring
    rw [e] at h
    refine h.trans ?_
    rw [hAdef, hA₀]; nlinarith [mul_nonneg hKe hσ]
  have hcA : c ≤ A := by
    have : c ≤ δ := by nlinarith [hcS, S.support t, hνS]
    have : δ ≤ δ + ν ^ (-γ) := by linarith
    have : δ + ν ^ (-γ) ≤ A := by
      rw [hAdef, hA₀]; nlinarith [mul_nonneg hKv hσ, mul_nonneg hKe hσ]
    linarith
  -- the three parts
  have hTi := (hT ν (by linarith) i).mono (mul_le_mul_of_nonneg_left hγ6 hKT)
  have hNi := hnear (hν₁n.trans hν) hc hc2ν hΨ hd hcA hexp' i
  have hFi := hfar ν (hν₁f.trans hν) δ (hδν νf (by linarith) hν₁f) S t ht i
  have hsum := (hTi.add hNi).add hFi
  refine (hsum.congr fun x hx ↦ ?_).mono ?_
  · have h := jetCorrected_rescaledResidual_sub_residual_eqOn hP hχ hν0 hc hΨ hcν i
      (show x ∈ upperHalfPlane from hx.2)
    rw [h]
    simp only [PerturbationState.add_component, Pi.add_apply]
    ring
  · have hT' : KT * ν ^ (-γ) ≤ KT * (δ + ν ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKT
    rw [hAdef]
    nlinarith [mul_nonneg hCn hσ]

end Euler.BoundaryBlowup
