/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankVelocityNear
public import EulerBlowup.Boundary.Stability.FiniteRankVelocityFar
public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance

/-!
# The Hölder form of the finite-rank velocity comparison

## Motivation

The Hölder components of the energy need the difference of the Euler and the planar velocity
terms of `Ŵ₂` at pairs of points, with the weight and the gap weight of the component. Is this
weighted Hölder difference of size `δ + ν^{-γ}` on all pairs of the active disc? (step 4 of the
Euler outline, the nonlinear terms of `Ŵ₂` in Part I, Section 6.4.9; questions `bb-steps` and
`bb-euler`)

## The idea

The Hölder form of the finite-rank velocity comparison bounds the weighted Hölder differences
`gⱼ(x - z) |Tⱼ(x) ψⱼ(x) - Tⱼ(z) ψⱼ(z)|` of the jet-corrected velocity-term difference
`T = velocityTermDifference c φ ψ Ŵ₂` on the pairs of the active disc. The near-origin estimates
(`exists_velocityTermDifference_holder_near`) and those away from the origin
(`exists_velocityTermDifference_holder_far`) are combined by a case analysis of the pairs: close
pairs near the origin by the increments, separated pairs near the origin by the sizes, pairs
that leave a disc of radius `a` at distance at least `a` from the inner point, and pairs beyond
`a` by the far increments or, at distance at least `a/2`, by the sizes. The gap weight is paid
by `gⱼ(h) |h|^{1/2} ≤ Gⱼ`.

## Main results

* `exists_finiteRankVelocityHolder`: the Hölder form of the finite-rank velocity comparison, the
  hypothesis `hW` of `InnerComparisons.exists_tendencyComparison`. For `γ ≤ 1/32` there are
  `K ≥ 0` and `ν₁ > 0`, chosen before `ν`, `δ`, the history and the time, such that at every
  bootstrap time and for every half-plane stream `ψ` of `ω`,
  `|Tⱼ(x) ψⱼ(x) - Tⱼ(z) ψⱼ(z)| gⱼ(x - z) ≤ K (δ + ν^{-γ})` on the pairs of the active disc (all
  profiles with `P.Spec`, all data and budgets with the bundle and the vorticity budgets of the
  modes).
* `abs_mul_holderWeight_sub_le_of_near_far`: the case analysis of the pairs, for a function `F`
  with near bounds inside a radius `2a` and far bounds between `a` and `Rₐ` (all such functions;
  the constant `12 Kₙ + 2 K_f + 2 (Kₙ + K_f)/√(a/2)` is given).

## Relations

The two halves are `exists_velocityTermDifference_holder_near` (`FiniteRankVelocityNear.lean`)
and `exists_velocityTermDifference_holder_far` (`FiniteRankVelocityFar.lean`); the gap bound is
`holderGap_mul_sqrt_norm_le` (`BoussinesqBlowup/Boundary/Stability/HolderLargeDistance.lean`).
`exists_twoPointComparisons` (`InnerInputs.lean`) passes `exists_finiteRankVelocityHolder` to
`InnerComparisons.exists_tendencyComparison` (`ComparisonForcingHolder.lean`) for the field
`tendency` of `TwoPointComparisons`, and `StrainForcingComparison.lean` uses it for the strain
forcing.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis, with `P.Spec`
and the bundle. The constants `K` and `ν₁` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The field -/

/-- **The weighted increments from the near and far estimates**: for a function `F` with, for some
`0 < a ≤ 1/8`, the near bounds `|F ψⱼ|(y) ≤ Kₙ σ |y|^{1/2}` (`|y| < 2a`) and
`|δ(F ψⱼ)| ≤ Kₙ σ |x - z|^{1/2}` (`32 |x - z| ≤ |x| < a`), and the far bounds `|F ψⱼ| ≤ K_f σ`
and `|δ(F ψⱼ)| ≤ K_f σ |x - z|^{1/2}` (`|x - z| ≤ a/2`) between `a` and `Rₐ`, every pair of the
quadrant inside `Rₐ` with `|x| ≤ |z|` has
`|F(x) ψⱼ(x) - F(z) ψⱼ(z)| ≤ (12 Kₙ + 2 K_f + 2 (Kₙ + K_f)/√(a/2)) σ |x - z|^{1/2}`: close pairs
near the origin by the increments, separated pairs near the origin by the sizes with
`|x|, |z| ≤ 33 |x - z|`, pairs reaching beyond `2a` from inside `a` at distance at least `a`, and
pairs beyond `a` by the far increments or, at distance at least `a/2`, the sizes. -/
theorem abs_mul_holderWeight_sub_le_of_near_far {F : ℝ^2 → ℝ} {j : Fin 3} {a Kn Kf Rₐ σ : ℝ}
    {x z : ℝ^2} (ha : 0 < a) (ha8 : a ≤ 1 / 8) (hKn : 0 ≤ Kn) (hKf : 0 ≤ Kf) (hσ : 0 ≤ σ)
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hle : ‖x‖ ≤ ‖z‖) (hxA : ‖x‖ ≤ Rₐ)
    (hzA : ‖z‖ ≤ Rₐ)
    (hN1 : ∀ y ∈ quadrant, ‖y‖ < 2 * a →
      |F y * holderWeight j y| ≤ Kn * σ * ‖y‖ ^ (1 / 2 : ℝ))
    (hN2 : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ < a → 32 * ‖x - z‖ ≤ ‖x‖ →
      |F x * holderWeight j x - F z * holderWeight j z| ≤ Kn * σ * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hF1 : ∀ y ∈ quadrant, a ≤ ‖y‖ → ‖y‖ ≤ Rₐ → |F y * holderWeight j y| ≤ Kf * σ)
    (hF2 : ∀ x ∈ quadrant, ∀ z ∈ quadrant, a ≤ ‖x‖ → a ≤ ‖z‖ → ‖x‖ ≤ Rₐ → ‖z‖ ≤ Rₐ →
      ‖x - z‖ ≤ a / 2 →
      |F x * holderWeight j x - F z * holderWeight j z| ≤ Kf * σ * ‖x - z‖ ^ (1 / 2 : ℝ)) :
    |F x * holderWeight j x - F z * holderWeight j z| ≤
      (12 * Kn + 2 * Kf + 2 * (Kn + Kf) / √(a / 2)) * σ * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set h := ‖x - z‖ with hhdef
  have hh0 : 0 ≤ h := norm_nonneg _
  have hsq : ‖x - z‖ ^ (1 / 2 : ℝ) = √h := (Real.sqrt_eq_rpow h).symm
  rw [hsq]
  have hsa : 0 < √(a / 2) := Real.sqrt_pos.2 (by positivity)
  set M := 12 * Kn + 2 * Kf + 2 * (Kn + Kf) / √(a / 2) with hMdef
  have hq : 0 ≤ 2 * (Kn + Kf) / √(a / 2) := by positivity
  -- a bound `Q σ √h` with `Q ≤ M`
  have hsmall : ∀ {Q : ℝ}, Q ≤ M →
      |F x * holderWeight j x - F z * holderWeight j z| ≤ Q * σ * √h →
      |F x * holderWeight j x - F z * holderWeight j z| ≤ M * σ * √h := fun hQM hb ↦
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQM hσ)
      (Real.sqrt_nonneg _))
  -- a bound `2 Q σ` at distance `h ≥ a/2` with `2 Q/√(a/2) ≤ M`
  have hlarge : a / 2 ≤ h → ∀ {Q : ℝ}, 0 ≤ Q → 2 * Q / √(a / 2) ≤ M →
      |F x * holderWeight j x - F z * holderWeight j z| ≤ 2 * Q * σ →
      |F x * holderWeight j x - F z * holderWeight j z| ≤ M * σ * √h := by
    intro hah Q hQ hQM hb
    have hsh : √(a / 2) ≤ √h := Real.sqrt_le_sqrt hah
    have h1 : 1 ≤ √h / √(a / 2) := by rw [le_div_iff₀ hsa, one_mul]; exact hsh
    calc _ ≤ 2 * Q * σ * (√h / √(a / 2)) := by
          have : 0 ≤ 2 * Q * σ := by positivity
          nlinarith
      _ = 2 * Q / √(a / 2) * σ * √h := by ring
      _ ≤ M * σ * √h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQM hσ) (Real.sqrt_nonneg _)
  have hzx : ‖z‖ ≤ ‖x‖ + h := by
    have := norm_sub_norm_le z x
    rw [norm_sub_rev] at this; linarith
  by_cases hxa : ‖x‖ < a
  · by_cases hclose : 32 * h ≤ ‖x‖
    · -- close pairs near the origin
      refine hsmall (Q := Kn) (by linarith) ?_
      have := hN2 x hx z hz hxa hclose
      rwa [hsq] at this
    by_cases hz2 : ‖z‖ < 2 * a
    · -- separated pairs near the origin
      push Not at hclose
      refine hsmall (Q := 12 * Kn) (by linarith) ?_
      have h36 : ∀ y : ℝ^2, ‖y‖ ≤ 36 * h → √‖y‖ ≤ 6 * √h := fun y hy ↦ by
        calc √‖y‖ ≤ √(36 * h) := Real.sqrt_le_sqrt hy
          _ = 6 * √h := by
              rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have hx36 := h36 x (by linarith)
      have hz36 := h36 z (by linarith)
      have h1 := hN1 x hx (by linarith)
      have h2 := hN1 z hz hz2
      rw [← Real.sqrt_eq_rpow] at h1 h2
      calc _ ≤ |F x * holderWeight j x| + |F z * holderWeight j z| := abs_sub _ _
        _ ≤ Kn * σ * √‖x‖ + Kn * σ * √‖z‖ := add_le_add h1 h2
        _ ≤ Kn * σ * (6 * √h) + Kn * σ * (6 * √h) :=
            add_le_add (mul_le_mul_of_nonneg_left hx36 (by positivity))
              (mul_le_mul_of_nonneg_left hz36 (by positivity))
        _ = 12 * Kn * σ * √h := by ring
    · -- pairs from inside `a` beyond `2a`
      push Not at hz2
      refine hlarge (by linarith) (Q := Kn + Kf) (by positivity) (by linarith) ?_
      have h1 := hN1 x hx (by linarith)
      have hx1 : ‖x‖ ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (by linarith) (by norm_num)
      have h1' : |F x * holderWeight j x| ≤ Kn * σ :=
        h1.trans (by have := mul_nonneg hKn hσ; nlinarith)
      have h2 := hF1 z hz (by linarith) hzA
      calc _ ≤ |F x * holderWeight j x| + |F z * holderWeight j z| := abs_sub _ _
        _ ≤ Kn * σ + Kf * σ := add_le_add h1' h2
        _ ≤ 2 * (Kn + Kf) * σ := by nlinarith [mul_nonneg hKn hσ, mul_nonneg hKf hσ]
  · push Not at hxa
    have hza : a ≤ ‖z‖ := hxa.trans hle
    by_cases hd : h ≤ a / 2
    · refine hsmall (Q := Kf) (by linarith) ?_
      have := hF2 x hx z hz hxa hza hxA hzA hd
      rwa [hsq] at this
    · push Not at hd
      refine hlarge hd.le (Q := Kf) hKf ?_ ?_
      · have : 2 * Kf / √(a / 2) ≤ 2 * (Kn + Kf) / √(a / 2) :=
          div_le_div_of_nonneg_right (by linarith) hsa.le
        linarith
      · calc _ ≤ |F x * holderWeight j x| + |F z * holderWeight j z| := abs_sub _ _
          _ ≤ Kf * σ + Kf * σ := add_le_add (hF1 x hx hxa hxA) (hF1 z hz hza hzA)
          _ = 2 * Kf * σ := by ring

/-- **The Hölder form of the finite-rank velocity comparison**, the hypothesis `hW` of
`InnerComparisons.exists_tendencyComparison` (used in `exists_twoPointComparisons`),
Part I, Section 6.4.9: from `P.Spec`, the
certificates and the vorticity budgets of the modes, for `γ ≤ 1/32`, the jet-corrected
velocity-term difference `T` on `Ŵ₂` has
`|Tⱼ(x) ψⱼ(x) - Tⱼ(z) ψⱼ(z)| gⱼ(x - z) ≤ K (δ + ν^{-γ})` on the pairs of the active disc:
near the origin from the increments with the radial gain
(`exists_velocityTermDifference_holder_near`), away from it from the velocity comparisons
(`exists_velocityTermDifference_holder_far`), assembled by
`abs_mul_holderWeight_sub_le_of_near_far` and the gap bound `holderGap_mul_sqrt_norm_le`. -/
theorem exists_finiteRankVelocityHolder (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ γ : ℝ}
    (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ →
      ∀ (S : SplitHistory) (t : ℝ), S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ ψ,
        IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ → ∀ j,
        ∀ q ∈ (EnergyComponent.holder j).domain,
          ‖q.1‖ ≤ S.activeRadius B t → ‖q.2‖ ≤ S.activeRadius B t →
          |(velocityTermDifference (S.scale t) (S.stream t) ψ
                (S.finiteRankPart P D χ ν t)).component j q.1 * holderWeight j q.1 -
              (velocityTermDifference (S.scale t) (S.stream t) ψ
                (S.finiteRankPart P D χ ν t)).component j q.2 * holderWeight j q.2| *
            holderGap j (q.1 - q.2) ≤ K * (δ + ν ^ (-γ)) := by
  obtain ⟨Kn, νn, a, hKn, hνn, ha, ha8, hN⟩ :=
    exists_velocityTermDifference_holder_near hP C hV (B := B) (χ := χ) (ν₂ := ν₂) (γ := γ)
  obtain ⟨Kf, νf, hKf, hνf, hF⟩ :=
    exists_velocityTermDifference_holder_far hP C hV (B := B) (χ := χ) (ν₂ := ν₂) hγ ha
      (by linarith)
  set M := 12 * Kn + 2 * Kf + 2 * (Kn + Kf) / √(a / 2) with hMdef
  have hM : 0 ≤ M := by positivity
  set Gs := ∑ k, holderGapBound k with hGs
  have hGb : ∀ k, 0 ≤ holderGapBound k := fun k ↦
    (mul_nonneg (holderGap_nonneg k 0) (Real.sqrt_nonneg _)).trans
      (holderGap_mul_sqrt_norm_le k 0)
  have hGk : ∀ k, holderGapBound k ≤ Gs := fun k ↦
    Finset.single_le_sum (f := holderGapBound) (fun k _ ↦ hGb k) (Finset.mem_univ k)
  refine ⟨M * Gs, max νn νf, mul_nonneg hM (Finset.sum_nonneg fun k _ ↦ hGb k),
    lt_max_of_lt_left (by linarith), fun ν hν δ hδ S t ht ψ hψ j q hq hq1 hq2 ↦ ?_⟩
  have hνn' : νn ≤ ν := (le_max_left _ _).trans hν
  have hνf' : νf ≤ ν := (le_max_right _ _).trans hν
  have hδn : δ ≤ νn⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hδf : δ ≤ νf⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_right _ _))
  have hν0 : 0 < ν := by linarith
  have hσ : 0 ≤ δ + ν ^ (-γ) :=
    add_nonneg ht.history.toIsSupportedHistory.delta_pos.le (Real.rpow_nonneg hν0.le _)
  obtain ⟨hN1, hN2⟩ := hN ν hνn' δ hδn S t ht ψ hψ j
  obtain ⟨hF1, hF2⟩ := hF ν hνf' δ hδf S t ht ψ hψ j
  obtain ⟨hx, hz, -⟩ := hq
  have hH : |(velocityTermDifference (S.scale t) (S.stream t) ψ
        (S.finiteRankPart P D χ ν t)).component j q.1 * holderWeight j q.1 -
      (velocityTermDifference (S.scale t) (S.stream t) ψ
        (S.finiteRankPart P D χ ν t)).component j q.2 * holderWeight j q.2| ≤
        M * (δ + ν ^ (-γ)) * ‖q.1 - q.2‖ ^ (1 / 2 : ℝ) := by
    rcases le_total ‖q.1‖ ‖q.2‖ with hle | hle
    · exact abs_mul_holderWeight_sub_le_of_near_far ha ha8 hKn hKf hσ hx hz hle hq1 hq2 hN1 hN2
        (fun y hy hay hyA ↦ hF1 y hy hay hyA) hF2
    · have h := abs_mul_holderWeight_sub_le_of_near_far ha ha8 hKn hKf hσ hz hx hle hq2 hq1 hN1
        hN2 (fun y hy hay hyA ↦ hF1 y hy hay hyA) hF2
      rwa [abs_sub_comm, norm_sub_rev] at h
  have hg := holderGap_mul_sqrt_norm_le j (q.1 - q.2)
  have hg0 := holderGap_nonneg j (q.1 - q.2)
  rw [← Real.sqrt_eq_rpow] at hH
  calc _ ≤ M * (δ + ν ^ (-γ)) * √‖q.1 - q.2‖ * holderGap j (q.1 - q.2) :=
        mul_le_mul_of_nonneg_right hH hg0
    _ = M * (δ + ν ^ (-γ)) * (holderGap j (q.1 - q.2) * √‖q.1 - q.2‖) := by ring
    _ ≤ M * (δ + ν ^ (-γ)) * holderGapBound j :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ M * Gs * (δ + ν ^ (-γ)) := by
        have := mul_le_mul_of_nonneg_left (hGk j) (mul_nonneg hM hσ)
        linarith

end Euler.BoundaryBlowup
