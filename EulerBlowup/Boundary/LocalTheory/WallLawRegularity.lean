/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WallLawDerivative
public import EulerBlowup.Boundary.LocalTheory.WallLawHigher
public import PDE.Analysis.Calculus.HalfPlaneSmoothingHigher
public import PDE.Analysis.Calculus.HolderLimitHigher
public import PDE.Fluid.HalfPlaneSystem.Law

/-!
# Regularity of the velocity law of the wall, and the law as a velocity law

## Motivation

Does the velocity law of the wall satisfy every hypothesis that the local theory of the
half-plane system puts on a velocity law? This module proves the last one, the higher
regularity, and assembles the answer: yes, for data supported in the disc of radius `1/16`
(step 1 of the Euler outline, the local theory near the wall; question `bb-euler`).

## The idea

For a datum `f` of class `C^{k,α}` within the closed upper half-plane `H̄`, `k ≥ 1`, supported in
the disc of radius `1/16`, with derivatives of order at most `k` and the Hölder constant of the
`k`-th bounded by `N`, the smoothings of order `k`, `halfPlaneSmoothingOf k εₙ f`, keep these
bounds up to the factor `2ᵏ (1 + Σ_{j ≤ k + 1} reflectionBound k j)`, so the cut-off velocities
of their cell streams are bounded in `C^{k+1,α}` on `H̄` uniformly in `n`. They converge to the
wall law, since the smoothings converge uniformly on `H̄` to the odd part of `f`
(`tendsto_cutVelocity_wallLaw`). By the limit theorem for uniform `C^{k,α}` bounds
(`PDE.Analysis.contDiffOn_of_tendsto`) the wall law is `C^{k+1}` within `H̄` and keeps the
bounds.

Together with the estimates of order zero and one this makes `wallLaw` a velocity law in the
sense of `HalfPlaneSystem.IsVelocityLaw` for data supported in the disc of radius `1/16`.

## Main results

* `exists_wallLaw_higher`: for **all** `k ≥ 1` and `α ∈ (0, 1)` there is a constant `C` such
  that for all data of class `C^{k,α}` within `H̄` with norms at most `N`, supported in a disc of
  radius `R ≤ 1/16`, the wall law is `C^{k+1}` within `H̄`, its derivatives of orders `j ≤ k + 1`
  are at most `C N` and the derivative of order `k + 1` is `α`-Hölder with constant `C N`.
* `isVelocityLaw_wall`: `wallLaw` is a velocity law for data supported in the disc of radius
  `1/16`, with the constants `wallLawConst` (a definition by choice from
  `exists_isVelocityLaw_wall`). It is **one example** of a velocity law, the one of the
  cylinder; the half-plane Biot-Savart law is the other one in these libraries.
* `nonneg_of_holder`: a Hölder constant on `H̄` is nonnegative (**all** functions with a Hölder
  bound on `H̄`).

## Relations

The fields of the velocity law come from: `wallLaw_congr`, `wallLaw_sub`,
`exists_norm_wallLaw_le` and `wallLaw_apply_one_eq_zero` (`WallLaw.lean`) for the order zero;
`contDiffOn_wallLaw`, `exists_norm_fderivWithin_wallLaw_le`,
`exists_norm_fderivWithin_wallLaw_le_osgood` and `exists_norm_fderivWithin_wallLaw_sub_le`
(`WallLawDerivative.lean`) for the order one; `exists_wallLaw_higher`, which rests on
`exists_cutVelocity_higher` (`WallLawHigher.lean`), for the higher orders.

`WellPosedness.lean` applies the general existence theorem
`HalfPlaneSystem.exists_maximalSolutionOf` to this law, to its Schauder estimate
`isHolderVelocityLaw_wall` (`WallLawHolder.lean`) and to the coefficient `wallCoefficient`. The
files `WellPosednessSolution.lean`, `WellPosednessUniqueness.lean`,
`WellPosednessContinuation.lean` and `WellPosednessSymmetry.lean` use `isVelocityLaw_wall` for
the solutions of the half-plane system with this law.

## What stays open

The constants `wallLawConst k α` are not computed. The law is a velocity law only for data
supported in the disc of radius `1/16`.
-/

@[expose] public noncomputable section

open Set Filter Metric PDE.Common PDE.Analysis
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- **Higher regularity of the wall law** for data of class `C^{k,α}` within `H̄`, `k ≥ 1`,
supported in the disc of radius `1/16`: the law is `C^{k+1}` within `H̄`, its derivatives of
orders `j ≤ k + 1` are at most `C N`, and the derivative of order `k + 1` is `α`-Hölder with
constant `C N`, where `N` bounds the `C^{k,α}` norms of the datum on `H̄`.

These are the last three fields of the velocity law. Proof: the smoothings of order `k` of the
datum keep its bounds up to a fixed factor, so the cut-off velocities of their cell streams are
bounded in `C^{k+1,α}` uniformly; they converge to the wall law, and the limit theorem for
uniform `C^{k+1,α}` bounds gives the regularity and the bounds of the limit. -/
theorem exists_wallLaw_higher {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ^2 → ℝ} {R N : ℝ}, R ≤ 1 / 16 → ContDiffOn ℝ k f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 → ‖iteratedFDerivWithin ℝ j f H̄ y‖ ≤ N) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖iteratedFDerivWithin ℝ k f H̄ y - iteratedFDerivWithin ℝ k f H̄ z‖ ≤
          N * ‖y - z‖ ^ α) →
      ContDiffOn ℝ (k + 1) (wallLaw f) H̄ ∧
      (∀ j ≤ k + 1, ∀ x : ℝ^2, 0 ≤ x 1 →
        ‖iteratedFDerivWithin ℝ j (wallLaw f) H̄ x‖ ≤ C * N) ∧
      ∀ x x' : ℝ^2, 0 ≤ x 1 → 0 ≤ x' 1 →
        ‖iteratedFDerivWithin ℝ (k + 1) (wallLaw f) H̄ x -
          iteratedFDerivWithin ℝ (k + 1) (wallLaw f) H̄ x'‖ ≤ C * N * ‖x - x'‖ ^ α := by
  obtain ⟨CH, hCH, hH⟩ := exists_cutVelocity_higher hk hα hα1
  set Rk := ∑ j ∈ Finset.range (k + 2), reflectionBound k j
  have hRk : ∀ j ≤ k + 1, reflectionBound k j ≤ Rk := fun j hj ↦
    Finset.single_le_sum (fun i _ ↦ reflectionBound_nonneg k i)
      (Finset.mem_range.2 (by omega))
  have hRk0 : 0 ≤ Rk := Finset.sum_nonneg fun i _ ↦ reflectionBound_nonneg k i
  set D : ℝ := 2 ^ k * (Rk + 1)
  have hD : 0 ≤ D := by positivity
  refine ⟨CH * D, by positivity, fun {f R N} hR hf hfR hfb hfh ↦ ?_⟩
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hfb 0 (Nat.zero_le _) 0 (by simp))
  have hfc : ContinuousOn f H̄ := hf.continuousOn
  set a : ℕ → ℝ^2 → ℝ := fun n ↦ halfPlaneSmoothingOf k (lawScale n) f
  have ha (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a n) :=
    contDiff_halfPlaneSmoothingOf (lawScale_pos n) hk hf
  have haR (n : ℕ) : ∀ x : ℝ^2, 1 / 8 < ‖x‖ → a n x = 0 := fun x hx ↦
    halfPlaneSmoothingOf_eq_zero hfR (by linarith [lawScale_le n])
  have hψ (n : ℕ) : IsRescaledStream 1 (a n) (cellStream (a n)) :=
    isRescaledStream_cellStream_of_contDiff (ha n)
      (isOddUnderCoordinateReflection_halfPlaneSmoothingOf (lawScale_pos n)) (haR n)
  have hwithin (n j : ℕ) {y : ℝ^2} (hy : 0 ≤ y 1) :
      iteratedFDerivWithin ℝ j (a n) H̄ y = iteratedFDeriv ℝ j (a n) y :=
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_coordinateHalfSpace (1 : Fin 2))
      ((ha n).of_le (by exact_mod_cast le_top)).contDiffAt hy
  -- Uniform `C^{k,α}` bounds of the smoothings.
  have hab (n : ℕ) : ∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 →
      ‖iteratedFDerivWithin ℝ j (a n) H̄ y‖ ≤ D * N := fun j hj y hy ↦ by
    rw [hwithin n j hy]
    refine (norm_iteratedFDeriv_halfPlaneSmoothingOf_le (lawScale_pos n) hk hf hfR hj
      (hfb j hj) y).trans ?_
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
    have h3 : reflectionBound k j * N ≤ (Rk + 1) * N :=
      mul_le_mul_of_nonneg_right (by linarith [hRk j (by omega)]) hN0
    calc (2 : ℝ) ^ j * (reflectionBound k j * N) ≤ 2 ^ k * ((Rk + 1) * N) :=
          mul_le_mul h2 h3 (mul_nonneg (reflectionBound_nonneg k j) hN0) (by positivity)
      _ = D * N := by ring
  have hah (n : ℕ) : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      ‖iteratedFDerivWithin ℝ k (a n) H̄ y - iteratedFDerivWithin ℝ k (a n) H̄ z‖ ≤
        D * N * ‖y - z‖ ^ α := fun y z hy hz ↦ by
    rw [hwithin n k hy, hwithin n k hz]
    refine (norm_iteratedFDeriv_halfPlaneSmoothingOf_sub_le (lawScale_pos n) hk hf hfR hα.le
      hα1.le hN0 (by simpa using hfh) y z).trans ?_
    have hq : 0 ≤ ‖y - z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
    have h3 : (reflectionBound k (k + 1) + 1) * N * ‖y - z‖ ^ α ≤ (Rk + 1) * N * ‖y - z‖ ^ α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hRk (k + 1) le_rfl])
        hN0) hq
    calc (2 : ℝ) ^ k * ((reflectionBound k (k + 1) + 1) * N * ‖y - z‖ ^ α)
        ≤ 2 ^ k * ((Rk + 1) * N * ‖y - z‖ ^ α) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = D * N * ‖y - z‖ ^ α := by ring
  have hU (n : ℕ) := hH ((ha n).of_le (by exact_mod_cast le_top)).contDiffOn (hab n) (hah n)
    (hψ n)
  -- Convergence of the cut-off velocities to the wall law.
  have hac (n : ℕ) : ContinuousOn (a n) H̄ := (ha n).continuous.continuousOn
  have hconv : TendstoUniformlyOn a (tangentialOddPart f) atTop H̄ :=
    tendstoUniformlyOn_halfPlaneSmoothingOf hk hf hfR lawScale_pos
      (fun n ↦ (lawScale_le n).trans (by norm_num)) tendsto_lawScale
  have hc := forall_norm_cutVelocity_sub_le hac hac hψ hψ
    (forall_abs_sub_le_of_tendstoUniformlyOn hconv hconv)
  have hlim : ∀ y : ℝ^2, 0 ≤ y 1 →
      Tendsto (fun n ↦ cutVelocity (cellStream (a n)) y) atTop (𝓝 (wallLaw f y)) :=
    fun y hy ↦ tendsto_cutVelocity_wallLaw hfc hR hfR hac hψ hconv hy
  obtain ⟨hcd, hder⟩ := contDiffOn_of_tendsto (I := (univ : Set Unit))
    (g := fun n _ ↦ cutVelocity (cellStream (a n))) (k := k + 1) (N := CH * (D * N)) hα hα1.le
    (by positivity) (fun n _ _ ↦ (hU n).1) (fun n _ _ ↦ (hU n).2.1)
    (fun n _ _ ↦ (hU n).2.2)
    (fun ε hε ↦ (hc ε hε).imp fun n₀ h n hn m hm _ _ y hy ↦ h n hn m hm y hy) (mem_univ ())
    hlim
  refine ⟨hcd, fun j hj x hx ↦ ?_, fun x x' hx hx' ↦ ?_⟩
  · refine le_of_tendsto (hder j hj x hx).norm (Eventually.of_forall fun n ↦ ?_)
    rw [show CH * D * N = CH * (D * N) by ring]
    exact (hU n).2.1 j hj x hx
  · refine le_of_tendsto ((hder (k + 1) le_rfl x hx).sub (hder (k + 1) le_rfl x' hx')).norm
      (Eventually.of_forall fun n ↦ ?_)
    rw [show CH * D * N = CH * (D * N) by ring]
    exact (hU n).2.2 x x' hx hx'

/-! ### The wall law as a velocity law -/

/-- A Hölder constant on `H̄` is nonnegative. -/
theorem nonneg_of_holder {f : ℝ^2 → ℝ} {M α : ℝ}
    (hM : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) : 0 ≤ M := by
  have h := hM 0 (EuclideanSpace.single 1 1) (by simp) (by simp)
  have hn : ‖(0 : ℝ^2) - EuclideanSpace.single 1 1‖ = 1 := by
    rw [zero_sub, norm_neg]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 1 1).trans (by norm_num)
  rw [hn, Real.one_rpow, mul_one] at h
  exact (abs_nonneg _).trans h

/-- **The wall law is a velocity law** for data supported in the disc of radius `1/16`, for some
constants. -/
theorem exists_isVelocityLaw_wall :
    ∃ C : ℕ → ℝ → ℝ, HalfPlaneSystem.IsVelocityLaw wallLaw (1 / 16) C := by
  classical
  -- The constants of the size bound, of the log-Lipschitz bound, of the two Kato bounds for
  -- each exponent, and of the higher regularity for each order and exponent.
  obtain ⟨Cs, hCs, hs⟩ := exists_norm_wallLaw_le
  obtain ⟨CL, hCL, hL⟩ := exists_norm_fderivWithin_wallLaw_sub_le
  choose CK hCK hK using fun (α : ℝ) (h : 0 < α ∧ α < 1) ↦
    exists_norm_fderivWithin_wallLaw_le h.1 h.2
  choose CO hCO hO using fun (α : ℝ) (h : 0 < α ∧ α < 1) ↦
    exists_norm_fderivWithin_wallLaw_le_osgood h.1 h.2
  choose CH hCH hH using fun (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (h : 0 < α ∧ α < 1) ↦
    exists_wallLaw_higher hk h.1 h.2
  -- One function of the order and the exponent: the higher constants for `k ≥ 1`, the larger
  -- Kato constant for `k = 0` and `α ∈ (0, 1)`, the size and log-Lipschitz constants otherwise.
  let C : ℕ → ℝ → ℝ := fun k α ↦
    if h : 0 < α ∧ α < 1 then
      if hk : 1 ≤ k then CH k hk α h else max (CK α h) (CO α h)
    else max Cs CL
  have hC00 : C 0 0 = max Cs CL := dite_eq_right (by norm_num)
  have hC0 (α : ℝ) (h : 0 < α ∧ α < 1) : C 0 α = max (CK α h) (CO α h) := by
    change (if h : 0 < α ∧ α < 1 then
      if hk : 1 ≤ 0 then CH 0 hk α h else max (CK α h) (CO α h) else max Cs CL) = _
    rw [dite_eq_left h, dite_eq_right (by omega)]
  have hCk (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (h : 0 < α ∧ α < 1) : C k α = CH k hk α h := by
    change (if h : 0 < α ∧ α < 1 then
      if hk : 1 ≤ k then CH k hk α h else max (CK α h) (CO α h) else max Cs CL) = _
    rw [dite_eq_left h, dite_eq_left hk]
  have hnonneg (k : ℕ) (α : ℝ) : 0 ≤ C k α := by
    by_cases h : 0 < α ∧ α < 1
    · by_cases hk : 1 ≤ k
      · rw [hCk k hk α h]
        exact hCH k hk α h
      · obtain rfl : k = 0 := by omega
        rw [hC0 α h]
        exact (hCK α h).trans (le_max_left _ _)
    · change (if h : 0 < α ∧ α < 1 then
        if hk : 1 ≤ k then CH k hk α h else max (CK α h) (CO α h) else max Cs CL) ≥ 0
      rw [dite_eq_right h]
      exact hCs.trans (le_max_left _ _)
  -- The estimates of orders zero and one with the constants `C 0 0` and `C 0 α`.
  have hsize : ∀ {f : ℝ^2 → ℝ} {R B : ℝ}, R ≤ 1 / 16 → ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) → (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖wallLaw f x‖ ≤ C 0 0 * B := fun {f R B} hR hf hfR hB x hx ↦ by
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
    rw [hC00]
    exact (hs hR hf hfR hB x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0)
  have hkato : ∀ {f : ℝ^2 → ℝ} {R B M α : ℝ}, 0 < α → α < 1 → R ≤ 1 / 16 →
      ContinuousOn f H̄ → (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → ∀ x : ℝ^2, 0 ≤ x 1 →
        ‖fderivWithin ℝ (wallLaw f) H̄ x‖ ≤ C 0 α * (1 + B * Real.log (2 + M) + B) :=
    fun {f R B M α} hα hα1 hR hf hfR hM hM0 hB x hx ↦ by
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
      have hlog : 0 ≤ Real.log (2 + M) := Real.log_nonneg (by linarith)
      rw [hC0 α ⟨hα, hα1⟩]
      exact (hK α ⟨hα, hα1⟩ hR hf hfR hM hM0 hB x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hosgood : ∀ {f : ℝ^2 → ℝ} {R M α η A : ℝ}, 0 < α → α < 1 → R ≤ 1 / 16 →
      ContinuousOn f H̄ → (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ η) → η ≤ A → ∀ x : ℝ^2, 0 ≤ x 1 →
        ‖fderivWithin ℝ (wallLaw f) H̄ x‖ ≤ C 0 α * (osgoodModulus (2 * A + M) η + η) :=
    fun {f R M α η A} hα hα1 hR hf hfR hM hM0 hη hηA x hx ↦ by
      have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0 (by simp))
      have hosg : 0 ≤ osgoodModulus (2 * A + M) η := osgoodModulus_nonneg hη0 (by linarith)
      rw [hC0 α ⟨hα, hα1⟩]
      exact (hO α ⟨hα, hα1⟩ hR hf hfR hM hM0 hη hηA x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hlogLip : ∀ {f : ℝ^2 → ℝ} {R B₁ : ℝ}, R ≤ 1 / 16 → ContDiffOn ℝ 1 f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderivWithin ℝ f H̄ y‖ ≤ B₁) →
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖fderivWithin ℝ (wallLaw f) H̄ y - fderivWithin ℝ (wallLaw f) H̄ z‖ ≤
          C 0 0 * B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖)) :=
    fun {f R B₁} hR hf hfR hB₁ y z hy hz ↦ by
      have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0 (by simp))
      have hlog : 0 ≤ Real.posLog (1 / ‖y - z‖) := Real.posLog_nonneg
      have hq : 0 ≤ B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖)) := by positivity
      rw [hC00]
      refine (hL hR hf hfR hB₁ y z hy hz).trans ?_
      calc CL * B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖))
          = CL * (B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖))) := by ring
        _ ≤ max Cs CL * (B₁ * ‖y - z‖ * (1 + Real.posLog (1 / ‖y - z‖))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hq
        _ = _ := by ring
  exact ⟨C, hnonneg, fun h x _ ↦ by rw [wallLaw_congr h],
    fun hR hf hfR hg hgR x hx ↦ wallLaw_sub hR hf hfR hg hgR hx, hsize,
    fun hα hα1 hR hf hfR hM ↦
      (contDiffOn_wallLaw hf hR hfR hα hα1 (nonneg_of_holder hM) hM).1,
    hkato, hosgood, fun hR hf hfR x hx ↦ wallLaw_apply_one_eq_zero hR hf hfR hx, hlogLip,
    fun {k f R N α} hk hα hα1 hR hf hfR hfb hfh ↦ (hH k hk α ⟨hα, hα1⟩ hR hf hfR hfb hfh).1,
    fun {k f R N α} hk hα hα1 hR hf hfR hfb hfh j hj x hx ↦ by
      rw [hCk k hk α ⟨hα, hα1⟩]
      exact (hH k hk α ⟨hα, hα1⟩ hR hf hfR hfb hfh).2.1 j hj x hx,
    fun {k f R N α} hk hα hα1 hR hf hfR hfb hfh x x' hx hx' ↦ by
      rw [hCk k hk α ⟨hα, hα1⟩]
      exact (hH k hk α ⟨hα, hα1⟩ hR hf hfR hfb hfh).2.2 x x' hx hx'⟩

/-- The constants of the wall law. -/
def wallLawConst : ℕ → ℝ → ℝ :=
  exists_isVelocityLaw_wall.choose

/-- **The wall law is a velocity law** for data supported in the disc of radius `1/16`, with the
constants `wallLawConst`. This is what lets the general local theory of the half-plane system
run for the Euler equations near the wall. Proof: the fields are the estimates of orders zero
and one of `WallLaw.lean` and `WallLawDerivative.lean` and the higher regularity
`exists_wallLaw_higher`, with one choice of constants. -/
theorem isVelocityLaw_wall : HalfPlaneSystem.IsVelocityLaw wallLaw (1 / 16) wallLawConst :=
  exists_isVelocityLaw_wall.choose_spec

end Euler.BoundaryBlowup
