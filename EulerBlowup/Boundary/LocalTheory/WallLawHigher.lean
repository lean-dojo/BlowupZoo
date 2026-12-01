/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WallLawVelocity
public import PDE.Analysis.Calculus.HolderInterpolation

/-!
# Higher regularity of the cut-off velocity

## Motivation

The higher regularity of the velocity of the cell is known inside the disc of radius `3/8`. A
velocity law has to satisfy it on the whole closed upper half-plane. Does the cut-off velocity
do so? (step 1 of the Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

For a datum `f` of class `C^{k,α}` within the closed upper half-plane `H̄`, `k ≥ 1`, with
derivatives of order at most `k` and the Hölder constant of the `k`-th bounded by `N`, the
cut-off velocity `η u` of a cell stream of `f` is `C^{k+1}` within `H̄`, its derivatives of order
at most `k + 1` are at most `C N` and the derivative of order `k + 1` is `α`-Hölder on `H̄` with
constant `C N`. Inside the disc of radius `3/8` this is the Leibniz rule for the bilinear map
`(a, v) ↦ a v` applied to the smooth cutoff and the bounds of the velocity. For the Hölder bound
of two points that are not both in that disc: points at distance at least `1/32` use the bound
of the derivatives, and closer points both lie outside the disc of radius `5/16`, where `η u`
vanishes.

## Main results

* `exists_cutVelocity_higher`: for **all** `k ≥ 1` and `α ∈ (0, 1)` there is a constant `C` such
  that the regularity, the bounds `C N` and the Hölder bound `C N` on `H̄` hold for all data of
  class `C^{k,α}` within `H̄` with norms at most `N` and all cell streams of the data at the
  scale one.
* `iteratedFDerivWithin_cutVelocity_eq_zero`: the derivatives within `H̄` of the cut-off velocity
  vanish outside the closed disc of radius `5/16` (**all** streams and orders).
* `one_div_thirtyTwo_le_rpow`: `d^α ≥ 1/32` for `d ≥ 1/32` and `0 < α ≤ 1` (**all** such `d` and
  `α`).

## Relations

The bounds of the velocity inside the disc of radius `3/8` are `exists_rescaledVelocity_higher`
(`NearWallVelocityHigher.lean`). The cutoff `velocityCutoff`, the bounds of its derivatives
`exists_norm_iteratedFDeriv_velocityCutoff_le` and the cut-off velocity `cutVelocity` are from
`WallLawVelocity.lean`. The Leibniz bounds for bilinear maps are from the library.

`WallLawRegularity.lean` applies the theorem to smoothings of the datum and passes to the limit
(`exists_wallLaw_higher`). `WallLawHolder.lean` uses `one_div_thirtyTwo_le_rpow` for the same
case distinction at order one.

## What stays open

The constant `C` is not computed. The vorticity is not assumed to have small support here; the
support enters when the theorem is applied to the wall law.
-/

@[expose] public noncomputable section

open Set Filter Metric
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {φ : ℝ^2 → ℝ}

/-- The derivatives within `H̄` of the cut-off velocity vanish outside the closed disc of radius
`5/16`. -/
theorem iteratedFDerivWithin_cutVelocity_eq_zero (φ : ℝ^2 → ℝ) (j : ℕ) {x : ℝ^2}
    (hx : 5 / 16 < ‖x‖) : iteratedFDerivWithin ℝ j (cutVelocity φ) H̄ x = 0 := by
  rw [((cutVelocity_eventuallyEq_zero φ hx).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
    (cutVelocity_eq_zero φ hx.le) j]
  exact congrFun iteratedFDerivWithin_fun_zero x

/-- For `0 < α ≤ 1`, a distance of at least `1/32` has `α`-th power at least `1/32`. -/
theorem one_div_thirtyTwo_le_rpow {d α : ℝ} (hd : 1 / 32 ≤ d) (hα : 0 < α) (hα1 : α ≤ 1) :
    1 / 32 ≤ d ^ α := by
  calc (1 / 32 : ℝ) = (1 / 32) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 / 32) ^ α := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
    _ ≤ d ^ α := Real.rpow_le_rpow (by norm_num) hd hα.le

/-- **Higher regularity of the cut-off velocity** for data of class `C^{k,α}` within `H̄`,
`k ≥ 1`: for data with derivatives of orders `j ≤ k` at most `N` and `Dᵏf` `α`-Hölder with
constant `N` on `H̄`, the cut-off velocity of a cell stream is `C^{k+1}` within `H̄`, its
derivatives of orders `j ≤ k + 1` are at most `C N` on `H̄`, and the derivative of order `k + 1`
is `α`-Hölder on `H̄` with constant `C N`.

It is the form of the higher regularity that a velocity law needs, on all of `H̄`. Proof: inside
the disc of radius `3/8` the Leibniz bounds for the product of the cutoff and the velocity;
outside the disc of radius `5/16` the cut-off velocity vanishes; two points at distance at
least `1/32` are handled by the bound of the derivatives. -/
theorem exists_cutVelocity_higher {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {N : ℝ}, ContDiffOn ℝ k f H̄ →
      (∀ j ≤ k, ∀ y : ℝ^2, 0 ≤ y 1 → ‖iteratedFDerivWithin ℝ j f H̄ y‖ ≤ N) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖iteratedFDerivWithin ℝ k f H̄ y - iteratedFDerivWithin ℝ k f H̄ z‖ ≤
          N * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ →
      ContDiffOn ℝ (k + 1) (cutVelocity φ) H̄ ∧
      (∀ j ≤ k + 1, ∀ x : ℝ^2, 0 ≤ x 1 →
        ‖iteratedFDerivWithin ℝ j (cutVelocity φ) H̄ x‖ ≤ C * N) ∧
      ∀ x x' : ℝ^2, 0 ≤ x 1 → 0 ≤ x' 1 →
        ‖iteratedFDerivWithin ℝ (k + 1) (cutVelocity φ) H̄ x -
          iteratedFDerivWithin ℝ (k + 1) (cutVelocity φ) H̄ x'‖ ≤ C * N * ‖x - x'‖ ^ α := by
  obtain ⟨CV, hCV, hV⟩ := exists_rescaledVelocity_higher hk hα hα1
  obtain ⟨cη, hcη, hη⟩ := exists_norm_iteratedFDeriv_velocityCutoff_le (k + 2)
  set Kb := 2 ^ (k + 1) * (cη * CV)
  set Kh := 2 ^ (k + 1) * (6 * (cη * CV))
  have hKb : 0 ≤ Kb := by positivity
  have hKh : 0 ≤ Kh := by positivity
  refine ⟨64 * Kb + Kh, by positivity, fun {f φ N} hf hfb hfh hφ ↦ ?_⟩
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hfb 0 (Nat.zero_le _) 0 (by simp))
  obtain ⟨hcd, hb, hh⟩ := hV hf hfb hfh hφ
  set u := rescaledVelocity 1 φ
  set S : Set (ℝ^2) := H̄ ∩ ball 0 (3 / 8)
  have hSc : Convex ℝ S := PDE.Analysis.convex_closedUpperHalfPlane.inter (convex_ball _ _)
  have hSu : UniqueDiffOn ℝ S :=
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (1 : Fin 2)).inter isOpen_ball
  have hS {g : ℝ^2 → ℝ^2} {j : ℕ} {x : ℝ^2} (hx : x ∈ S) :
      iteratedFDerivWithin ℝ j g S x = iteratedFDerivWithin ℝ j g H̄ x :=
    iteratedFDerivWithin_inter_open isOpen_ball hx.2
  have hxS {x : ℝ^2} (hx : x ∈ S) : ‖x‖ ≤ 3 / 8 := by
    have := hx.2
    rw [mem_ball, dist_zero_right] at this
    exact this.le
  have huS : ContDiffOn ℝ (k + 1) u S :=
    hcd.mono (inter_subset_inter_right _ (ball_subset_ball (by norm_num)))
  have hηS (n : ℕ) : ContDiffOn ℝ n velocityCutoff S :=
    (contDiff_velocityCutoff.of_le (by exact_mod_cast le_top)).contDiffOn
  have hηb (n : ℕ) (hn : n ≤ k + 2) :
      ∀ j ≤ n, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j velocityCutoff S x‖ ≤ cη := fun j hj x hx ↦ by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hSu
      ((contDiff_velocityCutoff.of_le (by exact_mod_cast le_top)).contDiffAt) hx]
    exact hη j (hj.trans hn) x
  have hub : ∀ j ≤ k + 1, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j u S x‖ ≤ CV * N :=
    fun j hj x hx ↦ by rw [hS hx]; exact hb j hj x hx.1 (hxS hx)
  set B : ℝ →L[ℝ] ℝ^2 →L[ℝ] ℝ^2 := ContinuousLinearMap.lsmul ℝ ℝ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have hcut : (fun y ↦ B (velocityCutoff y) (u y)) = cutVelocity φ := rfl
  -- Bounds and Hölder bound inside the disc of radius `3/8`.
  have hbS : ∀ j ≤ k + 1, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ j (cutVelocity φ) H̄ x‖ ≤ Kb * N := fun j hj x hx ↦ by
    rw [← hS hx, ← hcut]
    refine (PDE.Analysis.norm_iteratedFDerivWithin_bilinear_le_mul B hSu (hηS j)
      (huS.of_le (by exact_mod_cast hj)) (hηb j (by omega)) (fun i hi ↦ hub i (hi.trans hj))
      hx).trans ?_
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hj
    have h3 : 0 ≤ (2 : ℝ) ^ j * (cη * (CV * N)) := by positivity
    calc ‖B‖ * (2 ^ j * (cη * (CV * N))) ≤ 1 * (2 ^ j * (cη * (CV * N))) :=
          mul_le_mul_of_nonneg_right hB h3
      _ ≤ Kb * N := by
          rw [one_mul]
          have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ cη * (CV * N))
          calc (2 : ℝ) ^ j * (cη * (CV * N)) ≤ 2 ^ (k + 1) * (cη * (CV * N)) := this
            _ = Kb * N := by ring
  have hhS : ∀ x ∈ S, ∀ x' ∈ S,
      ‖iteratedFDerivWithin ℝ (k + 1) (cutVelocity φ) H̄ x -
        iteratedFDerivWithin ℝ (k + 1) (cutVelocity φ) H̄ x'‖ ≤ Kh * N * ‖x - x'‖ ^ α := by
    intro x hx x' hx'
    rw [← hS hx, ← hS hx', ← hcut]
    refine (PDE.Analysis.norm_iteratedFDerivWithin_bilinear_sub_le_rpow B hSc hSu (hηS _) huS
      hα hα1.le (hηb (k + 1 + 1) le_rfl) hub (fun y hy z hz ↦ ?_) hx hx').trans ?_
    · rw [hS hy, hS hz]
      exact hh y z hy.1 hz.1 (hxS hy) (hxS hz)
    · have hq : 0 ≤ ‖x - x'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
      have h3 : 0 ≤ 2 ^ (k + 1) * (6 * (cη * (CV * N))) := by positivity
      calc ‖B‖ * (2 ^ (k + 1) * (6 * (cη * (CV * N)))) * ‖x - x'‖ ^ α
          ≤ 1 * (2 ^ (k + 1) * (6 * (cη * (CV * N)))) * ‖x - x'‖ ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB h3) hq
        _ = Kh * N * ‖x - x'‖ ^ α := by ring
  -- Global statements on `H̄`.
  have hbH : ∀ j ≤ k + 1, ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖iteratedFDerivWithin ℝ j (cutVelocity φ) H̄ x‖ ≤ Kb * N := fun j hj x hx ↦ by
    rcases lt_or_ge ‖x‖ (3 / 8) with hx3 | hx3
    · exact hbS j hj x ⟨hx, by simpa using hx3⟩
    · rw [iteratedFDerivWithin_cutVelocity_eq_zero φ j (by linarith), norm_zero]
      positivity
  refine ⟨fun x hx ↦ ?_, fun j hj x hx ↦ (hbH j hj x hx).trans ?_, fun x x' hx hx' ↦ ?_⟩
  · rcases lt_or_ge ‖x‖ (3 / 8) with hx3 | hx3
    · have hxS' : x ∈ S := ⟨hx, by simpa using hx3⟩
      exact ((hηS (k + 1)).smul huS x hxS').mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hxS'.2))
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (cutVelocity_eventuallyEq_zero φ (by linarith))).contDiffWithinAt
  · nlinarith
  · have hd0 : 0 ≤ ‖x - x'‖ := norm_nonneg _
    have hq : 0 ≤ ‖x - x'‖ ^ α := Real.rpow_nonneg hd0 α
    by_cases hin : ‖x‖ < 3 / 8 ∧ ‖x'‖ < 3 / 8
    · refine (hhS x ⟨hx, by simpa using hin.1⟩ x' ⟨hx', by simpa using hin.2⟩).trans ?_
      have : 0 ≤ 64 * Kb * N * ‖x - x'‖ ^ α := by positivity
      nlinarith
    rcases le_or_gt (1 / 32) ‖x - x'‖ with hfar | hnear
    · have h1 := hbH (k + 1) le_rfl x hx
      have h2 := hbH (k + 1) le_rfl x' hx'
      have hr := one_div_thirtyTwo_le_rpow hfar hα hα1.le
      have : 0 ≤ Kh * N * ‖x - x'‖ ^ α := by positivity
      have : 0 ≤ Kb * N := by positivity
      calc _ ≤ ‖iteratedFDerivWithin ℝ (k + 1) (cutVelocity φ) H̄ x‖ +
            ‖iteratedFDerivWithin ℝ (k + 1) (cutVelocity φ) H̄ x'‖ := norm_sub_le _ _
        _ ≤ 64 * Kb * N * ‖x - x'‖ ^ α := by nlinarith
        _ ≤ (64 * Kb + Kh) * N * ‖x - x'‖ ^ α := by nlinarith
    · have hxx : 5 / 16 < ‖x‖ ∧ 5 / 16 < ‖x'‖ := by
        have h1 := norm_sub_norm_le x x'
        have h2 := norm_sub_norm_le x' x
        rw [norm_sub_rev x' x] at h2
        rcases not_and_or.mp hin with h | h <;> push Not at h <;> constructor <;> linarith
      rw [iteratedFDerivWithin_cutVelocity_eq_zero φ _ hxx.1,
        iteratedFDerivWithin_cutVelocity_eq_zero φ _ hxx.2, sub_zero, norm_zero]
      positivity

end Euler.BoundaryBlowup
