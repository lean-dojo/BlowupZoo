/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityHigher
public import EulerBlowup.Boundary.LocalTheory.CellStream
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The cut-off velocity of a cell stream

## Motivation

The velocity of the cell is singular on the axis `r = 0` and is estimated only near the wall
point, while a velocity law has to be defined and bounded on the whole closed upper half-plane.
How is the velocity cut off, and which of its estimates survive the cutoff? (step 1 of the
Euler outline, the local theory near the wall; question `bb-euler`)

## The idea

The velocity law of the wall is built from the velocity `u = (-φ_y + φ/r, φ_x)` of a cell stream
`φ`, `r = 1 - y`, multiplied by a smooth cutoff `η` equal to one on the closed disc of radius
`1/4` and vanishing outside the disc of radius `5/16` (`velocityCutoff`). The cut-off velocity
`cutVelocity φ = η u` is `C¹` on the plane for `C²` streams, linear in the stream, and vanishes
near every point outside the closed disc of radius `5/16`. On the closed upper half-plane `H̄`
it depends on the stream only through the vorticity and satisfies the estimates of the velocity
near the wall with constants independent of the datum:

* the size bound `|η u| ≤ C sup |f|`;
* the Kato bound and its homogeneous form for `α`-Hölder data.

The estimates hold inside the disc of radius `3/8`, which contains the support of `η`, so they
hold on `H̄` after the cutoff. The uniqueness is the size bound for the difference of two
streams of the same datum, with the bound zero.

## Main results

* `velocityCutoff`, `cutVelocity`: the cutoff and the cut-off velocity (definitions).
* `contDiff_cutVelocity`, `cutVelocity_sub`, `cutVelocity_eq_zero`, `fderiv_cutVelocity`,
  `fderiv_cutVelocity_eq_zero`, `norm_fderiv_cutVelocity_le`: regularity, linearity, support and
  the derivative of the cut-off velocity (**all** `C²` streams).
* `exists_norm_cutVelocity_le`: `|η u| ≤ C B` on `H̄`, for **all** data continuous on `H̄` with
  `|f| ≤ B` there and all cell streams of the data at the scale one.
* `cutVelocity_eq_of_isRescaledStream`: on `H̄` two cell streams of the same continuous datum
  have the same cut-off velocity (**all** data and streams).
* `exists_norm_fderiv_cutVelocity_le`: the Kato bound `C (1 + B log (2 + M) + B)` on `H̄`, for
  **all** `α ∈ (0, 1)` and `α`-Hölder data supported in a disc of radius `R ≤ 1/8`.
* `exists_norm_fderiv_cutVelocity_le_osgood`: the homogeneous Kato bound `C (φ_{2A+M}(η) + η)` on
  `H̄` for data bounded by `η ≤ A` (**all** `α ∈ (0, 1)` and `α`-Hölder data).

## Relations

The estimates inside the disc of radius `3/8` are `exists_norm_rescaledVelocity_le`
(`NearWallVelocitySize.lean`) and `exists_norm_fderivWithin_rescaledVelocity_le`,
`exists_norm_fderivWithin_rescaledVelocity_le_osgood` (`NearWallVelocityKato.lean`). The
linearity of the cell stream is `IsRescaledStream.sub` (`CellStream.lean`).

`WallLaw.lean` defines the velocity law of the wall as a limit of cut-off velocities.
`WallLawDerivative.lean` passes the two Kato bounds to the law. `WallLawLogLipschitz.lean`,
`WallLawHolder.lean` and `WallLawHigher.lean` prove the remaining estimates of the cut-off
velocity, and `WellPosednessContinuation.lean` uses its derivative outside the disc of radius
`1/4`.

## What stays open

The constants `C` are not computed. The radii `1/4` and `5/16` of the cutoff are fixed.
-/

@[expose] public noncomputable section

open Set Filter Metric
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### The cutoff -/

/-- The bump function of the cutoff: one on the closed disc of radius `1/4`, zero outside the disc
of radius `5/16`. -/
def velocityCutoffBump : ContDiffBump (0 : ℝ^2) where
  rIn := 1 / 4
  rOut := 5 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The cutoff of the velocity law of the wall. -/
def velocityCutoff : ℝ^2 → ℝ :=
  velocityCutoffBump

/-- The cutoff is smooth. -/
theorem contDiff_velocityCutoff : ContDiff ℝ (⊤ : ℕ∞) velocityCutoff :=
  velocityCutoffBump.contDiff

/-- The cutoff is one on the closed disc of radius `1/4`. -/
theorem velocityCutoff_eq_one {x : ℝ^2} (hx : ‖x‖ ≤ 1 / 4) : velocityCutoff x = 1 :=
  velocityCutoffBump.one_of_mem_closedBall (by simpa [velocityCutoffBump] using hx)

/-- The cutoff vanishes outside the disc of radius `5/16`. -/
theorem velocityCutoff_eq_zero {x : ℝ^2} (hx : 5 / 16 ≤ ‖x‖) : velocityCutoff x = 0 :=
  velocityCutoffBump.zero_of_le_dist (by simpa [velocityCutoffBump] using hx)

/-- The cutoff takes values in `[0, 1]`. -/
theorem abs_velocityCutoff_le (x : ℝ^2) : |velocityCutoff x| ≤ 1 := by
  change |velocityCutoffBump x| ≤ 1
  rw [abs_of_nonneg velocityCutoffBump.nonneg]
  exact velocityCutoffBump.le_one

/-- The cutoff has compact support. -/
theorem hasCompactSupport_velocityCutoff : HasCompactSupport velocityCutoff :=
  velocityCutoffBump.hasCompactSupport

/-- The derivatives of the cutoff of order at most `n` are bounded. -/
theorem exists_norm_iteratedFDeriv_velocityCutoff_le (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j ≤ n, ∀ x : ℝ^2, ‖iteratedFDeriv ℝ j velocityCutoff x‖ ≤ c :=
  hasCompactSupport_velocityCutoff.exists_bound_iteratedFDeriv contDiff_velocityCutoff n

/-- The derivative of the cutoff is bounded. -/
theorem exists_norm_fderiv_velocityCutoff_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ^2, ‖fderiv ℝ velocityCutoff x‖ ≤ c := by
  obtain ⟨c, hc, h⟩ := exists_norm_iteratedFDeriv_velocityCutoff_le 1
  exact ⟨c, hc, fun x ↦ by simpa [norm_iteratedFDeriv_one] using h 1 le_rfl x⟩

/-! ### The cut-off velocity -/

/-- The cut-off velocity `η (-φ_y + φ/r, φ_x)` of a stream function `φ`. -/
def cutVelocity (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  velocityCutoff x • rescaledVelocity 1 φ x

variable {f φ ψ : ℝ^2 → ℝ}

/-- The velocity is linear in differentiable streams. -/
theorem rescaledVelocity_sub (c : ℝ) (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (x : ℝ^2) :
    rescaledVelocity c (φ - ψ) x = rescaledVelocity c φ x - rescaledVelocity c ψ x := by
  have h0 := congrFun (hφ.partialDeriv_sub hψ (0 : Fin 2)) x
  have h1 := congrFun (hφ.partialDeriv_sub hψ (1 : Fin 2)) x
  simp only [Pi.sub_apply] at h0 h1
  ext i
  fin_cases i
  · simp [rescaledVelocity, h0, h1]
    ring
  · simp [rescaledVelocity, h0, h1]

/-- The cut-off velocity is linear in differentiable streams. -/
theorem cutVelocity_sub (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) :
    cutVelocity (φ - ψ) = cutVelocity φ - cutVelocity ψ := by
  funext x
  simp only [cutVelocity, Pi.sub_apply, rescaledVelocity_sub 1 hφ hψ x, smul_sub]

/-- The cut-off velocity vanishes outside the disc of radius `5/16`. -/
theorem cutVelocity_eq_zero (φ : ℝ^2 → ℝ) {x : ℝ^2} (hx : 5 / 16 ≤ ‖x‖) : cutVelocity φ x = 0 := by
  simp [cutVelocity, velocityCutoff_eq_zero hx]

/-- The cut-off velocity vanishes near every point outside the closed disc of radius `5/16`. -/
theorem cutVelocity_eventuallyEq_zero (φ : ℝ^2 → ℝ) {x : ℝ^2} (hx : 5 / 16 < ‖x‖) :
    cutVelocity φ =ᶠ[𝓝 x] 0 :=
  Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
    fun _ hy ↦ cutVelocity_eq_zero φ (le_of_lt hy)

/-- The derivative of the cut-off velocity vanishes outside the closed disc of radius `5/16`. -/
theorem fderiv_cutVelocity_eq_zero (φ : ℝ^2 → ℝ) {x : ℝ^2} (hx : 5 / 16 < ‖x‖) :
    fderiv ℝ (cutVelocity φ) x = 0 := by
  rw [(cutVelocity_eventuallyEq_zero φ hx).fderiv_eq]
  exact fderiv_const_apply _

/-- The cut-off velocity of a `C²` stream is `C¹` on the plane. -/
theorem contDiff_cutVelocity (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (cutVelocity φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (x 1) 1 with hx | hx
  · exact (contDiff_velocityCutoff.of_le (by exact_mod_cast le_top)).contDiffAt.smul
      (contDiffAt_rescaledVelocity hφ hx)
  · have hnorm : 5 / 16 < ‖x‖ := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
      linarith
    exact (contDiffAt_const (c := (0 : ℝ^2))).congr_of_eventuallyEq
      (cutVelocity_eventuallyEq_zero φ hnorm)

/-- The derivative of the cut-off velocity where `y < 1`, by the product rule. -/
theorem fderiv_cutVelocity (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : x 1 < 1) :
    fderiv ℝ (cutVelocity φ) x = velocityCutoff x • fderiv ℝ (rescaledVelocity 1 φ) x +
      (fderiv ℝ velocityCutoff x).smulRight (rescaledVelocity 1 φ x) :=
  fderiv_smul (contDiff_velocityCutoff.differentiable (by simp) x)
    ((contDiffAt_rescaledVelocity hφ hx).differentiableAt (by norm_num))

/-- The derivative within `H̄` of the velocity is its derivative where `y < 1`. -/
theorem fderivWithin_rescaledVelocity (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hx1 : x 1 < 1) :
    fderivWithin ℝ (rescaledVelocity 1 φ) H̄ x = fderiv ℝ (rescaledVelocity 1 φ) x :=
  ((contDiffAt_rescaledVelocity hφ hx1).differentiableAt (by norm_num)).fderivWithin
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (1 : Fin 2) x hx)

/-- A point of `H̄` in the closed disc of radius `3/8` has `y < 1`. -/
theorem apply_one_lt_one {x : ℝ^2} (hx : ‖x‖ ≤ 3 / 8) : x 1 < 1 := by
  have := PiLp.norm_apply_le x 1
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self (x 1)]

/-- The derivative of the cut-off velocity is bounded by the derivative and the size of the
velocity. -/
theorem norm_fderiv_cutVelocity_le (hφ : ContDiff ℝ 2 φ) {c : ℝ}
    (hc : ∀ x : ℝ^2, ‖fderiv ℝ velocityCutoff x‖ ≤ c) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hx1 : x 1 < 1) :
    ‖fderiv ℝ (cutVelocity φ) x‖ ≤ ‖fderivWithin ℝ (rescaledVelocity 1 φ) H̄ x‖ +
      c * ‖rescaledVelocity 1 φ x‖ := by
  rw [fderiv_cutVelocity hφ hx1, fderivWithin_rescaledVelocity hφ hx hx1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_velocityCutoff_le x)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

/-! ### Estimates -/

/-- **Size of the cut-off velocity**: `|η u| ≤ C sup_{H̄} |f|` on `H̄`. It is the bound of order
zero of the velocity law, and the convergence of the approximations of the law rests on it.
Proof: the size bound of the velocity inside the disc of radius `3/8`, where `|η| ≤ 1`; outside
the cut-off velocity vanishes. -/
theorem exists_norm_cutVelocity_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B : ℝ}, ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖cutVelocity φ x‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := exists_norm_rescaledVelocity_le
  refine ⟨C, hC, fun {f φ B} hf hB hφ x hx ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  rcases le_or_gt ‖x‖ (3 / 8) with hx3 | hx3
  · rw [cutVelocity, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_velocityCutoff_le x)).trans
      (h hf hB hφ x hx hx3)
  · rw [cutVelocity_eq_zero φ (by linarith), norm_zero]
    exact mul_nonneg hC hB0

/-- **Uniqueness**: on `H̄`, the cut-off velocity of a stream function of a datum continuous on
`H̄` depends only on the datum. It makes the velocity a function of the vorticity. Proof: the
difference of two streams is a stream of the zero datum, and the size bound with the bound
zero gives a zero cut-off velocity. -/
theorem cutVelocity_eq_of_isRescaledStream (hf : ContinuousOn f H̄) (hφ : IsRescaledStream 1 f φ)
    (hψ : IsRescaledStream 1 f ψ) {x : ℝ^2} (hx : 0 ≤ x 1) : cutVelocity φ x = cutVelocity ψ x := by
  obtain ⟨C, -, h⟩ := exists_norm_cutVelocity_le
  have h0 := h (hf.sub hf) (B := 0) (fun y _ ↦ by simp) (hφ.sub hψ) x hx
  rw [mul_zero, norm_le_zero_iff,
    cutVelocity_sub (hφ.contDiff.differentiable (by norm_num))
      (hψ.contDiff.differentiable (by norm_num)), Pi.sub_apply, sub_eq_zero] at h0
  exact h0

/-- **The Kato bound of the cut-off velocity** for `α`-Hölder data supported in the disc of
radius `1/8`. -/
theorem exists_norm_fderiv_cutVelocity_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {R B M : ℝ}, R ≤ 1 / 8 → ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (cutVelocity φ) x‖ ≤ C * (1 + B * Real.log (2 + M) + B) := by
  obtain ⟨CK, hCK, hK⟩ := exists_norm_fderivWithin_rescaledVelocity_le hα hα1
  obtain ⟨Cs, hCs, hs⟩ := exists_norm_rescaledVelocity_le
  obtain ⟨c, hc0, hc⟩ := exists_norm_fderiv_velocityCutoff_le
  refine ⟨CK + c * Cs, by positivity, fun {f φ R B M} hR hf hfR hM hM0 hB hφ x hx ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  have hlog : 0 ≤ Real.log (2 + M) := Real.log_nonneg (by linarith)
  have hQ : B ≤ 1 + B * Real.log (2 + M) + B := by nlinarith
  have hQ0 : 0 ≤ 1 + B * Real.log (2 + M) + B := hB0.trans hQ
  rcases le_or_gt ‖x‖ (3 / 8) with hx3 | hx3
  · refine (norm_fderiv_cutVelocity_le hφ.contDiff hc hx (apply_one_lt_one hx3)).trans ?_
    have h1 := hK hR hf hfR hM hM0 hB hφ x hx hx3
    have h2 := mul_le_mul_of_nonneg_left (hs hf hB hφ x hx hx3) hc0
    nlinarith [mul_le_mul_of_nonneg_left hQ (mul_nonneg hc0 hCs)]
  · rw [fderiv_cutVelocity_eq_zero φ (by linarith), norm_zero]
    positivity

/-- **The homogeneous Kato bound of the cut-off velocity** for `α`-Hölder data bounded by
`η ≤ A`. -/
theorem exists_norm_fderiv_cutVelocity_le_osgood {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {M η A : ℝ}, ContinuousOn f H̄ →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ η) → η ≤ A → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (cutVelocity φ) x‖ ≤
        C * (PDE.Analysis.osgoodModulus (2 * A + M) η + η) := by
  obtain ⟨CK, hCK, hK⟩ := exists_norm_fderivWithin_rescaledVelocity_le_osgood hα hα1
  obtain ⟨Cs, hCs, hs⟩ := exists_norm_rescaledVelocity_le
  obtain ⟨c, hc0, hc⟩ := exists_norm_fderiv_velocityCutoff_le
  refine ⟨CK + c * Cs, by positivity, fun {f φ M η A} hf hM hM0 hη hηA hφ x hx ↦ ?_⟩
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0 (by simp))
  have hosg : 0 ≤ PDE.Analysis.osgoodModulus (2 * A + M) η :=
    PDE.Analysis.osgoodModulus_nonneg hη0 (by linarith)
  have hQ : η ≤ PDE.Analysis.osgoodModulus (2 * A + M) η + η := by linarith
  rcases le_or_gt ‖x‖ (3 / 8) with hx3 | hx3
  · refine (norm_fderiv_cutVelocity_le hφ.contDiff hc hx (apply_one_lt_one hx3)).trans ?_
    have h1 := hK hf hM hM0 hη hηA hφ x hx hx3
    have h2 := mul_le_mul_of_nonneg_left (hs hf hη hφ x hx hx3) hc0
    nlinarith [mul_le_mul_of_nonneg_left hQ (mul_nonneg hc0 hCs)]
  · rw [fderiv_cutVelocity_eq_zero φ (by linarith), norm_zero]
    positivity

end Euler.BoundaryBlowup
