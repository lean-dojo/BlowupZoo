/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.StreamBounds

/-!
# The size of the stream function of the cell

## Motivation

How large can the stream function of the cell be when the vorticity is bounded? The estimates of
the velocity near the wall start from a sup bound of the stream function, before any derivative
is estimated (step 1 of the Euler outline, the local theory near the wall; question `bb-euler`).

## The idea

If `φ` is the stream function of the cell at the scale `C_l > 0` (`IsRescaledStream`) of a
vorticity bounded by `B` on the closed upper half-plane, then `|φ| ≤ B / (4 C_l²)` on the closed
cell. The mechanism is a maximum principle with a barrier. The physical stream `C_l² φ` at the
meridian points of the rectangle `0 ≤ r ≤ 1`, `|z| ≤ 1` solves
`-(∂_rr + r⁻¹ ∂_r + ∂_zz) φ̃ + r⁻² φ̃ = r ω` with `|r ω| ≤ B`, vanishes on the boundary of the
rectangle, and the barrier `(1 - r²)/4`, whose stream operator is at least one, gives
`|φ̃| ≤ B (1 - r²)/4` by the comparison principle of the cylinder.

## Main results

* `IsRescaledStream.abs_le`: `|φ| ≤ B / (4 C_l²)` on the closed cell, for **all** scales
  `C_l > 0`, all rescaled stream functions and all bounds `B` of the vorticity on the closed
  upper half-plane.

## Relations

The change of variables is `rescaledPoint` with `streamOperator_unscaled` (the rescaled operator
is the physical stream operator), and the boundary values are
`IsRescaledStream.eq_zero_on_boundary`; all three are in `StreamBounds.lean`. The barrier and the
comparison principle of the cylinder are from the library.

`NearWallVelocityStream.lean` uses the bound at the scale one, `|φ| ≤ B/4`, as the starting point
of the bounds of the localized stream (`abs_weightedStream_le`). The bound `abs_rescaledStream_le`
of `StreamBounds.lean` (Part I, Lemma 6.4) is a different one: it holds away from the support of
the vorticity and uses the logarithmic kernel.

## What stays open

Nothing in this module. The bound does not use the support of the vorticity.
-/

@[expose] public section

noncomputable section

open Set Euler.Cylinder
open PDE (laplacian)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- **Size of the stream function of the cell.** If `IsRescaledStream c ω φ` with `c > 0` and
`|ω| ≤ B` on the closed upper half-plane, then `|φ| ≤ B / (4 c²)` on the closed cell. It is the
first bound of the velocity estimates near the wall. Proof: in the physical variables the stream
function vanishes on the boundary of the rectangle `0 ≤ r ≤ 1`, `|z| ≤ 1` and its stream
operator is at most `B` in absolute value, so the comparison principle with the barrier
`B (1 - r²)/4` applies to `φ̃` and to `-φ̃`. -/
theorem IsRescaledStream.abs_le {c : ℝ} (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) {B : ℝ} (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |ω y| ≤ B) {x : ℝ^2}
    (hx : x ∈ closedRescaledCell c) : |φ x| ≤ B / (4 * c ^ 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  -- The physical stream `φ̃(q) = c² φ(T q)` on the meridian rectangle.
  set T := rescaledPoint c
  set φt : ℝ^2 → ℝ := fun q ↦ c ^ 2 * φ (T q)
  have hφ2 : ContDiff ℝ 2 φ := hφ.contDiff
  have hT2 : ContDiff ℝ 2 T := (contDiff_rescaledPoint c).of_le (by norm_num)
  have hφt : ContDiff ℝ 2 φt := contDiff_const.mul (hφ2.comp hT2)
  have hb2 : ContDiff ℝ 2 wallBarrier := contDiff_wallBarrier.of_le (by norm_num)
  have hBb : ContDiff ℝ 2 (fun q ↦ B * wallBarrier q) := contDiff_const.mul hb2
  set K := closedMeridianRectangle (-1) 1
  set U := meridianRectangle (-1) 1
  -- Its stream operator is `r ω`, which is at most `B` in absolute value.
  have hop : ∀ q ∈ U, streamOperator φt q = q 0 * ω (T q) := by
    intro q hq
    have hTq := rescaledPoint_mem_rescaledDomain hc hq
    rw [streamOperator_unscaled hc.ne' hq.1.ne' hφ2.contDiffAt, hφ.equation _ hTq,
      radius_rescaledPoint hc.ne']
  have hωT : ∀ q ∈ U, |q 0 * ω (T q)| ≤ B := by
    intro q hq
    have hT1 : 0 ≤ T q 1 := (rescaledPoint_mem_rescaledDomain hc hq).2.1.le
    rw [abs_mul, abs_of_pos hq.1]
    calc q 0 * |ω (T q)| ≤ 1 * B :=
          mul_le_mul hq.2.1.le (hB _ hT1) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  -- The stream operator of the barrier `B (1 - r²)/4` is at least `B`.
  have hbar : ∀ q ∈ U, B ≤ streamOperator (fun q ↦ B * wallBarrier q) q := by
    intro q hq
    rw [streamOperator_const_mul]
    have := one_le_streamOperator_wallBarrier hq.1 hq.2.1.le
    nlinarith
  -- The physical stream vanishes on the boundary of the rectangle.
  have hbnd : ∀ q ∈ K, q ∉ U → φt q = 0 := by
    intro q hq hqU
    simp only [φt]
    rw [hφ.eq_zero_on_boundary hc hq hqU, mul_zero]
  have hb0 : ∀ q ∈ K, 0 ≤ B * wallBarrier q := by
    intro q hq
    apply mul_nonneg hB0
    simp only [wallBarrier]
    nlinarith [hq.1, hq.2.1]
  -- Comparison principle: the barrier minus `± φ̃` is nonnegative on the closed rectangle.
  have hcomp (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ q ∈ K, 0 ≤ B * wallBarrier q - s * φt q := by
    have hreg : ∀ ⦃q : ℝ^2⦄, q ∈ U →
        ContDiffAt ℝ 2 (fun q ↦ B * wallBarrier q - s * φt q) q := fun q _ ↦
      (hBb.sub (contDiff_const.mul hφt)).contDiffAt
    intro q hq
    refine nonneg_of_streamOperator_nonneg_of_isCompact (isOpen_meridianRectangle (-1) 1)
      (isCompact_closedMeridianRectangle (-1) 1) (meridianRectangle_subset (-1) 1)
      (fun _ hq ↦ hq.1) (hBb.sub (contDiff_const.mul hφt)).continuous.continuousOn hreg
      (fun q hq ↦ ?_) (fun q hq hqU ↦ ?_) hq
    · rw [streamOperator_sub hBb.contDiffAt (contDiff_const.mul hφt).contDiffAt,
        streamOperator_const_mul s φt q, hop q hq]
      have h1 := hbar q hq
      have h2 := hωT q hq
      rcases hs with rfl | rfl
      · have := (_root_.abs_le.1 h2).2
        linarith
      · have := (_root_.abs_le.1 h2).1
        linarith
    · rw [hbnd q hq hqU, mul_zero, sub_zero]
      exact hb0 q hq
  -- Evaluate at the physical point of `x`, where the barrier is at most `B/4`.
  set P : ℝ^2 := WithLp.toLp 2 ![1 - c * x 1, c * x 0]
  have hTP : T P = x := by
    ext i
    fin_cases i <;> simp [T, P, rescaledPoint] <;> field_simp
  have hP : P ∈ K := by
    have h1 : c * x 1 ≤ 1 := by
      have := hx.2.2
      rwa [le_div_iff₀ hc, mul_comm] at this
    have h3 := _root_.abs_le.1 (show |c * x 0| ≤ 1 by
      rw [abs_mul, abs_of_pos hc]
      have := hx.1
      rwa [le_div_iff₀ hc, mul_comm] at this)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P] <;> nlinarith [hx.2.1]
  have h1 := hcomp 1 (Or.inl rfl) P hP
  have h2 := hcomp (-1) (Or.inr rfl) P hP
  have hbP : B * wallBarrier P ≤ B / 4 := by
    simp only [wallBarrier]
    have : 0 ≤ P 0 ^ 2 := sq_nonneg _
    nlinarith
  have habs : c ^ 2 * |φ x| ≤ B / 4 := by
    have hφP : φt P = c ^ 2 * φ x := by simp only [φt, hTP]
    rw [hφP] at h1 h2
    have h3 : |c ^ 2 * φ x| ≤ B / 4 := _root_.abs_le.2 ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < c ^ 2)] at h3
  rw [le_div_iff₀ (by positivity)]
  linarith

end Euler.BoundaryBlowup
