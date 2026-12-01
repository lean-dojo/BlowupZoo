/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import AffineCore.Skeleton.Proofs.TwoScale.NestingTubeBall
import AffineCore.Skeleton.Proofs.TwoScale.NestingRadius

/-!
# Lemma 2.5 (d): every tube lies in the ball of radius one quarter

A consequence of parts (a) and (b) of the nesting lemma. Every tube of a layer lies in the closed
ball of radius `1/4`, that ball lies in the ball of radius `2` and in the ball of radius `R₀ + 1`
where the cutoff and the rigid rotation are exact, and every tube lies in the base strip
`|N_0 ⟪e₀, x⟫| < s₀` for every unit vector `e₀` (`NestingBaseCellStatement.proof`).
-/

public section

namespace AffineCore.TwoScale

open BoussinesqBlowup in
/-- Lemma 2.5 (d): under `NestingData`, each tube is in the closed ball of radius `1/4`, that ball
is in `B(0, 2) ∩ B(0, R₀ + 1)`, and each tube is in the cell `cell N_0 e₀ s₀` of every unit vector
`e₀`. -/
theorem NestingBaseCellStatement.proof : NestingBaseCellStatement := by
  intro W hW P hP N1 I M Minv ζ K σ hD
  obtain ⟨ha, -⟩ := NestingTubeBallStatement.proof W hW P hP N1 I M Minv ζ K σ hD
  obtain ⟨-, hb⟩ := NestingRadiusStatement.proof W hW P hP N1 I M Minv ζ K σ hD
  refine ⟨?_, ?_, ?_⟩
  · intro m hm t ht
    exact (ha m hm t ht).trans (Metric.closedBall_subset_closedBall (hb m hm).1)
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hR := hP.two_lt_R0
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      linarith
    · rw [mem_ball_zero_iff]
      linarith
  · intro m hm t ht e₀ he₀ x hx
    have hxK : ‖x‖ ≤ K m * ell P N1 m := mem_closedBall_zero_iff.1 (ha m hm t ht hx)
    have hN0 : 0 ≤ P.N0 := Nat.cast_nonneg _
    have hcs : |inner ℝ e₀ x| ≤ ‖x‖ := by
      simpa [he₀] using abs_real_inner_le_norm e₀ x
    change |P.N0 * inner ℝ e₀ x| < P.s0
    calc |P.N0 * inner ℝ e₀ x| = P.N0 * |inner ℝ e₀ x| := by rw [abs_mul, abs_of_nonneg hN0]
      _ ≤ P.N0 * ‖x‖ := mul_le_mul_of_nonneg_left hcs hN0
      _ ≤ P.N0 * (K m * ell P N1 m) := mul_le_mul_of_nonneg_left hxK hN0
      _ < P.s0 := (hb m hm).2

end AffineCore.TwoScale
