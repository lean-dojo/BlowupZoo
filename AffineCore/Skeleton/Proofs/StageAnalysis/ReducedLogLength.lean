/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis

/-!
# The covector length in the reduced steer

We prove `ReducedLogLengthStatement` from parts (C2), (C4) and (C12): a steer system with small
model error keeps `log χ` in `[-K δ, log(3/2) + K δ]`.
-/

public section

namespace AffineCore.StageAnalysis

open Set

namespace ReducedLogLengthStatement

/-- `log(1 - u) ≥ -2u` for `0 ≤ u ≤ 1/2`. -/
private theorem log_lower {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -(2 * u) ≤ Real.log (1 - u) := by
  have hpos : 0 < 1 - u := by linarith
  have hinv : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  linarith

/-- `log(1 + x) ≤ x` for `x ≥ 0`. -/
private theorem log_upper {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

end ReducedLogLengthStatement

open StageAnalysis.ReducedLogLengthStatement in
/-- The band of `log χ` in the reduced steer. Derived from (C2), (C4) and (C12). -/
theorem ReducedLogLengthStatement.proof (h2 : ReducedRampLengthLowerStatement)
    (h4 : ReducedRampLengthUpperStatement) (hdip : ReducedKickLengthBoundsStatement) :
    ReducedLogLengthStatement := by
  intro pr cLam hpr
  obtain ⟨K2, hK2, δ2, hδ2, H2⟩ := h2 pr cLam hpr
  obtain ⟨K4, hK4, δ4, hδ4, H4⟩ := h4 pr cLam hpr
  obtain ⟨Kd, hKd, δd, hδd, Hd⟩ := hdip pr cLam hpr
  set A : ℝ := K2 + K4 + Kd with hA
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hApos : 0 < A + 1 := by linarith
  refine ⟨2 * (A + 1), by positivity, min (min δ2 (min δ4 δd)) (1 / (2 * (A + 1))),
    lt_min (lt_min hδ2 (lt_min hδ4 hδd)) (by positivity), ?_⟩
  intro δ hδ hδle M hM τ hτ
  have hδ2' : δ ≤ δ2 := le_trans hδle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ4' : δ ≤ δ4 :=
    le_trans hδle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδd' : δ ≤ δd :=
    le_trans hδle (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hAδ : 0 ≤ A * δ := mul_nonneg hA0 hδ.le
  have hu : A * δ + δ ≤ 1 / 2 := by
    have hle : δ ≤ 1 / (2 * (A + 1)) := le_trans hδle (min_le_right _ _)
    have h1 : (A + 1) * δ ≤ (A + 1) * (1 / (2 * (A + 1))) := mul_le_mul_of_nonneg_left hle hApos.le
    have h2 : (A + 1) * (1 / (2 * (A + 1))) = 1 / 2 := by field_simp
    have h3 : (A + 1) * δ = A * δ + δ := by ring
    linarith
  obtain ⟨_, hchi1, _⟩ := hM.2.2.1
  have hχ1lo : 1 - δ ≤ M.chi1 := by linarith [(abs_sub_le_iff.mp hchi1).2]
  have hχ1hi : M.chi1 ≤ 1 + δ := by linarith [(abs_sub_le_iff.mp hchi1).1]
  have hχ1pos : 0 < M.chi1 := by linarith
  have hK2δ : K2 * δ ≤ A * δ := mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hδ.le
  have hK4δ : K4 * δ ≤ A * δ := mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hδ.le
  have hKdδ : Kd * δ ≤ A * δ := mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hδ.le
  have hratio : 1 - A * δ ≤ M.chi τ / M.chi1 ∧ M.chi τ / M.chi1 ≤ 3 / 2 + A * δ := by
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · have hl := H2 δ hδ hδ2' M hM τ hτ hτ1
      have hr := (H4 δ hδ hδ4' M hM τ hτ hτ1).2
      constructor
      · linarith
      · linarith
    · have h := Hd δ hδ hδd' M hM τ ⟨hτ1.le, hτ.2⟩
      constructor
      · linarith [h.1]
      · linarith [h.2]
  obtain ⟨hrlo, hrhi⟩ := hratio
  have hχlo : (1 - A * δ) * M.chi1 ≤ M.chi τ := (le_div_iff₀ hχ1pos).mp hrlo
  have hχhi : M.chi τ ≤ (3 / 2 + A * δ) * M.chi1 := (div_le_iff₀ hχ1pos).mp hrhi
  have hcoef : 0 ≤ 1 - A * δ := by linarith
  have hcoef' : 0 ≤ 3 / 2 + A * δ := by linarith
  have hl1 : (1 - A * δ) * (1 - δ) ≤ (1 - A * δ) * M.chi1 := mul_le_mul_of_nonneg_left hχ1lo hcoef
  have hl3 : 0 ≤ A * δ * δ := mul_nonneg hAδ hδ.le
  have hχlo' : 1 - (A * δ + δ) ≤ M.chi τ := by linarith
  have hχpos : 0 < M.chi τ := by linarith
  have hu1 : (3 / 2 + A * δ) * M.chi1 ≤ (3 / 2 + A * δ) * (1 + δ) :=
    mul_le_mul_of_nonneg_left hχ1hi hcoef'
  have hup : M.chi τ ≤ 3 / 2 * ((1 + A * δ) * (1 + δ)) := by linarith
  constructor
  · have h1 : Real.log (1 - (A * δ + δ)) ≤ Real.log (M.chi τ) :=
      Real.log_le_log (by linarith) hχlo'
    have h2 := log_lower (by linarith : 0 ≤ A * δ + δ) hu
    linarith
  · have hp1 : 0 < 1 + A * δ := by linarith
    have hp2 : 0 < 1 + δ := by linarith
    have hp32 : (0 : ℝ) < 3 / 2 := by norm_num
    have h1 : Real.log (M.chi τ) ≤ Real.log (3 / 2 * ((1 + A * δ) * (1 + δ))) :=
      Real.log_le_log hχpos hup
    have h2 : Real.log (3 / 2 * ((1 + A * δ) * (1 + δ)))
        = Real.log (3 / 2) + (Real.log (1 + A * δ) + Real.log (1 + δ)) := by
      rw [Real.log_mul hp32.ne' (mul_pos hp1 hp2).ne', Real.log_mul hp1.ne' hp2.ne']
    have h3 := log_upper hAδ
    have h4 := log_upper hδ.le
    linarith

end AffineCore.StageAnalysis
