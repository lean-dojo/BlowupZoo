/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Tails
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Endpoint quotients from certified derivative tails

The mean value theorem bounds the two quotients by `x - 10` using the full
derivative tail to the right of the current cell. This keeps the exact
endpoint cancellations without dividing by an interval containing zero.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- Every derivative on the remaining tail belongs to its checked range. -/
private theorem tail_derivatives_mem (j : Fin 64) {x : ℝ}
    (hx : x ∈ Ico (((7936 + j.val : ℕ) : ℝ) / 800) 10) :
    (profileTail j.val).MemReal (deriv f₀ x) ∧
      (velocityTail j.val).MemReal (deriv u₀ x) := by
  have hcount : 0 < 64 - j.val := by omega
  have hend : 7936 + j.val + (64 - j.val) = 8000 := by omega
  have hblock : x ∈ Icc (((7936 + j.val : ℕ) : ℝ) / 800)
      (((7936 + j.val + (64 - j.val) : ℕ) : ℝ) / 800) := by
    rw [hend]
    norm_num
    exact ⟨by simpa using hx.1, hx.2.le⟩
  obtain ⟨i, hi, hi', hcell⟩ := exists_cell_mem_block hcount (by omega) hblock
  let k : Fin 64 := ⟨i.val - 7936, by omega⟩
  have hik : cellIndex k = i := by apply Fin.ext; dsimp [cellIndex, k]; omega
  have hcheck := tails_checked j k (by dsimp [k]; omega)
  rw [hik] at hcheck
  have hpos : 0 < x := by
    have : (0 : ℝ) < ((7936 + j.val : ℕ) : ℝ) / 800 := by positivity
    exact this.trans_le hx.1
  exact ⟨memReal_of_bounds hcheck.1 hcheck.2.1
    (inputs_jets_sound i ⟨hpos, hx.2⟩ hcell).2.1,
    memReal_of_bounds hcheck.2.2.1 hcheck.2.2.2
      (Convolution.closedFirstCell_sound i hcell)⟩

/-- The profile quotient is bounded by the derivative tail, including the final cell. -/
theorem profile_div_mem (j : Fin 64) {x : ℝ}
    (hx : x ∈ Ico (((7936 + j.val : ℕ) : ℝ) / 800) 10) :
    (profileTail j.val).MemReal (f₀ x / (x - 10)) := by
  have hs : Ioo x 10 ⊆ Ioo (-10 : ℝ) 10 := by
    intro y hy
    have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤
      ((7936 + j.val : ℕ) : ℝ) / 800).trans hx.1
    exact ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f₀ hx.2
    (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.continuousOn
    ((contDiffOn_two_interpolatedProfile_exactSlopes.differentiableOn
      (by norm_num)).mono hs)
  have h := (tail_derivatives_mem j ⟨hx.1.trans hy.1.le, hy.2⟩).1
  rw [he, interpolatedProfile_eq_zero exactSlopes (by norm_num), zero_sub] at h
  convert h using 1
  rw [← neg_sub 10 x, div_neg, neg_div]

/-- The normalized velocity difference is bounded by the same derivative-tail argument. -/
theorem velocity_div_mem (j : Fin 64) {x : ℝ}
    (hx : x ∈ Ico (((7936 + j.val : ℕ) : ℝ) / 800) 10) :
    (velocityTail j.val).MemReal ((u₀ x - u₀ 10) / (x - 10)) := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope u₀ hx.2
    (contDiff_one_interpolatedVelocity exactSlopes).continuous.continuousOn
    (fun z _ ↦
      (hasDerivAt_interpolatedVelocity exactSlopes z).differentiableAt.differentiableWithinAt)
  have h := (tail_derivatives_mem j ⟨hx.1.trans hy.1.le, hy.2⟩).2
  rw [he] at h
  convert h using 1
  rw [← neg_sub 10 x, ← neg_sub (u₀ 10) (u₀ x), neg_div_neg_eq]

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right
