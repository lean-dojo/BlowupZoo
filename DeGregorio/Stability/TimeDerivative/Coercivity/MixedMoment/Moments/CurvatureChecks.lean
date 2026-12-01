/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.CurvatureBoxBalls
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.CurvatureBoxBalls

/-!
# Certified curvature bounds below the singular endpoint

The first 99 intervals have length 1/10; the remaining 79 are reference
panels ending at 7999/800. The checks include the logarithmic Taylor
remainder and every denominator sign on each whole interval. CEGA checks their ball form
`curvatureBallCheck` in four ranges of boxes (`curvatureCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open Set CAS.Numerics CAS.Continuum RationalInterval

private theorem curvature_checked_0 : natAll 45 (fun k ↦ curvatureBallCheck (0 + k)) = true := by
  cega [fast]

private theorem curvature_checked_45 :
    natAll 45 (fun k ↦ curvatureBallCheck (45 + k)) = true := by
  cega [fast]

private theorem curvature_checked_90 :
    natAll 45 (fun k ↦ curvatureBallCheck (90 + k)) = true := by
  cega [fast]

private theorem curvature_checked_135 :
    natAll 43 (fun k ↦ curvatureBallCheck (135 + k)) = true := by
  cega [fast]

/-- Every curvature interval satisfies its finite certificate. -/
private theorem all_curvature_checks (j : Fin 178) : CurvatureCheck j.val := by
  apply curvatureCheck_of_ball j.isLt
  rcases (by omega : j.val < 45 ∨ (45 ≤ j.val ∧ j.val < 90) ∨ (90 ≤ j.val ∧ j.val < 135) ∨
      135 ≤ j.val) with h | h | h | h
  · exact natAll_range_spec curvature_checked_0 (by omega) (by omega)
  · exact natAll_range_spec curvature_checked_45 h.1 (by omega)
  · exact natAll_range_spec curvature_checked_90 h.1 (by omega)
  · exact natAll_range_spec curvature_checked_135 h (by omega)

/-- Both exact second derivatives obey their budgets on a whole curvature interval. -/
private theorem curvature_bounds_on_box (j : Fin 178) {x : ℝ}
    (hx : (curvatureBox j.val).MemReal x) :
    |originKernelSecond x| ≤ 10000 ∧
      |endpointKernelSecond x| ≤ (endpointCurvatureBudget j.val : ℝ) := by
  obtain ⟨hr, hq, hd, h0lo, h0hi, hElo, hEhi⟩ := all_curvature_checks j
  obtain ⟨h0, hE⟩ := curvatureRanges_sound hx (traceLogRange_sound hx hr hq) hd
  have h0lo' : (-10000 : ℝ) ≤
      ((curvatureRanges (curvatureBox j.val) (traceLogRange (curvatureBox j.val))).1.lo : ℝ) := by
    exact_mod_cast h0lo
  have hElo' : -(endpointCurvatureBudget j.val : ℝ) ≤
      ((curvatureRanges (curvatureBox j.val) (traceLogRange (curvatureBox j.val))).2.lo : ℝ) := by
    exact_mod_cast hElo
  constructor
  · exact abs_le.mpr ⟨h0lo'.trans h0.1,
      h0.2.trans (by exact_mod_cast h0hi)⟩
  · exact abs_le.mpr ⟨hElo'.trans hE.1,
      hE.2.trans (by exact_mod_cast hEhi)⟩

/-- The curvature interval containing an ordinary paper panel. -/
def curvatureAddress (i : Fin 7999) : Fin 178 :=
  if h : i.val < 7920 then ⟨i.val / 80, by omega⟩
  else ⟨i.val - 7821, by omega⟩

/-- Every point of each ordinary panel belongs to its checked curvature interval. -/
private theorem reference_panel_mem_curvatureBox (i : Fin 7999) {x : ℝ}
    (hx : x ∈ Icc ((i.val : ℝ) / 800) ((i.val + 1 : ℝ) / 800)) :
    (curvatureBox (curvatureAddress i).val).MemReal x := by
  by_cases hi : i.val < 7920
  · have hj : i.val / 80 < 99 := by omega
    simp only [curvatureAddress, dite_eq_left hi, curvatureBox, ite_eq_left hj]
    simp only [MemReal, hull_lo, hull_hi, const_lo, const_hi]
    push_cast
    have hl : (i.val / 80 : ℕ) * 80 ≤ i.val := by omega
    have hr : i.val + 1 ≤ (i.val / 80 + 1) * 80 := by omega
    have hl' : (i.val / 80 : ℕ) * (80 : ℝ) ≤ i.val := by exact_mod_cast hl
    have hr' : (i.val : ℝ) + 1 ≤ ((i.val / 80 : ℕ) + (1 : ℝ)) * 80 := by
      exact_mod_cast hr
    have hr'' : x ≤ ((i.val / 80 : ℕ) + (1 : ℝ)) / 10 := by
      linarith only [hr', hx.2]
    exact ⟨(min_le_left _ _).trans (by linarith only [hl', hx.1]),
      hr''.trans (le_max_right _ _)⟩
  · have hj : ¬i.val - 7821 < 99 := by omega
    simp only [curvatureAddress, dite_eq_right hi, curvatureBox, ite_eq_right hj]
    simp only [MemReal, hull_lo, hull_hi, const_lo, const_hi]
    push_cast
    have hj' : ((i.val - 7821 : ℕ) : ℝ) + 7821 = i.val := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 7821 ≤ i.val)
    have hr'' : x ≤ ((i.val - 7821 : ℕ) + (7822 : ℝ)) / 800 := by
      linarith only [hj', hx.2]
    exact ⟨(min_le_left _ _).trans (by linarith only [hj', hx.1]),
      hr''.trans (le_max_right _ _)⟩

/-- The assigned interval has the same two-region endpoint budget as its paper panel. -/
private theorem endpointCurvatureBudget_address (i : Fin 7999) :
    (endpointCurvatureBudget (curvatureAddress i).val : ℝ) =
      if i.val < 7920 then 10000 else 500000 := by
  by_cases hi : i.val < 7920
  · have hj : i.val / 80 < 99 := by omega
    simp [curvatureAddress, endpointCurvatureBudget, hi, hj]
  · have hj : ¬i.val - 7821 < 99 := by omega
    simp [curvatureAddress, endpointCurvatureBudget, hi, hj]

/-- The origin curvature is bounded on every nonsingular paper panel. -/
theorem abs_originKernelSecond_le (i : Fin 7999) {x : ℝ}
    (hx : x ∈ Icc ((i.val : ℝ) / 800) ((i.val + 1 : ℝ) / 800)) :
    |originKernelSecond x| ≤ 10000 :=
  (curvature_bounds_on_box (curvatureAddress i) (reference_panel_mem_curvatureBox i hx)).1

/-- The endpoint curvature has a certified two-region bound on all regular panels. -/
theorem abs_endpointKernelSecond_le (i : Fin 7999) {x : ℝ}
    (hx : x ∈ Icc ((i.val : ℝ) / 800) ((i.val + 1 : ℝ) / 800)) :
    |endpointKernelSecond x| ≤ if i.val < 7920 then 10000 else 500000 := by
  have h := (curvature_bounds_on_box (curvatureAddress i)
    (reference_panel_mem_curvatureBox i hx)).2
  simpa only [endpointCurvatureBudget_address] using h

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
