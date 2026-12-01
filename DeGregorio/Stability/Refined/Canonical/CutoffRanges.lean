/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CutoffTable

/-!
# Reusing the cutoff table on the paper mesh

Each transition table interval contains eighty spline panels. Before `4` and
after `6` the cutoff is exactly constant. This lookup therefore encloses the
cutoff on every closed mesh panel with only twenty-one exponential
checks shared by the whole replay.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set CAS.Continuum RationalInterval

/-- The shared cutoff enclosure for a paper mesh panel. -/
def cutoffPanelRange (i : ℕ) : RationalInterval :=
  if i < 3200 then const 1
  else if h : i < 4800 then
    let j : Fin 20 := ⟨(i - 3200) / 80, by omega⟩
    (cutoffNodeBox j.succ).hull (cutoffNodeBox j.castSucc)
  else const 0

/-- The table lookup encloses the cutoff on the entire closed panel. -/
theorem cutoffPanelRange_mem {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / 800) (((i : ℝ) + 1) / 800)) :
    (cutoffPanelRange i).MemReal (originCutoff x) := by
  by_cases hl : i < 3200
  · have hi : (i : ℝ) + 1 ≤ 3200 := by exact_mod_cast (show i + 1 ≤ 3200 by omega)
    rw [cutoffPanelRange, ite_eq_left hl, originCutoff_eq_one (by linarith [hx.2])]
    simpa only [Rat.cast_one] using memReal_const 1
  by_cases hr : i < 4800
  · let j : Fin 20 := ⟨(i - 3200) / 80, by omega⟩
    have hlo : 80 * j.val + 3200 ≤ i := by dsimp [j]; omega
    have hhi : i + 1 ≤ 80 * (j.val + 1) + 3200 := by dsimp [j]; omega
    have hlo' : 80 * (j.val : ℝ) + 3200 ≤ i := by exact_mod_cast hlo
    have hhi' : (i : ℝ) + 1 ≤ 80 * ((j.val : ℝ) + 1) + 3200 := by
      exact_mod_cast hhi
    have hnode : x ∈ Icc (cutoffNode j.castSucc : ℝ) (cutoffNode j.succ : ℝ) := by
      simp only [cutoffNode, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat,
        Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hx.1, hx.2]
    have h := cutoff_mem_between_nodes j hnode
    rw [cutoffPanelRange, ite_eq_right hl, dite_eq_left hr]
    change ((cutoffNodeBox j.succ).hull (cutoffNodeBox j.castSucc)).MemReal _
    simp only [MemReal, hull_lo, hull_hi, Rat.cast_min, Rat.cast_max]
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  · have hi : (4800 : ℝ) ≤ i := by exact_mod_cast (show 4800 ≤ i by omega)
    rw [cutoffPanelRange, ite_eq_right hl, dite_eq_right hr,
      originCutoff_eq_zero (by linarith [hx.1])]
    simpa only [Rat.cast_zero] using memReal_const 0

end DeGregorio.Stability.Refined.Canonical
