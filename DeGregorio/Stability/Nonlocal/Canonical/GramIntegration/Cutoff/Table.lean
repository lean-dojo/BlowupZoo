/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module


public import CAS.Numerics.Tactic
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.DataBalls
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.DataBalls
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Checked cutoff enclosures at every transition mesh node

All node bounds are exactly checked; CEGA checks their ball form `nodeBallCheck` in four
ranges of nodes (`nodeCheck_of_ball`). Monotonicity then supplies the two short
collars adjoining the constant regions, without evaluating exponentials with
arbitrarily large arguments near four and six.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff

open Profiles Set CAS.Continuum RationalInterval CAS.Numerics

private theorem nodes_checked_0 : natAll 380 (fun k ↦ nodeBallCheck (0 + k)) = true := by
  cega [fast]

private theorem nodes_checked_380 : natAll 380 (fun k ↦ nodeBallCheck (380 + k)) = true := by
  cega [fast]

private theorem nodes_checked_760 : natAll 380 (fun k ↦ nodeBallCheck (760 + k)) = true := by
  cega [fast]

private theorem nodes_checked_1140 : natAll 381 (fun k ↦ nodeBallCheck (1140 + k)) = true := by
  cega [fast]

/-- Every proposed exponential-to-cutoff comparison is checked at its mesh node. -/
private theorem node_check : ∀ i : Fin 1521, NodeCheck i := by
  intro i
  apply nodeCheck_of_ball i
  rcases (by omega : i.val < 380 ∨ (380 ≤ i.val ∧ i.val < 760) ∨ (760 ≤ i.val ∧ i.val < 1140) ∨
      1140 ≤ i.val) with h | h | h | h
  · exact natAll_range_spec nodes_checked_0 (by omega) (by omega)
  · exact natAll_range_spec nodes_checked_380 h.1 (by omega)
  · exact natAll_range_spec nodes_checked_760 h.1 (by omega)
  · exact natAll_range_spec nodes_checked_1140 h (by omega)

/-- The finite node check bounds the canonical cutoff. -/
private theorem nodeRange_sound (i : Fin 1521) :
    (nodeRange i).MemReal (originCutoff (node i)) := by
  apply originCutoff_mem_of_exp_enclosure
  · have hi : (i.val : ℝ) < 1521 := by exact_mod_cast i.isLt
    have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    norm_num only [node, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    constructor <;> linarith
  · exact expRangeWith_sound _ 16 (memReal_const _)
  · exact node_check i

/-- Extend the checked nodes to the two flat tails by monotonicity. -/
def extendedNodeRange (j : ℕ) : RationalInterval :=
  if j < 40 then (nodeRange 0).hull (const 1)
  else if h : j ≤ 1560 then nodeRange ⟨j - 40, by omega⟩
  else (const 0).hull (nodeRange (Fin.last 1520))

/-- Every extended interval contains the cutoff at its physical mesh node. -/
private theorem extendedNodeRange_sound (j : ℕ) :
    (extendedNodeRange j).MemReal (originCutoff ((3200 + (j : ℝ)) / 800)) := by
  by_cases hl : j < 40
  · have hj : (j : ℝ) < 40 := by exact_mod_cast hl
    have hm := antitone_originCutoff
      (show (3200 + (j : ℝ)) / 800 ≤ (node 0 : ℝ) by norm_num [node]; linarith)
    have hn := nodeRange_sound 0
    rw [extendedNodeRange, ite_eq_left hl]
    simp only [MemReal, hull_lo, hull_hi, const_lo, const_hi, Rat.cast_min, Rat.cast_max,
      Rat.cast_one]
    exact ⟨(min_le_left _ _).trans (hn.1.trans hm),
      (originCutoff_le_one _).trans (le_max_right _ _)⟩
  by_cases hr : j ≤ 1560
  · have he : (node ⟨j - 40, by omega⟩ : ℝ) = (3200 + (j : ℝ)) / 800 := by
      simp only [node, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat,
        Nat.cast_sub (show 40 ≤ j by omega)]
      push_cast
      ring
    rw [extendedNodeRange, ite_eq_right hl, dite_eq_left hr, ← he]
    exact nodeRange_sound _
  · have hj : (1560 : ℝ) < j := by exact_mod_cast (show 1560 < j by omega)
    have hm := antitone_originCutoff
      (show (node (Fin.last 1520) : ℝ) ≤ (3200 + (j : ℝ)) / 800 by
        norm_num [node]; linarith)
    have hn := nodeRange_sound (Fin.last 1520)
    rw [extendedNodeRange, ite_eq_right hl, dite_eq_right hr]
    simp only [MemReal, hull_lo, hull_hi, const_lo, const_hi, Rat.cast_min, Rat.cast_max,
      Rat.cast_zero]
    exact ⟨(min_le_left _ _).trans (originCutoff_nonneg _),
      (hm.trans hn.2).trans (le_max_right _ _)⟩

/-- The fine cutoff enclosure shared by all calculations on one paper panel. -/
def panelRange (i : ℕ) : RationalInterval :=
  if i < 3200 then const 1
  else if i < 4800 then
    (extendedNodeRange (i + 1 - 3200)).hull (extendedNodeRange (i - 3200))
  else const 0

/-- Monotonicity fills each whole closed panel, including both cutoff joins. -/
theorem panelRange_sound {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / 800) (((i : ℝ) + 1) / 800)) :
    (panelRange i).MemReal (originCutoff x) := by
  by_cases hl : i < 3200
  · have hi : (i : ℝ) + 1 ≤ 3200 := by exact_mod_cast (show i + 1 ≤ 3200 by omega)
    rw [panelRange, ite_eq_left hl, originCutoff_eq_one (by linarith [hx.2])]
    simpa only [Rat.cast_one] using memReal_const 1
  by_cases hr : i < 4800
  · have hi : 3200 ≤ i := by omega
    have he0 : (3200 + ((i - 3200 : ℕ) : ℝ)) / 800 = (i : ℝ) / 800 := by
      rw [Nat.cast_sub hi]
      push_cast
      ring
    have he1 : (3200 + ((i + 1 - 3200 : ℕ) : ℝ)) / 800 = ((i : ℝ) + 1) / 800 := by
      rw [Nat.cast_sub (by omega : 3200 ≤ i + 1)]
      push_cast
      ring
    have h0 := extendedNodeRange_sound (i - 3200)
    have h1 := extendedNodeRange_sound (i + 1 - 3200)
    rw [he0] at h0
    rw [he1] at h1
    rw [panelRange, ite_eq_right hl, ite_eq_left hr]
    simp only [MemReal, hull_lo, hull_hi, Rat.cast_min, Rat.cast_max]
    exact ⟨(min_le_left _ _).trans (h1.1.trans (antitone_originCutoff hx.2)),
      ((antitone_originCutoff hx.1).trans h0.2).trans (le_max_right _ _)⟩
  · have hi : (4800 : ℝ) ≤ i := by exact_mod_cast (show 4800 ≤ i by omega)
    rw [panelRange, ite_eq_right hl, ite_eq_right hr,
      originCutoff_eq_zero (by linarith [hx.1])]
    simpa only [Rat.cast_zero] using memReal_const 0

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff
