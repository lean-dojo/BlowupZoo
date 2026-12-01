/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Definitions
public import CAS.Continuum.Interval.Elementary.Exp
public import CAS.CEGA
public meta import DeGregorio.Profiles.EnergyWeights.Definitions
public meta import CAS.Continuum.Interval.Elementary.Exp
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# A shared finite table for the canonical smooth cutoff

Twenty transition intervals suffice to retain the cutoff in the refined Gram
quadrature. Each node value is enclosed to width `1/10000` using the checked
exponential Taylor remainder. Monotonicity extends these node enclosures to
every point of a transition interval.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set CAS.Continuum RationalInterval

/-- The twenty equal transition intervals have these twenty-one endpoints. -/
def cutoffNode (i : Fin 21) : ℚ := 4 + i.val / 10

/-- Integer lower endpoints for the shared cutoff table. -/
def cutoffLowerInteger (i : Fin 21) : ℕ :=
  (#[10000, 9999, 9883, 9396, 8670, 7913, 7215, 6591, 6026, 5503, 5000,
    4496, 3973, 3408, 2784, 2086, 1329, 603, 116, 0, 0] : Array ℕ)[i.val]!

/-- Each stored cutoff enclosure has width one ten-thousandth. -/
def cutoffNodeBox (i : Fin 21) : RationalInterval where
  lo := cutoffLowerInteger i / 10000
  hi := cutoffLowerInteger i / 10000 + 1 / 10000
  hle := by linarith

private def cutoffExponent (i : Fin 21) : ℚ :=
  1 / (cutoffNode i - 4) + 1 / (cutoffNode i - 6)

private def cutoffExpBox (i : Fin 21) : RationalInterval :=
  expRangeWith (const (cutoffExponent i)) 16

private def CutoffNodeCheck (i : Fin 21) : Prop :=
  0 ≤ (cutoffExpBox i).lo ∧
    (cutoffNodeBox i).lo * (1 + (cutoffExpBox i).lo) ≤ (cutoffExpBox i).lo ∧
    (cutoffExpBox i).hi ≤ (cutoffNodeBox i).hi * (1 + (cutoffExpBox i).hi)

private instance (i : Fin 21) : Decidable (CutoffNodeCheck i) := by
  unfold CutoffNodeCheck
  infer_instance

private theorem cutoff_node_checks (i : Fin 19) :
    CutoffNodeCheck ⟨i.val + 1, by omega⟩ := by
  revert i
  cega [fast]

private theorem cutoff_node_mem_interior (i : Fin 19) :
    (cutoffNodeBox ⟨i.val + 1, by omega⟩).MemReal
      (originCutoff (cutoffNode ⟨i.val + 1, by omega⟩)) := by
  let j : Fin 21 := ⟨i.val + 1, by omega⟩
  have hj0 : 0 < (j.val : ℝ) := by exact_mod_cast (show 0 < j.val by dsimp [j]; omega)
  have hj20 : (j.val : ℝ) < 20 := by
    exact_mod_cast (show j.val < 20 by dsimp [j]; omega)
  have hx : (cutoffNode j : ℝ) ∈ Ioo (4 : ℝ) 6 := by
    simp only [cutoffNode, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat]
    constructor <;> linarith
  have he := expRangeWith_sound (const (cutoffExponent j)) 16
    (memReal_const (cutoffExponent j))
  have hlo : (0 : ℝ) ≤ (cutoffExpBox j).lo := by
    exact_mod_cast (cutoff_node_checks i).1
  have hl : (cutoffNodeBox j).lo * (1 + (cutoffExpBox j).lo) ≤
      ((cutoffExpBox j).lo : ℝ) := by
    exact_mod_cast (cutoff_node_checks i).2.1
  have hu : ((cutoffExpBox j).hi : ℝ) ≤
      (cutoffNodeBox j).hi * (1 + (cutoffExpBox j).hi) := by
    exact_mod_cast (cutoff_node_checks i).2.2
  have he' : (cutoffExpBox j).MemReal (Real.exp (cutoffExponent j)) := he
  have hdlo : (0 : ℝ) < 1 + (cutoffExpBox j).lo := by linarith
  have hdhi : (0 : ℝ) < 1 + (cutoffExpBox j).hi := by linarith [he'.1, he'.2]
  have hde : 0 < 1 + Real.exp (cutoffExponent j) := by positivity
  have hlow : (cutoffNodeBox j).lo ≤
      Real.exp (cutoffExponent j) / (1 + Real.exp (cutoffExponent j)) := by
    apply ((le_div_iff₀ hdlo).mpr hl).trans
    apply (div_le_div_iff₀ hdlo hde).mpr
    nlinarith [he'.1]
  have hupp : Real.exp (cutoffExponent j) / (1 + Real.exp (cutoffExponent j)) ≤
      (cutoffNodeBox j).hi := by
    apply le_trans _ ((div_le_iff₀ hdhi).mpr hu)
    apply (div_le_div_iff₀ hde hdhi).mpr
    nlinarith [he'.2]
  change (cutoffNodeBox j).MemReal (originCutoff (cutoffNode j))
  rw [originCutoff_eq_logistic hx]
  simpa only [MemReal, cutoffExponent, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat] using And.intro hlow hupp

/-- Every entry encloses the cutoff at its rational node. -/
private theorem cutoffNodeBox_mem (i : Fin 21) :
    (cutoffNodeBox i).MemReal (originCutoff (cutoffNode i)) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    rw [originCutoff_eq_one (by norm_num [cutoffNode])]
    norm_num [MemReal, cutoffNodeBox, cutoffLowerInteger]
  by_cases h20 : i.val = 20
  · have hi : i = 20 := Fin.ext h20
    subst i
    rw [originCutoff_eq_zero (by norm_num [cutoffNode])]
    norm_num [MemReal, cutoffNodeBox, cutoffLowerInteger]
  let j : Fin 19 := ⟨i.val - 1, by omega⟩
  have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
  rw [hi]
  exact cutoff_node_mem_interior j

/-- Monotonicity turns the shared node table into a continuum cutoff enclosure. -/
theorem cutoff_mem_between_nodes (i : Fin 20) {x : ℝ}
    (hx : x ∈ Icc (cutoffNode i.castSucc : ℝ) (cutoffNode i.succ : ℝ)) :
    (cutoffNodeBox i.succ).lo ≤ originCutoff x ∧
      originCutoff x ≤ (cutoffNodeBox i.castSucc).hi :=
  ⟨(cutoffNodeBox_mem i.succ).1.trans (antitone_originCutoff hx.2),
    (antitone_originCutoff hx.1).trans (cutoffNodeBox_mem i.castSucc).2⟩

end DeGregorio.Stability.Refined.Canonical
