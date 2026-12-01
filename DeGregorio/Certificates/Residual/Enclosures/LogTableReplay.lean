/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.AnchorLog
public import DeGregorio.Certificates.Residual.Enclosures.MidpointTable
public import CAS.Numerics.Polynomial

/-!
# Balanced replay of the shared midpoint logarithms

A table stores natural lower endpoints on the `2⁻⁹⁶` grid after adding eight.
Every interval has width `8 / 2^96`. Its arithmetic checker compares both
endpoints with the certified anchor evaluator. The balanced checker validates
all entries in a block without expanding a family of target-panel theorems.

The same tree stores exact convolution coefficients, so its lookup and
checking infrastructure is shared with the packed arithmetic replay.
-/

@[expose] public section

open CAS.Numerics

open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual

/-- Decode a stored lower endpoint into a narrow logarithm interval. -/
def storedLogInterval (value : ℕ) : RationalInterval where
  lo := (value : ℚ) / 2 ^ 96 - 8
  hi := ((value : ℚ) + 8) / 2 ^ 96 - 8
  hle := by
    apply sub_le_sub_right
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Check both bounds of one logarithm entry; padding beyond the mesh is ignored. -/
def midpointLogCheck (anchors : Fin 33 → RationalInterval) (i value : ℕ) : Bool :=
  if hi : i < 16000 then
    let q := midpointLogArgument ⟨i, hi⟩
    let I := anchoredLogInterval anchors q (by unfold q midpointLogArgument; positivity)
    decide ((storedLogInterval value).lo ≤ I.lo ∧ I.hi ≤ (storedLogInterval value).hi)
  else true

/-- Each successful check encloses the logarithm, including all rounding error. -/
private theorem midpointLogCheck_sound (anchors : Fin 33 → RationalInterval)
    (ha : ∀ i, (anchors i).MemReal (Real.log (logAnchorArgument i)))
    (i : Fin 16000) (value : ℕ) (h : midpointLogCheck anchors i.val value = true) :
    (storedLogInterval value).MemReal (Real.log (midpointLogArgument i)) := by
  have hs := anchoredLogInterval_sound anchors ha (midpointLogArgument i)
    (by unfold midpointLogArgument; positivity)
  simp only [midpointLogCheck, i.isLt, ↓reduceDIte, decide_eq_true_eq] at h
  exact ⟨(Rat.cast_le.mpr h.1).trans hs.1, hs.2.trans (Rat.cast_le.mpr h.2)⟩

/-- A checked block gives logarithm bounds at each of its mesh addresses. -/
private theorem midpointLogBlock_sound (anchors : Fin 33 → RationalInterval)
    (ha : ∀ i, (anchors i).MemReal (Real.log (logAnchorArgument i)))
    {depth : ℕ} (data : CoefficientTree depth) (offset : ℕ)
    (h : data.check (midpointLogCheck anchors) offset = true)
    (i : Fin (2 ^ depth)) (hi : offset + i.val < 16000) :
    (storedLogInterval (data.lookup i.val)).MemReal
      (Real.log (midpointLogArgument ⟨offset + i.val, hi⟩)) :=
  midpointLogCheck_sound anchors ha _ _
    (data.check_sound (midpointLogCheck anchors) offset h i.isLt)

/-- Read the complete mesh table from a tree padded to 16384 entries. -/
def storedMidpointLogTable (data : CoefficientTree 14) (i : Fin 16000) : RationalInterval :=
  storedLogInterval (data.lookup i.val)

/-- One balanced replay discharges the logarithm-table hypothesis for every midpoint. -/
theorem storedMidpointLogTable_sound (anchors : Fin 33 → RationalInterval)
    (ha : ∀ i, (anchors i).MemReal (Real.log (logAnchorArgument i)))
    (data : CoefficientTree 14) (h : data.check (midpointLogCheck anchors) 0 = true)
    (i : Fin 16000) :
    (storedMidpointLogTable data i).MemReal (Real.log (midpointLogArgument i)) := by
  simpa only [storedMidpointLogTable, Nat.zero_add] using
    midpointLogBlock_sound anchors ha data 0 h ⟨i.val, by omega⟩ (by simp)

end DeGregorio.Certificates.Residual
