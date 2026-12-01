/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Controls
public import CAS.Numerics.SlotBlocks

/-!
# Candidate bounds for the normalized profile and its adaptive boxes

The JSON stores exact integers. A profile row encloses one Hermite panel;
an adaptive box encloses a consecutive set of these rows. The finite checks
verify every panel bound, its box address, and the coefficient bound throughout
the box before any enclosure is used in the real analysis.

Each integer field is embedded from `candidates.json` as its own table, in blocks of 128
natural slots of 32 bits, so a kernel lookup reads one short literal. The importer checks the
lengths and slot ranges; the certificates check the values.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open CAS.Numerics

/-- Proposed upper bounds for the normalized profile, by panel. -/
def profileUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "profileRows" "profileUpper"
    8000

/-- Proposed lower bounds for the normalized denominator, by panel. -/
def denominatorLowerBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "profileRows"
    "denominatorLower" 8000

/-- Proposed upper bounds for the normalized denominator, by panel. -/
def denominatorUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "profileRows"
    "denominatorUpper" 8000

/-- Candidate bounds for panel `i`; lookup outside the proposal table returns zero.
The soundness theorems use only the checked panel domain. -/
def row (i : ℕ) : Row :=
  if i < 8000 then
    ⟨blockSlot 32 128 profileUpperBlocks i, blockSlot 32 128 denominatorLowerBlocks i,
      blockSlot 32 128 denominatorUpperBlocks i⟩
  else ⟨0, 0, 0⟩

/-- A group of consecutive paper panels with one common normalized profile box. -/
structure CoefficientBox where
  /-- Index of the first knot. -/
  first : ℕ
  /-- Index of the last knot. -/
  last : ℕ
  /-- Proposed enclosure for all normalized rows in the group. -/
  bounds : Row

/-- First knots of the proposed adaptive boxes. -/
def boxFirstBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "coefficientBoxes" "first" 261

/-- Last knots of the proposed adaptive boxes. -/
def boxLastBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "coefficientBoxes" "last" 261

/-- Profile upper bounds of the proposed adaptive boxes. -/
def boxProfileUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "coefficientBoxes"
    "bounds.profileUpper" 261

/-- Denominator lower bounds of the proposed adaptive boxes. -/
def boxDenominatorLowerBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "coefficientBoxes"
    "bounds.denominatorLower" 261

/-- Denominator upper bounds of the proposed adaptive boxes. -/
def boxDenominatorUpperBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "coefficientBoxes"
    "bounds.denominatorUpper" 261

/-- Proposed box at an address; a missing entry returns the zero box. -/
def coefficientBox (j : ℕ) : CoefficientBox :=
  if j < 261 then
    ⟨blockSlot 32 128 boxFirstBlocks j, blockSlot 32 128 boxLastBlocks j,
      ⟨blockSlot 32 128 boxProfileUpperBlocks j, blockSlot 32 128 boxDenominatorLowerBlocks j,
        blockSlot 32 128 boxDenominatorUpperBlocks j⟩⟩
  else ⟨0, 0, ⟨0, 0, 0⟩⟩

/-- Proposed adaptive boxes, refined near the coefficient maximum. -/
def coefficientBoxes : Array CoefficientBox := Array.ofFn (n := 261) fun j ↦ coefficientBox j

/-- `coefficientBoxes` has `261` boxes. -/
theorem coefficientBoxes_size : coefficientBoxes.size = 261 := Array.size_ofFn

/-- Proposed box addresses in the original panel order. -/
def boxAddressBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "../candidates.json") "boxAddresses" 8000

/-- Proposed adaptive box for panel `i`; the finite address check proves coverage. -/
def boxAddress (i : ℕ) : ℕ := if i < 8000 then blockSlot 32 128 boxAddressBlocks i else 0

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
