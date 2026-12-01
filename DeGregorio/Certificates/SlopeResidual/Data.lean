/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public meta import CAS.Numerics.Json

public import PDE.Analysis.Approximation.Splines.HermiteResidual
public import DeGregorio.Profiles.Data.Replay
public import CAS.Numerics.SlotBlocks

/-!
# Explicit candidates for exact-mesh slope certification


The final value numerators propose the endpoint-normalized thirty-sweep source
computation. The slope numerators and binary64 words propose an independent
solution on the exact mesh `i/800`, with natural left boundary and exact final
backward difference. Every proposed decoding, smoothing value, and residual
budget is checked in the companion certificates. This data alone proves none
of those claims and does not encode the missing MATLAB slope vector.

The three exact columns are embedded from `candidates.json` as blocks of 128
packed slots, so a kernel lookup reads one short literal. Their lengths and slot
ranges are checked during elaboration; the mathematical checks remain in the
companion certificate. Lake tracks the JSON as an input dependency.

The `parameters` object of `candidates.json` also holds the denominator and the integer
residual budget of the slope certificate. Their quotient is the real error radius
`slopeError = 5/2⁵⁵`, and the profile interpolation, weight controls, velocity errors and
quadrature errors all use that one radius, so a new budget changes those expressions without
new proofs. The row checks must still establish it.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

namespace DeGregorio.Profiles.GlobalReplay

/-- Numerator of the exact uniform panel width in the certificate data. -/
def meshStepNumerator : ℕ :=
  json_data% (include_str "candidates.json") "parameters.meshStepNumerator"

/-- Denominator of the exact uniform panel width in the certificate data. -/
def meshStepDenominator : ℕ :=
  json_data% (include_str "candidates.json") "parameters.meshStepDenominator"

/-- Instantiate the shared Hermite checker on the canonical mesh. -/
abbrev integerResidual : (ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ :=
  CAS.Splines.HermiteSlopeSystem.uniformIntegerResidual 7998
    meshStepNumerator meshStepDenominator

/-- The row margins use the same exact normalization as the shared checker. -/
abbrev integerMargin : ℕ → ℤ :=
  CAS.Splines.HermiteSlopeSystem.uniformIntegerMargin meshStepNumerator

open FloatLib.Floats.Formats.BinaryInterchange

/-- Shared denominator for the proposed value and slope numerators. -/
def denominator : ℕ :=
  json_data% (include_str "candidates.json") "parameters.denominator"

/-- Proposed integer residual budget after division by each normalized row margin. -/
def residualBudget : ℕ :=
  json_data% (include_str "candidates.json") "parameters.residualBudget"

/-- Diagonal dominance converts the normalized integer row budget to this real error. -/
noncomputable abbrev slopeError : ℝ := (residualBudget : ℝ) / denominator

/-- Proposed final value numerators, in blocks of 128 biased slots of 72 bits. -/
def valueBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 72 128 (include_str "candidates.json") "values" 8001

/-- Proposed exact-mesh slope numerators, in blocks of 128 biased slots of 72 bits. -/
def slopeBlocks : ℕ → ℕ :=
  json_slot_blocks% biased 72 128 (include_str "candidates.json") "slopes" 8001

/-- Proposed binary64 slope words, in blocks of 128 slots of 64 bits. -/
def wordBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 64 128 (include_str "candidates.json") "words" 8001

/-- Integer numerator proposed for each final smoothed value. -/
def valueInteger (i : ℕ) : ℤ :=
  if i < 8001 then blockSignedSlot 72 128 valueBlocks i else 0

/-- Integer numerator proposed for the independent exact-mesh slope candidate. -/
def slopeInteger (i : ℕ) : ℤ :=
  if i < 8001 then blockSignedSlot 72 128 slopeBlocks i else 0

/-- Binary64 word of the independent slope candidate. -/
def candidateFloat (i : ℕ) : Model FloatFormat.binary64 :=
  Model.ofNatBits (if i < 8001 then blockSlot 64 128 wordBlocks i else 0)

/-- Real nodal values proposed by the checked integer numerators. -/
noncomputable def certifiedValues : Fin 8001 → ℝ := realVector denominator valueInteger

/-- Explicit real slope vector proposed by the checked integer numerators. -/
noncomputable def candidateSlopes : Fin 8001 → ℝ := realVector denominator slopeInteger

end DeGregorio.Profiles.GlobalReplay
