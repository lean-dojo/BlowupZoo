/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramMomentData
public import DeGregorio.Stability.Refined.Canonical.GramSums.Integral
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.GramMomentData
public meta import DeGregorio.Stability.Refined.Canonical.GramSums.Integral
public meta import CAS.Numerics.Json

/-!
# Exact total and compact bounds for the refined Gram entries

`totalEndpoints` proposes all thirty-six signed entries of the regular-cell
total. Adding the proved endpoint error fits inside the compact millionth-grid
ranges; `Bounds` identifies these proposals with the exact sum of all recorded
cells.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.GramSums

open CAS.Continuum RationalInterval

/-- Read a Gram entry in the fixed six-vector order. -/
def entryUnits (entries : Array (Array (ℤ × ℤ))) (i j : Fin 3 × Bool) : ℤ × ℤ :=
  let index (k : Fin 3 × Bool) := 2 * k.1.val + if k.2 then 1 else 0
  (entries[index i]?.getD #[])[index j]?.getD (0, 0)

/-- Proposed signed integer endpoints for the complete regular-cell integral. -/
def totalEndpoints : Array (Array (ℤ × ℤ)) :=
  json_data% (include_str "candidates.json") "totalEndpoints"

/-- The recorded integer total has ordered endpoints. -/
theorem totalEndpoints_ordered (i j : Fin 3 × Bool) :
    (entryUnits totalEndpoints i j).1 ≤ (entryUnits totalEndpoints i j).2 := by
  revert i j
  cega [fast]

/-- The regular integral range expressed by the exact recorded integer total. -/
def totalRange (i j : Fin 3 × Bool) : RationalInterval :=
  unitsRange (entryUnits totalEndpoints i j) (totalEndpoints_ordered i j)
    (1 / (800 * 2 ^ 120)) (by positivity)

/-- The total and analytic endpoint errors fit the compact signed Gram intervals. -/
theorem totalRange_bounds (i j : Fin 3 × Bool) :
    (gramMomentRange i j).lo ≤ (totalRange i j).lo - gramEndpointError i j ∧
      (totalRange i j).hi + gramEndpointError i j ≤ (gramMomentRange i j).hi := by
  revert i j
  cega [fast]

end DeGregorio.Stability.Refined.Canonical.GramSums
