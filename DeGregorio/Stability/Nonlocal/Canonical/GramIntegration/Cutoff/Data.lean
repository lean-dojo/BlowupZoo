/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Definitions
public import CAS.Numerics.SlotBlocks
public meta import CAS.Numerics.Json

/-!
# Fine cutoff nodes for the signed Gram integrals

The transition nodes coincide with the spline mesh between `4.05` and `5.95`.
The stored billionth-grid endpoints are only proposed bounds. Each node is
checked against an exponential Taylor enclosure in the replay modules.
Monotonicity covers the short intervals next to the two cutoff joins.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff

open Profiles CAS.Continuum RationalInterval CAS.Numerics

/-- The rational mesh nodes where an exponential enclosure is replayed. -/
def node (i : Fin 1521) : ℚ := (3240 + i.val) / 800

/-- Proposed billionth-grid lower endpoints, embedded from `nodes.json` in blocks of 128 natural
slots of 32 bits. -/
def lowerEndpointBlocks : ℕ → ℕ :=
  json_slot_blocks% nat 32 128 (include_str "nodes.json") "lowerEndpoints" 1521

/-- Proposed billionth-grid lower endpoints, independently checked below. -/
def lowerEndpoints : Array ℤ :=
  Array.ofFn (n := 1521) fun i ↦ (blockSlot 32 128 lowerEndpointBlocks i : ℤ)

/-- For `i < 1521`, `lowerEndpoints[i]!` is slot `i` of `lowerEndpointBlocks`. -/
theorem lowerEndpoints_getElem! {i : ℕ} (hi : i < 1521) :
    lowerEndpoints[i]! = (blockSlot 32 128 lowerEndpointBlocks i : ℤ) := by
  simp [lowerEndpoints, hi]

/-- A narrow proposed cutoff interval at a transition node. -/
def nodeRange (i : Fin 1521) : RationalInterval where
  lo := lowerEndpoints[i.val]! / 1000000000
  hi := lowerEndpoints[i.val]! / 1000000000 + 3 / 1000000000
  hle := by linarith

/-- The exponential enclosure used to check a stored cutoff interval. -/
def nodeExpRange (i : Fin 1521) : RationalInterval :=
  expRangeWith (const (Profiles.cutoffExponent (node i))) 16

/-- Two rational endpoint comparisons certify one proposed node interval. -/
def NodeCheck (i : Fin 1521) : Prop :=
  CutoffEnclosureCheck (nodeExpRange i) (nodeRange i)

instance (i : Fin 1521) : Decidable (NodeCheck i) := by
  unfold NodeCheck
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff
