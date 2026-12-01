/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramRanges
public import CAS.Continuum.Interval.Rational.FiniteSum
public import CAS.Numerics.Tactic
public import CAS.Numerics.SlotBlocks
public meta import CAS.Numerics.Json

/-!
# Dyadic data for the refined Gram cells

Each row contains the six scaled numerator intervals, followed by the reciprocal
reserve interval. Every endpoint uses the common denominator `2^40`. The data
are used only through finite checks that `gramCellBox` succeeds and that its
seven intervals lie within the recorded bounds.

Each of the fourteen endpoint columns is embedded from `candidates.json` as its own table, in
blocks of 128 biased slots of 48 bits, so a kernel lookup reads one short literal. The table of
rows is `Array.ofFn` of the decoded endpoints; proofs read it through `Array.getElem?_ofFn`.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Continuum RationalInterval Profiles.NonlinearWeightBounds
open CAS.Numerics

/-- The lower endpoints of the stored interval 0 of every cell. -/
def gramCellEndpoint00Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "0.0"
    1026

/-- The upper endpoints of the stored interval 0 of every cell. -/
def gramCellEndpoint01Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "0.1"
    1026

/-- The lower endpoints of the stored interval 1 of every cell. -/
def gramCellEndpoint10Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "1.0"
    1026

/-- The upper endpoints of the stored interval 1 of every cell. -/
def gramCellEndpoint11Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "1.1"
    1026

/-- The lower endpoints of the stored interval 2 of every cell. -/
def gramCellEndpoint20Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "2.0"
    1026

/-- The upper endpoints of the stored interval 2 of every cell. -/
def gramCellEndpoint21Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "2.1"
    1026

/-- The lower endpoints of the stored interval 3 of every cell. -/
def gramCellEndpoint30Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "3.0"
    1026

/-- The upper endpoints of the stored interval 3 of every cell. -/
def gramCellEndpoint31Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "3.1"
    1026

/-- The lower endpoints of the stored interval 4 of every cell. -/
def gramCellEndpoint40Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "4.0"
    1026

/-- The upper endpoints of the stored interval 4 of every cell. -/
def gramCellEndpoint41Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "4.1"
    1026

/-- The lower endpoints of the stored interval 5 of every cell. -/
def gramCellEndpoint50Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "5.0"
    1026

/-- The upper endpoints of the stored interval 5 of every cell. -/
def gramCellEndpoint51Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "5.1"
    1026

/-- The lower endpoints of the stored interval 6 of every cell. -/
def gramCellEndpoint60Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "6.0"
    1026

/-- The upper endpoints of the stored interval 6 of every cell. -/
def gramCellEndpoint61Blocks : ℕ → ℕ :=
  json_slot_blocks% biased 48 128 (include_str "GramSums/candidates.json") "cellEndpoints" "6.1"
    1026

/-- The blocks of the lower (`upper = false`) or upper endpoints of the stored interval `j`. -/
def gramCellEndpointBlocks (j : ℕ) (upper : Bool) : ℕ → ℕ :=
  cond (Nat.beq j 0) (cond upper gramCellEndpoint01Blocks gramCellEndpoint00Blocks) <|
  cond (Nat.beq j 1) (cond upper gramCellEndpoint11Blocks gramCellEndpoint10Blocks) <|
  cond (Nat.beq j 2) (cond upper gramCellEndpoint21Blocks gramCellEndpoint20Blocks) <|
  cond (Nat.beq j 3) (cond upper gramCellEndpoint31Blocks gramCellEndpoint30Blocks) <|
  cond (Nat.beq j 4) (cond upper gramCellEndpoint41Blocks gramCellEndpoint40Blocks) <|
  cond (Nat.beq j 5) (cond upper gramCellEndpoint51Blocks gramCellEndpoint50Blocks) <|
    cond upper gramCellEndpoint61Blocks gramCellEndpoint60Blocks

/-- The stored endpoints of interval `j` on cell `k`, in units of `2⁻⁴⁰`. -/
def gramCellEndpoints (k j : ℕ) : ℤ × ℤ :=
  (blockSignedSlot 48 128 (gramCellEndpointBlocks j false) k,
    blockSignedSlot 48 128 (gramCellEndpointBlocks j true) k)

/-- The seven stored endpoint pairs of cell `k`. -/
def gramCellRow (k : ℕ) : Array (ℤ × ℤ) := Array.ofFn (n := 7) fun j ↦ gramCellEndpoints k j

/-- The seven signed dyadic endpoint pairs on each regular integration cell. -/
def gramCellDyadicData : Array (Array (ℤ × ℤ)) := Array.ofFn (n := 1026) fun k ↦ gramCellRow k

/-- Row `k` of the stored table is the decoded row. -/
theorem gramCellDyadicData_getD {k : ℕ} (hk : k < 1026) :
    gramCellDyadicData[k]?.getD #[] = gramCellRow k := by
  simp [gramCellDyadicData, hk]

/-- Pair `j` of a decoded row is the stored endpoint pair. -/
theorem gramCellRow_getD (k : ℕ) {j : ℕ} (hj : j < 7) :
    (gramCellRow k)[j]?.getD (0, 0) = gramCellEndpoints k j := by
  simp [gramCellRow, hj]

/-- Every regular cell has all six numerator intervals and its reciprocal reserve. -/
theorem gramCellDyadicData_shape : gramCellDyadicData.size = 1026 ∧
    ∀ k : Fin 1026, (gramCellDyadicData[k.val]?.getD #[]).size = 7 := by
  refine ⟨Array.size_ofFn, fun k ↦ ?_⟩
  rw [gramCellDyadicData_getD k.isLt, gramCellRow, Array.size_ofFn]

/-- Recover one cell box from the common-denominator integer data. -/
def recordedGramCellBox (k : ℕ) : GramCellBox :=
  let row := gramCellDyadicData[k]?.getD #[]
  let range (j : ℕ) : RationalInterval :=
    let pair := row[j]?.getD (0, 0)
    (const (1 / 1099511627776)).mul (integerHull pair.1 pair.2)
  { numerator := fun i ↦ range (2 * i.1.val + if i.2 then 1 else 0)
    inverseWeight := range 6 }

/-- All six numerator intervals and the reciprocal reserve lie inside an outer cell box. -/
def GramCellBox.ContainedIn (box outer : GramCellBox) : Prop :=
  (∀ i, (outer.numerator i).lo ≤ (box.numerator i).lo ∧
    (box.numerator i).hi ≤ (outer.numerator i).hi) ∧
  outer.inverseWeight.lo ≤ box.inverseWeight.lo ∧
    box.inverseWeight.hi ≤ outer.inverseWeight.hi

instance (box outer : GramCellBox) : Decidable (box.ContainedIn outer) := by
  unfold GramCellBox.ContainedIn
  infer_instance

/-- Containment transfers every real numerator value to the outer box. -/
theorem GramCellBox.ContainedIn.numerator_memReal {box outer : GramCellBox}
    (h : box.ContainedIn outer) {i : Fin 3 × Bool} {x : ℝ}
    (hx : (box.numerator i).MemReal x) : (outer.numerator i).MemReal x := by
  have hlo : ((outer.numerator i).lo : ℝ) ≤ (box.numerator i).lo := by
    exact_mod_cast (h.1 i).1
  have hhi : ((box.numerator i).hi : ℝ) ≤ (outer.numerator i).hi := by
    exact_mod_cast (h.1 i).2
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- Containment transfers every real reciprocal-reserve value to the outer box. -/
theorem GramCellBox.ContainedIn.inverseWeight_memReal {box outer : GramCellBox}
    (h : box.ContainedIn outer) {x : ℝ}
    (hx : box.inverseWeight.MemReal x) : outer.inverseWeight.MemReal x := by
  have hlo : (outer.inverseWeight.lo : ℝ) ≤ box.inverseWeight.lo := by
    exact_mod_cast h.2.1
  have hhi : (box.inverseWeight.hi : ℝ) ≤ outer.inverseWeight.hi := by
    exact_mod_cast h.2.2
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- The cell calculation succeeds, with all seven intervals inside the recorded dyadic bounds. -/
def GramRecordedCellCheck (k : ℕ) : Prop :=
  match gramCellBox k with
  | none => False
  | some box => box.ContainedIn (recordedGramCellBox k)

instance (k : ℕ) : Decidable (GramRecordedCellCheck k) :=
  match (motive := ∀ result : Option GramCellBox, Decidable (match result with
    | none => False
    | some box => box.ContainedIn (recordedGramCellBox k))) gramCellBox k with
  | none => inferInstanceAs (Decidable False)
  | some box => inferInstanceAs (Decidable (box.ContainedIn (recordedGramCellBox k)))

/-- A checked cell supplies a successful computed box contained in the recorded box. -/
theorem gramCellBox_contained_of_check (k : ℕ) (h : GramRecordedCellCheck k) :
    ∃ box, gramCellBox k = some box ∧ box.ContainedIn (recordedGramCellBox k) := by
  unfold GramRecordedCellCheck at h
  split at h
  · exact False.elim h
  next box hbox => exact ⟨box, hbox, h⟩

end DeGregorio.Stability.Refined.Canonical
