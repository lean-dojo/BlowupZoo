/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyStoredKernel
public import NavierStokes.Nonuniqueness.Determinant.EnergyEnclosure
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenOddFields
public import NavierStokes.Nonuniqueness.Eigenvalue.Coordinates
public import Mathlib.Analysis.Real.Pi.Bounds
public import CAS.Numerics.PackedSpreadSteps
public import CAS.Continuum.Interval.Rational.Basic

/-!
# The totals and entry checks of the energy kernel

The stored energy kernel checks the values of the four program groups of every pair of fields at
the nodes `j < 305`. The pair `(a, b)`, `a ≤ b`, sits at `pairIndex a b` (`pairs_idxOf`), its
group values in the stored literal at `4 pairIndex a b + g` (`getD_energyStoredGroup`), and their
totals over the nodes are read from one packed number (`totalPack`, `groupTotal_eq_totalPack`).
Two fields whose node values are checked have energy node sums within
`storedNodeErr R (shardTol scale)` of `storedNodeValue` of the totals, `22³ storedNodeValue` being
`π energyKernelValue` (`storedNodeValue_eq`). `energyEntryOk` is the rational check of an entry
against both ends of the bounds of the weights and of `π` (`piLower`, `piUpper`); the energy
enclosure of a family (`Shifted.frozenEnergy_enclosure_of`) is built from these pieces.
-/

@[expose] public section

open CAS.Continuum.RationalInterval (piLower piUpper)

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics Finset FiniteRank

/-! ### The row distances of the stored fields -/

/-- The uniform bound of the row distances of the stored fields. -/
noncomputable def storedXiErr : ℝ :=
  2 * 150 * (2 ^ 7 * (302 * 303)) * ((302 + 601 / 2 ^ 64) / 2 ^ 62 + 601 / 2 ^ 64)

/-! ### Pairs by index -/

/-- The position of the pair `(a, b)`, `a ≤ b`, in `pairs`. -/
def pairIndex (a b : ℕ) : ℕ := 25 * a - a * (a - 1) / 2 + (b - a)

/-- The pair `(a, b)`, `a ≤ b < 25`, sits at `pairIndex a b` in the pairs of the stored
energy kernel. -/
theorem pairs_idxOf : ∀ a < 25, ∀ b < 25, a ≤ b →
    storedEnergyKernel.pairs.idxOf (a, b) = pairIndex a b := by
  decide +kernel

/-- The pair indices are below `325`. -/
private theorem pairIndex_lt {a b : ℕ} (hab : a ≤ b) (hb : b < 25) : pairIndex a b < 325 := by
  unfold pairIndex
  have ha : a < 25 := by omega
  interval_cases a <;> omega

/-- For `b < 25` the index is at most `325` also when `b < a`: the truncated subtraction gives
`b - a = 0`, and `25 a - a (a - 1) / 2 ≤ 325`. -/
private theorem pairIndex_le_of_lt {a b : ℕ} (hb : b < 25) : pairIndex a b ≤ 325 := by
  rcases le_or_gt a b with hab | hba
  · exact (pairIndex_lt hab hb).le
  unfold pairIndex
  rw [Nat.sub_eq_zero_of_le hba.le, add_zero]
  rcases Nat.lt_or_ge a 51 with ha | ha
  · interval_cases a <;> omega
  · have h : 25 * a ≤ a * (a - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 25 * a * 2 = a * 50 := by ring
        _ ≤ a * (a - 1) := Nat.mul_le_mul_left a (by omega)
    rw [Nat.sub_eq_zero_of_le h]
    norm_num

/-- The stored value of the group `g` of the pair `(a, b)` is the signed slot
`4 pairIndex a b + g` of the literal. -/
theorem getD_energyStoredGroup (lit g : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b < 25) :
    (energyStoredGroup lit g).getD (storedEnergyKernel.pairs.idxOf (a, b)) 0 =
      signedSlot 48 (4 * pairIndex a b + g) lit := by
  have hi := pairIndex_lt hab hb
  rw [pairs_idxOf a (by omega) b hb hab, energyStoredGroup, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ### The node sums from checked nodes -/

/-- The total over the nodes of the stored values of the program group `g` of the pair `(a, b)`. -/
def groupTotal (scale lit : ℕ → ℕ) (g a b : ℕ) : ℤ :=
  ((List.range 305).map fun j ↦
    signedSlot 48 (4 * pairIndex a b + g) (lit j) * ((2 ^ scale j : ℕ) : ℤ)).sum

/-- The total of the stored gradient values of the pair `(a, b)` (groups `1`, `2`, `3`). -/
def gradTotal (scale lit : ℕ → ℕ) (a b : ℕ) : ℤ :=
  groupTotal scale lit 1 a b + groupTotal scale lit 2 a b + groupTotal scale lit 3 a b

/-- The total of the stored mass values of the pair `(a, b)` (group `0`). -/
def massTotal (scale lit : ℕ → ℕ) (a b : ℕ) : ℤ := groupTotal scale lit 0 a b

/-- The sum of the rounding scales of the stored values. -/
def scaleSum (scale : ℕ → ℕ) : ℕ := ((List.range 305).map fun j ↦ 2 ^ scale j).sum

/-- The rounding tolerance of the totals: three stored values per gradient total. -/
def shardTol (scale : ℕ → ℕ) : ℕ := 3 * scaleSum scale

/-- A sum over `List.range n` is the sum over `Finset.range n`. -/
theorem list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

/-- The stored values of all nodes in one number: the literals spread to slots of `424` bits and
scaled by `2^(scale j)`, so that slot `i` is `∑_j slot 48 i (lit j) 2^(scale j)`
(`slot_totalPack`). A kernel check reads the totals of all pairs from it. -/
def totalPack (scale lit : ℕ → ℕ) : ℕ :=
  ((List.range 305).map fun j ↦ spread 48 424 11 (lit j) * 2 ^ scale j).sum

set_option exponentiation.threshold 500 in
/-- Slot `i` of the packed totals is `∑_j slot 48 i (lit j) 2^(scale j)`. -/
theorem slot_totalPack {scale lit : ℕ → ℕ} (hlit : ∀ j < 305, lit j < 2 ^ (48 * 2 ^ 11))
    (htol : scaleSum scale ≤ 2 ^ 372) {i : ℕ} (hi : i < 2 ^ 11) :
    slot 424 i (totalPack scale lit) = ∑ j ∈ range 305, slot 48 i (lit j) * 2 ^ scale j := by
  have hsp : ∀ j ∈ range 305, spread 48 424 11 (lit j) * 2 ^ scale j =
      packSlots 424 (2 ^ 11) fun k ↦ slot 48 k (lit j) * 2 ^ scale j := by
    intro j hj
    have e := spread_packSlots (w := 48) (W := 424) (p := 11) (by norm_num)
      (fun k ↦ slot_lt 48 k (lit j))
    rw [packSlots_slot (hlit j (mem_range.mp hj))] at e
    rw [e, packSlots_eq_sum, packSlots_eq_sum, sum_mul]
    exact sum_congr rfl fun k _ ↦ by ring
  have hsum : totalPack scale lit = packSlots 424 (2 ^ 11) fun k ↦
      ∑ j ∈ range 305, slot 48 k (lit j) * 2 ^ scale j := by
    rw [totalPack, list_sum_range, sum_congr rfl hsp]
    simp only [packSlots_eq_sum, sum_mul]
    exact sum_comm
  have htol' : ∑ j ∈ range 305, 2 ^ scale j ≤ 2 ^ 372 := by
    rwa [scaleSum, list_sum_range] at htol
  have hb : ∀ k, ∑ j ∈ range 305, slot 48 k (lit j) * 2 ^ scale j < 2 ^ 424 := by
    intro k
    calc ∑ j ∈ range 305, slot 48 k (lit j) * 2 ^ scale j
        ≤ ∑ j ∈ range 305, 2 ^ 48 * 2 ^ scale j :=
          sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (slot_lt 48 k _).le
      _ = 2 ^ 48 * ∑ j ∈ range 305, 2 ^ scale j := by rw [mul_sum]
      _ ≤ 2 ^ 48 * 2 ^ 372 := Nat.mul_le_mul_left _ htol'
      _ < 2 ^ 424 := by norm_num
  rw [hsum, slot_packed_eq (fun k _ ↦ hb k), ite_eq_left hi]

/-- The group totals from the packed totals. -/
theorem groupTotal_eq_totalPack {scale lit : ℕ → ℕ} (hlit : ∀ j < 305, lit j < 2 ^ (48 * 2 ^ 11))
    (htol : scaleSum scale ≤ 2 ^ 372) {g : ℕ} (hg : g < 4) {a b : ℕ} (hb : b < 25) :
    groupTotal scale lit g a b = (slot 424 (4 * pairIndex a b + g) (totalPack scale lit) : ℤ) -
      2 ^ 47 * (scaleSum scale : ℤ) := by
  have hi := pairIndex_le_of_lt (a := a) hb
  rw [slot_totalPack hlit htol (by norm_num; omega), groupTotal, scaleSum, list_sum_range,
    list_sum_range]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [signedSlot, slotBias_succ 47]
  push_cast
  ring

/-- The bound of the energy node sums of two stored fields, for square sums at most `R` and a sum
`tol` of rounding scales. -/
noncomputable def storedNodeErr (R tol : ℝ) : ℝ :=
  Real.pi / 2 * (27 / (4 * 22 ^ 2) + 3 * (Frozen.energyWeight : ℝ)) *
      gramErr (√(601 * R) / 2 ^ 163) storedXiErr (1 / 2 ^ 64) +
    Real.pi / (4 * 304) * (1 / (4 * 22 ^ 2) + (Frozen.energyWeight : ℝ)) * tol / 2 ^ 390

/-- The energy node sums of two stored fields from the totals `G`, `M` of the kernel sums. -/
noncomputable def storedNodeValue (G M : ℝ) : ℝ :=
  Real.pi / (4 * 304) * (G / (4 * 22 ^ 2 * 2 ^ 390) + (Frozen.energyWeight : ℝ) * M / 2 ^ 390)

/-! ### The rational values and the entry check -/

/-- The energy node sums of two stored fields over `π`, from the totals of the stored sums. -/
def energyKernelValue (G M : ℤ) : ℚ :=
  22 ^ 3 / (4 * 304) * ((G : ℚ) / (4 * 22 ^ 2 * ((2 ^ 390 : ℕ) : ℚ)) +
    Frozen.energyWeight * M / ((2 ^ 390 : ℕ) : ℚ))

set_option exponentiation.threshold 1000 in
/-- `22³` times the node value of the totals is `π` times `energyKernelValue`. -/
theorem storedNodeValue_eq (G M : ℤ) :
    22 ^ 3 * storedNodeValue G M = Real.pi * (energyKernelValue G M : ℝ) := by
  unfold storedNodeValue energyKernelValue
  push_cast
  ring

/-- The entry `e` encloses `σ_a σ_b π K` within `ε` at both ends of the bounds `σ ∈ [1/sHi, 1/sLo]`
and `π ∈ [piLower, piUpper]`. -/
def energyEntryOk (sLo sHi : ℕ → ℚ) (ε K e : ℚ) (a b : ℕ) : Prop :=
  |piLower / (sHi a * sHi b) * K - e| ≤ ε ∧ |piUpper / (sLo a * sLo b) * K - e| ≤ ε

/-- The entry check is decidable. -/
instance (sLo sHi : ℕ → ℚ) (ε K e : ℚ) (a b : ℕ) : Decidable (energyEntryOk sLo sHi ε K e a b) := by
  unfold energyEntryOk; infer_instance

end NavierStokes.Nonuniqueness.Determinant
