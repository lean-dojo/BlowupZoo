/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows
public import NavierStokes.Nonuniqueness.Ball.QTables.GridNumerators
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedRounding

/-!
# The radial combinations of the compensation entries at the nodes

For the stored entry `s`, its angular mode `n` and a node of the radial rule, the radial
combination `Gₛₙ(x) = ∑ₘ qₛₘₙ ρₛₘ(π x / 64)` times the node weight is one slot of
`gNodeRow s p i`, the row of all `150` angular modes at node `i` of panel `p`: the packed
combination of the `300` coefficient rows of the entry (`qRowWide`, the grid numerators in biased
`222`-bit slots) with the weighted radial modes at the node as coefficients, rounded to the grid
`2 ^ (-54)`. The slots of `gNodeRow` have width `136` and hold the value plus `2 ^ 63`, so that
the product of two such rows of `150` slots carries their dot product in one slot.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The mode type of the stored entry `s`: `0` for `cos ((2m + 1) t)` (entries `0, 1, 3`), `1`
for `sin ((2m + 2) t)`. -/
def rhoType (s : Fin 6) : ℕ := if s = 0 ∨ s = 1 ∨ s = 3 then 0 else 1

/-- Radial row `m` of entry `s`: the `150` grid numerators as biased `222`-bit slots. -/
def qRowWide (s : Fin 6) (m : ℕ) : ℕ :=
  packSlots 222 150 fun n ↦
    Nat.add (slot (gridWidth s (m / 30)) n (gridRowNat s m))
      (slotBias 222 - slotBias (gridWidth s (m / 30)))

/-- `∑ₘ qₛₘₙ ρ'ₘ` over the `300` radial modes at node `i` of panel `p`, for all `150` angular
modes, on the grid `2 ^ (-200)`, in biased `222`-bit slots. -/
def gNodeRaw (s : Fin 6) (p i : ℕ) : ℕ :=
  packedRowCombination 222 150 300 (slotBias 82) (fun m ↦ slot 82 m (rhoRow (rhoType s) p i))
    (qRowWide s)

/-- The row `gNodeRaw s p i` rounded to the grid `2 ^ (-54)`, each slot the value plus `2 ^ 63`
in `136` bits. -/
def gNodeRow (s : Fin 6) (p i : ℕ) : ℕ :=
  Nat.mod (Nat.sub (roundRowByHalving 222 136 146 8 (gNodeRaw s p i))
    (constSlots 136 150 (slotBias 136 - 2 ^ 63))) (Nat.pow 2 (136 * 150))

/-- The bits `64, …, 135` of every slot of a row of `150` slots of width `136`: a row whose `and`
with the mask vanishes has all slots below `2 ^ 64`. -/
def gHighMask : ℕ := constSlots 136 150 (2 ^ 136 - 2 ^ 64)

/-! ### Evaluation with shared rows

The coefficient rows of an entry are shared by all nodes. The list `qRowsWide s` is a constant,
so an evaluator computes it once; `gNodeRowWith` reads the rows from it and agrees with
`gNodeRow` (`gNodeRowWith_eq`). -/

/-- The `300` coefficient rows of entry `s`. -/
def qRowsWide (s : Fin 6) : List ℕ := (List.range 300).map (qRowWide s)

/-- The 300-row table returns the prescribed widened compensation coefficient row at each active
radial index. -/
theorem qRowsWide_getD {s : Fin 6} {m : ℕ} (hm : m < 300) :
    (qRowsWide s).getD m 0 = qRowWide s m := by
  unfold qRowsWide
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hm),
    List.getElem_map, List.getElem_range]

/-- `gNodeRow` with the coefficient rows read from a list. -/
def gNodeRowWith (rows : List ℕ) (s : Fin 6) (p i : ℕ) : ℕ :=
  Nat.mod (Nat.sub (roundRowByHalving 222 136 146 8
      (packedRowCombination 222 150 300 (slotBias 82)
        (fun m ↦ slot 82 m (rhoRow (rhoType s) p i)) (fun m ↦ rows.getD m 0)))
    (constSlots 136 150 (slotBias 136 - 2 ^ 63))) (Nat.pow 2 (136 * 150))

/-- The radial combination program using the stored row list equals the program using the row
function. -/
theorem gNodeRowWith_eq (s : Fin 6) (p i : ℕ) :
    gNodeRowWith (qRowsWide s) s p i = gNodeRow s p i := by
  have hs : natSum 300 (fun m ↦ (qRowsWide s).getD m 0) = natSum 300 (qRowWide s) := by
    rw [natSum_eq_sum, natSum_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ qRowsWide_getD (Finset.mem_range.mp hj)
  have hm : natSum 300 (fun j ↦
        Nat.mul (slot 82 j (rhoRow (rhoType s) p i)) ((qRowsWide s).getD j 0)) =
      natSum 300 (fun j ↦ Nat.mul (slot 82 j (rhoRow (rhoType s) p i)) (qRowWide s j)) := by
    rw [natSum_eq_sum, natSum_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [qRowsWide_getD (Finset.mem_range.mp hj)]
  unfold gNodeRowWith gNodeRow gNodeRaw packedRowCombination
  rw [hs, hm]

end NavierStokes.Nonuniqueness.Ball
