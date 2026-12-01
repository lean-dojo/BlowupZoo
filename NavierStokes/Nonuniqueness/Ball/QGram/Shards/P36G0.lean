/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `36`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `36`, odd sector. -/
def oddOutLitP36N0 : ℕ := precomputed% 10816 0x5a5c1646a3a66ff1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP36) (slot (80 * 1260) 1 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `36`, even sector. -/
def evenOutLitP36N0 : ℕ := precomputed% 6400 0xce003c7adb42cad0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP36) (slot (80 * 1257) 1 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N0 : oddOut 36 0 = oddOutLitP36N0 ∧
    evenOut 36 0 = evenOutLitP36N0 := by
  have h0 := oddGramNodesP36_spec 0
  have h1 := oddGramNodesP36_spec 1
  have h2 := evenGramNodesP36_spec 0
  have h3 := evenGramNodesP36_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N0 : slot 128 (25 * (25 + 1)) (oddOut 36 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 0) = 1 := by
  rw [gramOutP36N0.1, gramOutP36N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `36`, odd sector. -/
def oddOutLitP36N1 : ℕ := precomputed% 10816 0x853dc69365951a75
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP36) (slot (80 * 1260) 3 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `36`, even sector. -/
def evenOutLitP36N1 : ℕ := precomputed% 6400 0xf9313fac45d0cd44
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP36) (slot (80 * 1257) 3 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N1 : oddOut 36 1 = oddOutLitP36N1 ∧
    evenOut 36 1 = evenOutLitP36N1 := by
  have h0 := oddGramNodesP36_spec 2
  have h1 := oddGramNodesP36_spec 3
  have h2 := evenGramNodesP36_spec 2
  have h3 := evenGramNodesP36_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N1 : slot 128 (25 * (25 + 1)) (oddOut 36 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 1) = 1 := by
  rw [gramOutP36N1.1, gramOutP36N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `36`, odd sector. -/
def oddOutLitP36N2 : ℕ := precomputed% 10816 0x1c9f237548b7e3ac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP36) (slot (80 * 1260) 5 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `36`, even sector. -/
def evenOutLitP36N2 : ℕ := precomputed% 6400 0xd3acef934588c144
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP36) (slot (80 * 1257) 5 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N2 : oddOut 36 2 = oddOutLitP36N2 ∧
    evenOut 36 2 = evenOutLitP36N2 := by
  have h0 := oddGramNodesP36_spec 4
  have h1 := oddGramNodesP36_spec 5
  have h2 := evenGramNodesP36_spec 4
  have h3 := evenGramNodesP36_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N2 : slot 128 (25 * (25 + 1)) (oddOut 36 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 2) = 1 := by
  rw [gramOutP36N2.1, gramOutP36N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `36`, odd sector. -/
def oddOutLitP36N3 : ℕ := precomputed% 10816 0xb0b071548abd972a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP36) (slot (80 * 1260) 7 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `36`, even sector. -/
def evenOutLitP36N3 : ℕ := precomputed% 6400 0x583c8541a5a8d559
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP36) (slot (80 * 1257) 7 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N3 : oddOut 36 3 = oddOutLitP36N3 ∧
    evenOut 36 3 = evenOutLitP36N3 := by
  have h0 := oddGramNodesP36_spec 6
  have h1 := oddGramNodesP36_spec 7
  have h2 := evenGramNodesP36_spec 6
  have h3 := evenGramNodesP36_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N3 : slot 128 (25 * (25 + 1)) (oddOut 36 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 3) = 1 := by
  rw [gramOutP36N3.1, gramOutP36N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B0 : ℕ := precomputed% 20800 0xc102f2e217f821ea
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 0 : ℤ) * pairsWide 650 oddOutLitP36N0)
      ((gramNodeWeight 36 1 : ℤ) * pairsWide 650 oddOutLitP36N1))
      ((gramNodeWeight 36 2 : ℤ) * pairsWide 650 oddOutLitP36N2))
      ((gramNodeWeight 36 3 : ℤ) * pairsWide 650 oddOutLitP36N3))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B0 : (oddSumLitP36B0 : ℤ) =
    (gramNodeWeight 36 0 : ℤ) * pairsWide 650 (oddOut 36 0) +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 650 (oddOut 36 1) +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 650 (oddOut 36 2) +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 650 (oddOut 36 3) + zBias 256 650 := by
  rw [gramOutP36N0.1, gramOutP36N1.1, gramOutP36N2.1, gramOutP36N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B0 : ℕ := precomputed% 12160 0xb56df5c60ee90488
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 0 : ℤ) * pairsWide 380 evenOutLitP36N0)
      ((gramNodeWeight 36 1 : ℤ) * pairsWide 380 evenOutLitP36N1))
      ((gramNodeWeight 36 2 : ℤ) * pairsWide 380 evenOutLitP36N2))
      ((gramNodeWeight 36 3 : ℤ) * pairsWide 380 evenOutLitP36N3))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B0 : (evenSumLitP36B0 : ℤ) =
    (gramNodeWeight 36 0 : ℤ) * pairsWide 380 (evenOut 36 0) +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 380 (evenOut 36 1) +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 380 (evenOut 36 2) +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 380 (evenOut 36 3) + zBias 256 380 := by
  rw [gramOutP36N0.2, gramOutP36N1.2, gramOutP36N2.2, gramOutP36N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `36`, odd sector. -/
def oddOutLitP36N4 : ℕ := precomputed% 10816 0xa79de63d6b450ef9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP36) (slot (80 * 1260) 9 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `36`, even sector. -/
def evenOutLitP36N4 : ℕ := precomputed% 6400 0x2530570f6fc844cf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP36) (slot (80 * 1257) 9 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N4 : oddOut 36 4 = oddOutLitP36N4 ∧
    evenOut 36 4 = evenOutLitP36N4 := by
  have h0 := oddGramNodesP36_spec 8
  have h1 := oddGramNodesP36_spec 9
  have h2 := evenGramNodesP36_spec 8
  have h3 := evenGramNodesP36_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N4 : slot 128 (25 * (25 + 1)) (oddOut 36 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 4) = 1 := by
  rw [gramOutP36N4.1, gramOutP36N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `36`, odd sector. -/
def oddOutLitP36N5 : ℕ := precomputed% 10816 0xe4c8535d8db5f0f2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP36) (slot (80 * 1260) 11 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `36`, even sector. -/
def evenOutLitP36N5 : ℕ := precomputed% 6400 0xce20a216700f1617
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP36) (slot (80 * 1257) 11 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N5 : oddOut 36 5 = oddOutLitP36N5 ∧
    evenOut 36 5 = evenOutLitP36N5 := by
  have h0 := oddGramNodesP36_spec 10
  have h1 := oddGramNodesP36_spec 11
  have h2 := evenGramNodesP36_spec 10
  have h3 := evenGramNodesP36_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N5 : slot 128 (25 * (25 + 1)) (oddOut 36 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 5) = 1 := by
  rw [gramOutP36N5.1, gramOutP36N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `36`, odd sector. -/
def oddOutLitP36N6 : ℕ := precomputed% 10816 0x9c47bb17215869fe
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP36) (slot (80 * 1260) 13 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `36`, even sector. -/
def evenOutLitP36N6 : ℕ := precomputed% 6400 0x37827533815f9035
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP36) (slot (80 * 1257) 13 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N6 : oddOut 36 6 = oddOutLitP36N6 ∧
    evenOut 36 6 = evenOutLitP36N6 := by
  have h0 := oddGramNodesP36_spec 12
  have h1 := oddGramNodesP36_spec 13
  have h2 := evenGramNodesP36_spec 12
  have h3 := evenGramNodesP36_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N6 : slot 128 (25 * (25 + 1)) (oddOut 36 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 6) = 1 := by
  rw [gramOutP36N6.1, gramOutP36N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `36`, odd sector. -/
def oddOutLitP36N7 : ℕ := precomputed% 10816 0x9de95d4cad3e9eb6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP36) (slot (80 * 1260) 15 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `36`, even sector. -/
def evenOutLitP36N7 : ℕ := precomputed% 6400 0x8e3360b6e66a8ae5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP36) (slot (80 * 1257) 15 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N7 : oddOut 36 7 = oddOutLitP36N7 ∧
    evenOut 36 7 = evenOutLitP36N7 := by
  have h0 := oddGramNodesP36_spec 14
  have h1 := oddGramNodesP36_spec 15
  have h2 := evenGramNodesP36_spec 14
  have h3 := evenGramNodesP36_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N7 : slot 128 (25 * (25 + 1)) (oddOut 36 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 7) = 1 := by
  rw [gramOutP36N7.1, gramOutP36N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B1 : ℕ := precomputed% 20800 0xd1ce8085a1ed7b9d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 4 : ℤ) * pairsWide 650 oddOutLitP36N4)
      ((gramNodeWeight 36 5 : ℤ) * pairsWide 650 oddOutLitP36N5))
      ((gramNodeWeight 36 6 : ℤ) * pairsWide 650 oddOutLitP36N6))
      ((gramNodeWeight 36 7 : ℤ) * pairsWide 650 oddOutLitP36N7))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B1 : (oddSumLitP36B1 : ℤ) =
    (gramNodeWeight 36 4 : ℤ) * pairsWide 650 (oddOut 36 4) +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 650 (oddOut 36 5) +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 650 (oddOut 36 6) +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 650 (oddOut 36 7) + zBias 256 650 := by
  rw [gramOutP36N4.1, gramOutP36N5.1, gramOutP36N6.1, gramOutP36N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B1 : ℕ := precomputed% 12160 0x7d2686dfe7c36bfe
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 4 : ℤ) * pairsWide 380 evenOutLitP36N4)
      ((gramNodeWeight 36 5 : ℤ) * pairsWide 380 evenOutLitP36N5))
      ((gramNodeWeight 36 6 : ℤ) * pairsWide 380 evenOutLitP36N6))
      ((gramNodeWeight 36 7 : ℤ) * pairsWide 380 evenOutLitP36N7))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B1 : (evenSumLitP36B1 : ℤ) =
    (gramNodeWeight 36 4 : ℤ) * pairsWide 380 (evenOut 36 4) +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 380 (evenOut 36 5) +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 380 (evenOut 36 6) +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 380 (evenOut 36 7) + zBias 256 380 := by
  rw [gramOutP36N4.2, gramOutP36N5.2, gramOutP36N6.2, gramOutP36N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
