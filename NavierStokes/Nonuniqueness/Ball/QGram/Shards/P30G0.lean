/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `30`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `30`, odd sector. -/
def oddOutLitP30N0 : ℕ := precomputed% 10816 0xeb04140e0b9b678b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP30) (slot (80 * 1260) 1 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `30`, even sector. -/
def evenOutLitP30N0 : ℕ := precomputed% 6400 0x9d80a07ed3482b8a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP30) (slot (80 * 1257) 1 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N0 : oddOut 30 0 = oddOutLitP30N0 ∧
    evenOut 30 0 = evenOutLitP30N0 := by
  have h0 := oddGramNodesP30_spec 0
  have h1 := oddGramNodesP30_spec 1
  have h2 := evenGramNodesP30_spec 0
  have h3 := evenGramNodesP30_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N0 : slot 128 (25 * (25 + 1)) (oddOut 30 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 0) = 1 := by
  rw [gramOutP30N0.1, gramOutP30N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `30`, odd sector. -/
def oddOutLitP30N1 : ℕ := precomputed% 10816 0x497675a4a0cb89a9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP30) (slot (80 * 1260) 3 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `30`, even sector. -/
def evenOutLitP30N1 : ℕ := precomputed% 6400 0x8803f8f4c3fe9459
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP30) (slot (80 * 1257) 3 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N1 : oddOut 30 1 = oddOutLitP30N1 ∧
    evenOut 30 1 = evenOutLitP30N1 := by
  have h0 := oddGramNodesP30_spec 2
  have h1 := oddGramNodesP30_spec 3
  have h2 := evenGramNodesP30_spec 2
  have h3 := evenGramNodesP30_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N1 : slot 128 (25 * (25 + 1)) (oddOut 30 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 1) = 1 := by
  rw [gramOutP30N1.1, gramOutP30N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `30`, odd sector. -/
def oddOutLitP30N2 : ℕ := precomputed% 10816 0x02e9d3d29cd03e07
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP30) (slot (80 * 1260) 5 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `30`, even sector. -/
def evenOutLitP30N2 : ℕ := precomputed% 6400 0x95fdd3c3d0df89e5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP30) (slot (80 * 1257) 5 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N2 : oddOut 30 2 = oddOutLitP30N2 ∧
    evenOut 30 2 = evenOutLitP30N2 := by
  have h0 := oddGramNodesP30_spec 4
  have h1 := oddGramNodesP30_spec 5
  have h2 := evenGramNodesP30_spec 4
  have h3 := evenGramNodesP30_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N2 : slot 128 (25 * (25 + 1)) (oddOut 30 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 2) = 1 := by
  rw [gramOutP30N2.1, gramOutP30N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `30`, odd sector. -/
def oddOutLitP30N3 : ℕ := precomputed% 10816 0xac38cb19b7fccb5c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP30) (slot (80 * 1260) 7 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `30`, even sector. -/
def evenOutLitP30N3 : ℕ := precomputed% 6400 0x618e8e13e4e0207e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP30) (slot (80 * 1257) 7 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N3 : oddOut 30 3 = oddOutLitP30N3 ∧
    evenOut 30 3 = evenOutLitP30N3 := by
  have h0 := oddGramNodesP30_spec 6
  have h1 := oddGramNodesP30_spec 7
  have h2 := evenGramNodesP30_spec 6
  have h3 := evenGramNodesP30_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N3 : slot 128 (25 * (25 + 1)) (oddOut 30 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 3) = 1 := by
  rw [gramOutP30N3.1, gramOutP30N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B0 : ℕ := precomputed% 20800 0xbd5509e964cdc2e0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 0 : ℤ) * pairsWide 650 oddOutLitP30N0)
      ((gramNodeWeight 30 1 : ℤ) * pairsWide 650 oddOutLitP30N1))
      ((gramNodeWeight 30 2 : ℤ) * pairsWide 650 oddOutLitP30N2))
      ((gramNodeWeight 30 3 : ℤ) * pairsWide 650 oddOutLitP30N3))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B0 : (oddSumLitP30B0 : ℤ) =
    (gramNodeWeight 30 0 : ℤ) * pairsWide 650 (oddOut 30 0) +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 650 (oddOut 30 1) +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 650 (oddOut 30 2) +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 650 (oddOut 30 3) + zBias 256 650 := by
  rw [gramOutP30N0.1, gramOutP30N1.1, gramOutP30N2.1, gramOutP30N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B0 : ℕ := precomputed% 12160 0x506b989400dfe8bf
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 0 : ℤ) * pairsWide 380 evenOutLitP30N0)
      ((gramNodeWeight 30 1 : ℤ) * pairsWide 380 evenOutLitP30N1))
      ((gramNodeWeight 30 2 : ℤ) * pairsWide 380 evenOutLitP30N2))
      ((gramNodeWeight 30 3 : ℤ) * pairsWide 380 evenOutLitP30N3))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B0 : (evenSumLitP30B0 : ℤ) =
    (gramNodeWeight 30 0 : ℤ) * pairsWide 380 (evenOut 30 0) +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 380 (evenOut 30 1) +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 380 (evenOut 30 2) +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 380 (evenOut 30 3) + zBias 256 380 := by
  rw [gramOutP30N0.2, gramOutP30N1.2, gramOutP30N2.2, gramOutP30N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `30`, odd sector. -/
def oddOutLitP30N4 : ℕ := precomputed% 10816 0xa0d031c673c1a894
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP30) (slot (80 * 1260) 9 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `30`, even sector. -/
def evenOutLitP30N4 : ℕ := precomputed% 6400 0x98a8676fb1825e77
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP30) (slot (80 * 1257) 9 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N4 : oddOut 30 4 = oddOutLitP30N4 ∧
    evenOut 30 4 = evenOutLitP30N4 := by
  have h0 := oddGramNodesP30_spec 8
  have h1 := oddGramNodesP30_spec 9
  have h2 := evenGramNodesP30_spec 8
  have h3 := evenGramNodesP30_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N4 : slot 128 (25 * (25 + 1)) (oddOut 30 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 4) = 1 := by
  rw [gramOutP30N4.1, gramOutP30N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `30`, odd sector. -/
def oddOutLitP30N5 : ℕ := precomputed% 10816 0x1ccd9d51c5194639
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP30) (slot (80 * 1260) 11 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `30`, even sector. -/
def evenOutLitP30N5 : ℕ := precomputed% 6400 0x5a886f58d5fa3b44
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP30) (slot (80 * 1257) 11 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N5 : oddOut 30 5 = oddOutLitP30N5 ∧
    evenOut 30 5 = evenOutLitP30N5 := by
  have h0 := oddGramNodesP30_spec 10
  have h1 := oddGramNodesP30_spec 11
  have h2 := evenGramNodesP30_spec 10
  have h3 := evenGramNodesP30_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N5 : slot 128 (25 * (25 + 1)) (oddOut 30 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 5) = 1 := by
  rw [gramOutP30N5.1, gramOutP30N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `30`, odd sector. -/
def oddOutLitP30N6 : ℕ := precomputed% 10816 0xecf404148b72776d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP30) (slot (80 * 1260) 13 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `30`, even sector. -/
def evenOutLitP30N6 : ℕ := precomputed% 6400 0x3ed10588e2bd678a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP30) (slot (80 * 1257) 13 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N6 : oddOut 30 6 = oddOutLitP30N6 ∧
    evenOut 30 6 = evenOutLitP30N6 := by
  have h0 := oddGramNodesP30_spec 12
  have h1 := oddGramNodesP30_spec 13
  have h2 := evenGramNodesP30_spec 12
  have h3 := evenGramNodesP30_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N6 : slot 128 (25 * (25 + 1)) (oddOut 30 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 6) = 1 := by
  rw [gramOutP30N6.1, gramOutP30N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `30`, odd sector. -/
def oddOutLitP30N7 : ℕ := precomputed% 10816 0x8fb445b9ffd7388e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP30) (slot (80 * 1260) 15 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `30`, even sector. -/
def evenOutLitP30N7 : ℕ := precomputed% 6400 0x99fdf576581e2086
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP30) (slot (80 * 1257) 15 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N7 : oddOut 30 7 = oddOutLitP30N7 ∧
    evenOut 30 7 = evenOutLitP30N7 := by
  have h0 := oddGramNodesP30_spec 14
  have h1 := oddGramNodesP30_spec 15
  have h2 := evenGramNodesP30_spec 14
  have h3 := evenGramNodesP30_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N7 : slot 128 (25 * (25 + 1)) (oddOut 30 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 7) = 1 := by
  rw [gramOutP30N7.1, gramOutP30N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B1 : ℕ := precomputed% 20800 0xb261de9d3fa77412
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 4 : ℤ) * pairsWide 650 oddOutLitP30N4)
      ((gramNodeWeight 30 5 : ℤ) * pairsWide 650 oddOutLitP30N5))
      ((gramNodeWeight 30 6 : ℤ) * pairsWide 650 oddOutLitP30N6))
      ((gramNodeWeight 30 7 : ℤ) * pairsWide 650 oddOutLitP30N7))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B1 : (oddSumLitP30B1 : ℤ) =
    (gramNodeWeight 30 4 : ℤ) * pairsWide 650 (oddOut 30 4) +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 650 (oddOut 30 5) +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 650 (oddOut 30 6) +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 650 (oddOut 30 7) + zBias 256 650 := by
  rw [gramOutP30N4.1, gramOutP30N5.1, gramOutP30N6.1, gramOutP30N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B1 : ℕ := precomputed% 12160 0x159de147426b00fa
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 4 : ℤ) * pairsWide 380 evenOutLitP30N4)
      ((gramNodeWeight 30 5 : ℤ) * pairsWide 380 evenOutLitP30N5))
      ((gramNodeWeight 30 6 : ℤ) * pairsWide 380 evenOutLitP30N6))
      ((gramNodeWeight 30 7 : ℤ) * pairsWide 380 evenOutLitP30N7))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B1 : (evenSumLitP30B1 : ℤ) =
    (gramNodeWeight 30 4 : ℤ) * pairsWide 380 (evenOut 30 4) +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 380 (evenOut 30 5) +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 380 (evenOut 30 6) +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 380 (evenOut 30 7) + zBias 256 380 := by
  rw [gramOutP30N4.2, gramOutP30N5.2, gramOutP30N6.2, gramOutP30N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
