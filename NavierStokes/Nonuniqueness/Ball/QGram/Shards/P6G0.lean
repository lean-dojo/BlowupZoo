/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `6`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `6`, odd sector. -/
def oddOutLitP6N0 : ℕ := precomputed% 10816 0x475c215b5d79be4b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP6) (slot (80 * 1260) 1 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `6`, even sector. -/
def evenOutLitP6N0 : ℕ := precomputed% 6400 0xe392f5b5ee44a7de
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP6) (slot (80 * 1257) 1 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N0 : oddOut 6 0 = oddOutLitP6N0 ∧
    evenOut 6 0 = evenOutLitP6N0 := by
  have h0 := oddGramNodesP6_spec 0
  have h1 := oddGramNodesP6_spec 1
  have h2 := evenGramNodesP6_spec 0
  have h3 := evenGramNodesP6_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N0 : slot 128 (25 * (25 + 1)) (oddOut 6 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 0) = 1 := by
  rw [gramOutP6N0.1, gramOutP6N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `6`, odd sector. -/
def oddOutLitP6N1 : ℕ := precomputed% 10816 0x18eb8495a6880169
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP6) (slot (80 * 1260) 3 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `6`, even sector. -/
def evenOutLitP6N1 : ℕ := precomputed% 6400 0x488722df6216ef6c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP6) (slot (80 * 1257) 3 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N1 : oddOut 6 1 = oddOutLitP6N1 ∧
    evenOut 6 1 = evenOutLitP6N1 := by
  have h0 := oddGramNodesP6_spec 2
  have h1 := oddGramNodesP6_spec 3
  have h2 := evenGramNodesP6_spec 2
  have h3 := evenGramNodesP6_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N1 : slot 128 (25 * (25 + 1)) (oddOut 6 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 1) = 1 := by
  rw [gramOutP6N1.1, gramOutP6N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `6`, odd sector. -/
def oddOutLitP6N2 : ℕ := precomputed% 10816 0x98d2d837b4820358
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP6) (slot (80 * 1260) 5 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `6`, even sector. -/
def evenOutLitP6N2 : ℕ := precomputed% 6400 0x7a0e8ee0be1cfe63
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP6) (slot (80 * 1257) 5 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N2 : oddOut 6 2 = oddOutLitP6N2 ∧
    evenOut 6 2 = evenOutLitP6N2 := by
  have h0 := oddGramNodesP6_spec 4
  have h1 := oddGramNodesP6_spec 5
  have h2 := evenGramNodesP6_spec 4
  have h3 := evenGramNodesP6_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N2 : slot 128 (25 * (25 + 1)) (oddOut 6 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 2) = 1 := by
  rw [gramOutP6N2.1, gramOutP6N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `6`, odd sector. -/
def oddOutLitP6N3 : ℕ := precomputed% 10816 0x36fdf6641a9b75b2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP6) (slot (80 * 1260) 7 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `6`, even sector. -/
def evenOutLitP6N3 : ℕ := precomputed% 6400 0x66e31b35e19daebf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP6) (slot (80 * 1257) 7 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N3 : oddOut 6 3 = oddOutLitP6N3 ∧
    evenOut 6 3 = evenOutLitP6N3 := by
  have h0 := oddGramNodesP6_spec 6
  have h1 := oddGramNodesP6_spec 7
  have h2 := evenGramNodesP6_spec 6
  have h3 := evenGramNodesP6_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N3 : slot 128 (25 * (25 + 1)) (oddOut 6 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 3) = 1 := by
  rw [gramOutP6N3.1, gramOutP6N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `6`, odd sector, plus the
bias. -/
def oddSumLitP6B0 : ℕ := precomputed% 20800 0xa767fb0f209223a7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 0 : ℤ) * pairsWide 650 oddOutLitP6N0)
      ((gramNodeWeight 6 1 : ℤ) * pairsWide 650 oddOutLitP6N1))
      ((gramNodeWeight 6 2 : ℤ) * pairsWide 650 oddOutLitP6N2))
      ((gramNodeWeight 6 3 : ℤ) * pairsWide 650 oddOutLitP6N3))
    (zBias 256 650)))

/-- On panel `6`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP6B0 : (oddSumLitP6B0 : ℤ) =
    (gramNodeWeight 6 0 : ℤ) * pairsWide 650 (oddOut 6 0) +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 650 (oddOut 6 1) +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 650 (oddOut 6 2) +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 650 (oddOut 6 3) + zBias 256 650 := by
  rw [gramOutP6N0.1, gramOutP6N1.1, gramOutP6N2.1, gramOutP6N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `6`, even sector, plus the
bias. -/
def evenSumLitP6B0 : ℕ := precomputed% 12160 0x3643b47b29c9b394
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 0 : ℤ) * pairsWide 380 evenOutLitP6N0)
      ((gramNodeWeight 6 1 : ℤ) * pairsWide 380 evenOutLitP6N1))
      ((gramNodeWeight 6 2 : ℤ) * pairsWide 380 evenOutLitP6N2))
      ((gramNodeWeight 6 3 : ℤ) * pairsWide 380 evenOutLitP6N3))
    (zBias 256 380)))

/-- On panel `6`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP6B0 : (evenSumLitP6B0 : ℤ) =
    (gramNodeWeight 6 0 : ℤ) * pairsWide 380 (evenOut 6 0) +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 380 (evenOut 6 1) +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 380 (evenOut 6 2) +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 380 (evenOut 6 3) + zBias 256 380 := by
  rw [gramOutP6N0.2, gramOutP6N1.2, gramOutP6N2.2, gramOutP6N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `6`, odd sector. -/
def oddOutLitP6N4 : ℕ := precomputed% 10816 0x52a8ac336bdba0f9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP6) (slot (80 * 1260) 9 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `6`, even sector. -/
def evenOutLitP6N4 : ℕ := precomputed% 6400 0x17c42f070f2e92d8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP6) (slot (80 * 1257) 9 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N4 : oddOut 6 4 = oddOutLitP6N4 ∧
    evenOut 6 4 = evenOutLitP6N4 := by
  have h0 := oddGramNodesP6_spec 8
  have h1 := oddGramNodesP6_spec 9
  have h2 := evenGramNodesP6_spec 8
  have h3 := evenGramNodesP6_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N4 : slot 128 (25 * (25 + 1)) (oddOut 6 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 4) = 1 := by
  rw [gramOutP6N4.1, gramOutP6N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `6`, odd sector. -/
def oddOutLitP6N5 : ℕ := precomputed% 10816 0x9b405069426d15bc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP6) (slot (80 * 1260) 11 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `6`, even sector. -/
def evenOutLitP6N5 : ℕ := precomputed% 6400 0x42173c660bd5bf5f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP6) (slot (80 * 1257) 11 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N5 : oddOut 6 5 = oddOutLitP6N5 ∧
    evenOut 6 5 = evenOutLitP6N5 := by
  have h0 := oddGramNodesP6_spec 10
  have h1 := oddGramNodesP6_spec 11
  have h2 := evenGramNodesP6_spec 10
  have h3 := evenGramNodesP6_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N5 : slot 128 (25 * (25 + 1)) (oddOut 6 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 5) = 1 := by
  rw [gramOutP6N5.1, gramOutP6N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `6`, odd sector. -/
def oddOutLitP6N6 : ℕ := precomputed% 10816 0xfd50e47b3c19bad7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP6) (slot (80 * 1260) 13 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `6`, even sector. -/
def evenOutLitP6N6 : ℕ := precomputed% 6400 0x836c8a260e9bba3d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP6) (slot (80 * 1257) 13 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N6 : oddOut 6 6 = oddOutLitP6N6 ∧
    evenOut 6 6 = evenOutLitP6N6 := by
  have h0 := oddGramNodesP6_spec 12
  have h1 := oddGramNodesP6_spec 13
  have h2 := evenGramNodesP6_spec 12
  have h3 := evenGramNodesP6_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N6 : slot 128 (25 * (25 + 1)) (oddOut 6 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 6) = 1 := by
  rw [gramOutP6N6.1, gramOutP6N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `6`, odd sector. -/
def oddOutLitP6N7 : ℕ := precomputed% 10816 0x8c12ecd6b9316865
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP6) (slot (80 * 1260) 15 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `6`, even sector. -/
def evenOutLitP6N7 : ℕ := precomputed% 6400 0x08b54523c0ab8632
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP6) (slot (80 * 1257) 15 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N7 : oddOut 6 7 = oddOutLitP6N7 ∧
    evenOut 6 7 = evenOutLitP6N7 := by
  have h0 := oddGramNodesP6_spec 14
  have h1 := oddGramNodesP6_spec 15
  have h2 := evenGramNodesP6_spec 14
  have h3 := evenGramNodesP6_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N7 : slot 128 (25 * (25 + 1)) (oddOut 6 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 7) = 1 := by
  rw [gramOutP6N7.1, gramOutP6N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `6`, odd sector, plus the
bias. -/
def oddSumLitP6B1 : ℕ := precomputed% 20800 0xaf39af5e78530e62
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 4 : ℤ) * pairsWide 650 oddOutLitP6N4)
      ((gramNodeWeight 6 5 : ℤ) * pairsWide 650 oddOutLitP6N5))
      ((gramNodeWeight 6 6 : ℤ) * pairsWide 650 oddOutLitP6N6))
      ((gramNodeWeight 6 7 : ℤ) * pairsWide 650 oddOutLitP6N7))
    (zBias 256 650)))

/-- On panel `6`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP6B1 : (oddSumLitP6B1 : ℤ) =
    (gramNodeWeight 6 4 : ℤ) * pairsWide 650 (oddOut 6 4) +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 650 (oddOut 6 5) +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 650 (oddOut 6 6) +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 650 (oddOut 6 7) + zBias 256 650 := by
  rw [gramOutP6N4.1, gramOutP6N5.1, gramOutP6N6.1, gramOutP6N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `6`, even sector, plus the
bias. -/
def evenSumLitP6B1 : ℕ := precomputed% 12160 0xb2b9b4dc7238241e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 4 : ℤ) * pairsWide 380 evenOutLitP6N4)
      ((gramNodeWeight 6 5 : ℤ) * pairsWide 380 evenOutLitP6N5))
      ((gramNodeWeight 6 6 : ℤ) * pairsWide 380 evenOutLitP6N6))
      ((gramNodeWeight 6 7 : ℤ) * pairsWide 380 evenOutLitP6N7))
    (zBias 256 380)))

/-- On panel `6`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP6B1 : (evenSumLitP6B1 : ℤ) =
    (gramNodeWeight 6 4 : ℤ) * pairsWide 380 (evenOut 6 4) +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 380 (evenOut 6 5) +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 380 (evenOut 6 6) +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 380 (evenOut 6 7) + zBias 256 380 := by
  rw [gramOutP6N4.2, gramOutP6N5.2, gramOutP6N6.2, gramOutP6N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
