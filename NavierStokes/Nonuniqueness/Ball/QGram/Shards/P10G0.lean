/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `10`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `10`, odd sector. -/
def oddOutLitP10N0 : ℕ := precomputed% 10816 0x774d2b0097983ba4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP10) (slot (80 * 1260) 1 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `10`, even sector. -/
def evenOutLitP10N0 : ℕ := precomputed% 6400 0x8645f1fd8f50202f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP10) (slot (80 * 1257) 1 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N0 : oddOut 10 0 = oddOutLitP10N0 ∧
    evenOut 10 0 = evenOutLitP10N0 := by
  have h0 := oddGramNodesP10_spec 0
  have h1 := oddGramNodesP10_spec 1
  have h2 := evenGramNodesP10_spec 0
  have h3 := evenGramNodesP10_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N0 : slot 128 (25 * (25 + 1)) (oddOut 10 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 0) = 1 := by
  rw [gramOutP10N0.1, gramOutP10N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `10`, odd sector. -/
def oddOutLitP10N1 : ℕ := precomputed% 10816 0xa56d9cb830f20a9a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP10) (slot (80 * 1260) 3 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `10`, even sector. -/
def evenOutLitP10N1 : ℕ := precomputed% 6400 0x567201655da8ea20
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP10) (slot (80 * 1257) 3 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N1 : oddOut 10 1 = oddOutLitP10N1 ∧
    evenOut 10 1 = evenOutLitP10N1 := by
  have h0 := oddGramNodesP10_spec 2
  have h1 := oddGramNodesP10_spec 3
  have h2 := evenGramNodesP10_spec 2
  have h3 := evenGramNodesP10_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N1 : slot 128 (25 * (25 + 1)) (oddOut 10 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 1) = 1 := by
  rw [gramOutP10N1.1, gramOutP10N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `10`, odd sector. -/
def oddOutLitP10N2 : ℕ := precomputed% 10816 0xc1f2cb5aa1482a6a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP10) (slot (80 * 1260) 5 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `10`, even sector. -/
def evenOutLitP10N2 : ℕ := precomputed% 6400 0xa725d963847ec6e9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP10) (slot (80 * 1257) 5 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N2 : oddOut 10 2 = oddOutLitP10N2 ∧
    evenOut 10 2 = evenOutLitP10N2 := by
  have h0 := oddGramNodesP10_spec 4
  have h1 := oddGramNodesP10_spec 5
  have h2 := evenGramNodesP10_spec 4
  have h3 := evenGramNodesP10_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N2 : slot 128 (25 * (25 + 1)) (oddOut 10 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 2) = 1 := by
  rw [gramOutP10N2.1, gramOutP10N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `10`, odd sector. -/
def oddOutLitP10N3 : ℕ := precomputed% 10816 0x813a457677126ec9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP10) (slot (80 * 1260) 7 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `10`, even sector. -/
def evenOutLitP10N3 : ℕ := precomputed% 6400 0x019c24db7e5781aa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP10) (slot (80 * 1257) 7 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N3 : oddOut 10 3 = oddOutLitP10N3 ∧
    evenOut 10 3 = evenOutLitP10N3 := by
  have h0 := oddGramNodesP10_spec 6
  have h1 := oddGramNodesP10_spec 7
  have h2 := evenGramNodesP10_spec 6
  have h3 := evenGramNodesP10_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N3 : slot 128 (25 * (25 + 1)) (oddOut 10 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 3) = 1 := by
  rw [gramOutP10N3.1, gramOutP10N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B0 : ℕ := precomputed% 20800 0xcea48ab81dd1b71c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 0 : ℤ) * pairsWide 650 oddOutLitP10N0)
      ((gramNodeWeight 10 1 : ℤ) * pairsWide 650 oddOutLitP10N1))
      ((gramNodeWeight 10 2 : ℤ) * pairsWide 650 oddOutLitP10N2))
      ((gramNodeWeight 10 3 : ℤ) * pairsWide 650 oddOutLitP10N3))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B0 : (oddSumLitP10B0 : ℤ) =
    (gramNodeWeight 10 0 : ℤ) * pairsWide 650 (oddOut 10 0) +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 650 (oddOut 10 1) +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 650 (oddOut 10 2) +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 650 (oddOut 10 3) + zBias 256 650 := by
  rw [gramOutP10N0.1, gramOutP10N1.1, gramOutP10N2.1, gramOutP10N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B0 : ℕ := precomputed% 12160 0x3ca70b47484a9e82
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 0 : ℤ) * pairsWide 380 evenOutLitP10N0)
      ((gramNodeWeight 10 1 : ℤ) * pairsWide 380 evenOutLitP10N1))
      ((gramNodeWeight 10 2 : ℤ) * pairsWide 380 evenOutLitP10N2))
      ((gramNodeWeight 10 3 : ℤ) * pairsWide 380 evenOutLitP10N3))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B0 : (evenSumLitP10B0 : ℤ) =
    (gramNodeWeight 10 0 : ℤ) * pairsWide 380 (evenOut 10 0) +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 380 (evenOut 10 1) +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 380 (evenOut 10 2) +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 380 (evenOut 10 3) + zBias 256 380 := by
  rw [gramOutP10N0.2, gramOutP10N1.2, gramOutP10N2.2, gramOutP10N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `10`, odd sector. -/
def oddOutLitP10N4 : ℕ := precomputed% 10816 0xb05e5d5f35ab0229
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP10) (slot (80 * 1260) 9 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `10`, even sector. -/
def evenOutLitP10N4 : ℕ := precomputed% 6400 0x4038994bb93ee332
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP10) (slot (80 * 1257) 9 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N4 : oddOut 10 4 = oddOutLitP10N4 ∧
    evenOut 10 4 = evenOutLitP10N4 := by
  have h0 := oddGramNodesP10_spec 8
  have h1 := oddGramNodesP10_spec 9
  have h2 := evenGramNodesP10_spec 8
  have h3 := evenGramNodesP10_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N4 : slot 128 (25 * (25 + 1)) (oddOut 10 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 4) = 1 := by
  rw [gramOutP10N4.1, gramOutP10N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `10`, odd sector. -/
def oddOutLitP10N5 : ℕ := precomputed% 10816 0x5b802bf41a6b5bc2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP10) (slot (80 * 1260) 11 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `10`, even sector. -/
def evenOutLitP10N5 : ℕ := precomputed% 6400 0x63626e8f1cb046f3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP10) (slot (80 * 1257) 11 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N5 : oddOut 10 5 = oddOutLitP10N5 ∧
    evenOut 10 5 = evenOutLitP10N5 := by
  have h0 := oddGramNodesP10_spec 10
  have h1 := oddGramNodesP10_spec 11
  have h2 := evenGramNodesP10_spec 10
  have h3 := evenGramNodesP10_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N5 : slot 128 (25 * (25 + 1)) (oddOut 10 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 5) = 1 := by
  rw [gramOutP10N5.1, gramOutP10N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `10`, odd sector. -/
def oddOutLitP10N6 : ℕ := precomputed% 10816 0x2ba2e180491f1405
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP10) (slot (80 * 1260) 13 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `10`, even sector. -/
def evenOutLitP10N6 : ℕ := precomputed% 6400 0xd95e2d35dfacdca1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP10) (slot (80 * 1257) 13 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N6 : oddOut 10 6 = oddOutLitP10N6 ∧
    evenOut 10 6 = evenOutLitP10N6 := by
  have h0 := oddGramNodesP10_spec 12
  have h1 := oddGramNodesP10_spec 13
  have h2 := evenGramNodesP10_spec 12
  have h3 := evenGramNodesP10_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N6 : slot 128 (25 * (25 + 1)) (oddOut 10 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 6) = 1 := by
  rw [gramOutP10N6.1, gramOutP10N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `10`, odd sector. -/
def oddOutLitP10N7 : ℕ := precomputed% 10816 0x75ce96daf97f7f25
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP10) (slot (80 * 1260) 15 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `10`, even sector. -/
def evenOutLitP10N7 : ℕ := precomputed% 6400 0x5302acfac70f55fa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP10) (slot (80 * 1257) 15 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N7 : oddOut 10 7 = oddOutLitP10N7 ∧
    evenOut 10 7 = evenOutLitP10N7 := by
  have h0 := oddGramNodesP10_spec 14
  have h1 := oddGramNodesP10_spec 15
  have h2 := evenGramNodesP10_spec 14
  have h3 := evenGramNodesP10_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N7 : slot 128 (25 * (25 + 1)) (oddOut 10 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 7) = 1 := by
  rw [gramOutP10N7.1, gramOutP10N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B1 : ℕ := precomputed% 20800 0xfc034101bb7f2bc0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 4 : ℤ) * pairsWide 650 oddOutLitP10N4)
      ((gramNodeWeight 10 5 : ℤ) * pairsWide 650 oddOutLitP10N5))
      ((gramNodeWeight 10 6 : ℤ) * pairsWide 650 oddOutLitP10N6))
      ((gramNodeWeight 10 7 : ℤ) * pairsWide 650 oddOutLitP10N7))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B1 : (oddSumLitP10B1 : ℤ) =
    (gramNodeWeight 10 4 : ℤ) * pairsWide 650 (oddOut 10 4) +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 650 (oddOut 10 5) +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 650 (oddOut 10 6) +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 650 (oddOut 10 7) + zBias 256 650 := by
  rw [gramOutP10N4.1, gramOutP10N5.1, gramOutP10N6.1, gramOutP10N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B1 : ℕ := precomputed% 12160 0x4f8a2522f0a3dea5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 4 : ℤ) * pairsWide 380 evenOutLitP10N4)
      ((gramNodeWeight 10 5 : ℤ) * pairsWide 380 evenOutLitP10N5))
      ((gramNodeWeight 10 6 : ℤ) * pairsWide 380 evenOutLitP10N6))
      ((gramNodeWeight 10 7 : ℤ) * pairsWide 380 evenOutLitP10N7))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B1 : (evenSumLitP10B1 : ℤ) =
    (gramNodeWeight 10 4 : ℤ) * pairsWide 380 (evenOut 10 4) +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 380 (evenOut 10 5) +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 380 (evenOut 10 6) +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 380 (evenOut 10 7) + zBias 256 380 := by
  rw [gramOutP10N4.2, gramOutP10N5.2, gramOutP10N6.2, gramOutP10N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
