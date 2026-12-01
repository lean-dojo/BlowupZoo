/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `27`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `27`, odd sector. -/
def oddOutLitP27N0 : ℕ := precomputed% 10816 0xb08a1ca56051c8c5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP27) (slot (80 * 1260) 1 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `27`, even sector. -/
def evenOutLitP27N0 : ℕ := precomputed% 6400 0x02c6f1997e66a8df
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP27) (slot (80 * 1257) 1 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N0 : oddOut 27 0 = oddOutLitP27N0 ∧
    evenOut 27 0 = evenOutLitP27N0 := by
  have h0 := oddGramNodesP27_spec 0
  have h1 := oddGramNodesP27_spec 1
  have h2 := evenGramNodesP27_spec 0
  have h3 := evenGramNodesP27_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N0 : slot 128 (25 * (25 + 1)) (oddOut 27 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 0) = 1 := by
  rw [gramOutP27N0.1, gramOutP27N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `27`, odd sector. -/
def oddOutLitP27N1 : ℕ := precomputed% 10816 0x54fd4ba571a502d0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP27) (slot (80 * 1260) 3 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `27`, even sector. -/
def evenOutLitP27N1 : ℕ := precomputed% 6400 0x496020f6cfe16c22
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP27) (slot (80 * 1257) 3 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N1 : oddOut 27 1 = oddOutLitP27N1 ∧
    evenOut 27 1 = evenOutLitP27N1 := by
  have h0 := oddGramNodesP27_spec 2
  have h1 := oddGramNodesP27_spec 3
  have h2 := evenGramNodesP27_spec 2
  have h3 := evenGramNodesP27_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N1 : slot 128 (25 * (25 + 1)) (oddOut 27 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 1) = 1 := by
  rw [gramOutP27N1.1, gramOutP27N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `27`, odd sector. -/
def oddOutLitP27N2 : ℕ := precomputed% 10816 0xf64cfaa6f965b368
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP27) (slot (80 * 1260) 5 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `27`, even sector. -/
def evenOutLitP27N2 : ℕ := precomputed% 6400 0xc2fb9a28babcf9f1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP27) (slot (80 * 1257) 5 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N2 : oddOut 27 2 = oddOutLitP27N2 ∧
    evenOut 27 2 = evenOutLitP27N2 := by
  have h0 := oddGramNodesP27_spec 4
  have h1 := oddGramNodesP27_spec 5
  have h2 := evenGramNodesP27_spec 4
  have h3 := evenGramNodesP27_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N2 : slot 128 (25 * (25 + 1)) (oddOut 27 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 2) = 1 := by
  rw [gramOutP27N2.1, gramOutP27N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `27`, odd sector. -/
def oddOutLitP27N3 : ℕ := precomputed% 10816 0xf61782e86919d9d5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP27) (slot (80 * 1260) 7 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `27`, even sector. -/
def evenOutLitP27N3 : ℕ := precomputed% 6400 0xf175c52685adcd0f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP27) (slot (80 * 1257) 7 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N3 : oddOut 27 3 = oddOutLitP27N3 ∧
    evenOut 27 3 = evenOutLitP27N3 := by
  have h0 := oddGramNodesP27_spec 6
  have h1 := oddGramNodesP27_spec 7
  have h2 := evenGramNodesP27_spec 6
  have h3 := evenGramNodesP27_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N3 : slot 128 (25 * (25 + 1)) (oddOut 27 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 3) = 1 := by
  rw [gramOutP27N3.1, gramOutP27N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `27`, odd sector, plus the
bias. -/
def oddSumLitP27B0 : ℕ := precomputed% 20800 0xc0931dab6564b5af
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 0 : ℤ) * pairsWide 650 oddOutLitP27N0)
      ((gramNodeWeight 27 1 : ℤ) * pairsWide 650 oddOutLitP27N1))
      ((gramNodeWeight 27 2 : ℤ) * pairsWide 650 oddOutLitP27N2))
      ((gramNodeWeight 27 3 : ℤ) * pairsWide 650 oddOutLitP27N3))
    (zBias 256 650)))

/-- On panel `27`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP27B0 : (oddSumLitP27B0 : ℤ) =
    (gramNodeWeight 27 0 : ℤ) * pairsWide 650 (oddOut 27 0) +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 650 (oddOut 27 1) +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 650 (oddOut 27 2) +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 650 (oddOut 27 3) + zBias 256 650 := by
  rw [gramOutP27N0.1, gramOutP27N1.1, gramOutP27N2.1, gramOutP27N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `27`, even sector, plus the
bias. -/
def evenSumLitP27B0 : ℕ := precomputed% 12160 0x8182e4a8b6bd2feb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 0 : ℤ) * pairsWide 380 evenOutLitP27N0)
      ((gramNodeWeight 27 1 : ℤ) * pairsWide 380 evenOutLitP27N1))
      ((gramNodeWeight 27 2 : ℤ) * pairsWide 380 evenOutLitP27N2))
      ((gramNodeWeight 27 3 : ℤ) * pairsWide 380 evenOutLitP27N3))
    (zBias 256 380)))

/-- On panel `27`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP27B0 : (evenSumLitP27B0 : ℤ) =
    (gramNodeWeight 27 0 : ℤ) * pairsWide 380 (evenOut 27 0) +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 380 (evenOut 27 1) +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 380 (evenOut 27 2) +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 380 (evenOut 27 3) + zBias 256 380 := by
  rw [gramOutP27N0.2, gramOutP27N1.2, gramOutP27N2.2, gramOutP27N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `27`, odd sector. -/
def oddOutLitP27N4 : ℕ := precomputed% 10816 0xa88df45be578e648
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP27) (slot (80 * 1260) 9 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `27`, even sector. -/
def evenOutLitP27N4 : ℕ := precomputed% 6400 0x0a12ba9d01eb0490
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP27) (slot (80 * 1257) 9 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N4 : oddOut 27 4 = oddOutLitP27N4 ∧
    evenOut 27 4 = evenOutLitP27N4 := by
  have h0 := oddGramNodesP27_spec 8
  have h1 := oddGramNodesP27_spec 9
  have h2 := evenGramNodesP27_spec 8
  have h3 := evenGramNodesP27_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N4 : slot 128 (25 * (25 + 1)) (oddOut 27 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 4) = 1 := by
  rw [gramOutP27N4.1, gramOutP27N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `27`, odd sector. -/
def oddOutLitP27N5 : ℕ := precomputed% 10816 0xf9349b1143107bef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP27) (slot (80 * 1260) 11 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `27`, even sector. -/
def evenOutLitP27N5 : ℕ := precomputed% 6400 0xc0b7a60390d38766
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP27) (slot (80 * 1257) 11 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N5 : oddOut 27 5 = oddOutLitP27N5 ∧
    evenOut 27 5 = evenOutLitP27N5 := by
  have h0 := oddGramNodesP27_spec 10
  have h1 := oddGramNodesP27_spec 11
  have h2 := evenGramNodesP27_spec 10
  have h3 := evenGramNodesP27_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N5 : slot 128 (25 * (25 + 1)) (oddOut 27 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 5) = 1 := by
  rw [gramOutP27N5.1, gramOutP27N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `27`, odd sector. -/
def oddOutLitP27N6 : ℕ := precomputed% 10816 0x3b5963b8f2b02aca
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP27) (slot (80 * 1260) 13 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `27`, even sector. -/
def evenOutLitP27N6 : ℕ := precomputed% 6400 0x7f3a95b9d9385081
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP27) (slot (80 * 1257) 13 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N6 : oddOut 27 6 = oddOutLitP27N6 ∧
    evenOut 27 6 = evenOutLitP27N6 := by
  have h0 := oddGramNodesP27_spec 12
  have h1 := oddGramNodesP27_spec 13
  have h2 := evenGramNodesP27_spec 12
  have h3 := evenGramNodesP27_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N6 : slot 128 (25 * (25 + 1)) (oddOut 27 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 6) = 1 := by
  rw [gramOutP27N6.1, gramOutP27N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `27`, odd sector. -/
def oddOutLitP27N7 : ℕ := precomputed% 10816 0xa1b5d44fa3e3c865
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP27) (slot (80 * 1260) 15 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `27`, even sector. -/
def evenOutLitP27N7 : ℕ := precomputed% 6400 0xe05caddb1da13fa2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP27) (slot (80 * 1257) 15 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N7 : oddOut 27 7 = oddOutLitP27N7 ∧
    evenOut 27 7 = evenOutLitP27N7 := by
  have h0 := oddGramNodesP27_spec 14
  have h1 := oddGramNodesP27_spec 15
  have h2 := evenGramNodesP27_spec 14
  have h3 := evenGramNodesP27_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N7 : slot 128 (25 * (25 + 1)) (oddOut 27 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 7) = 1 := by
  rw [gramOutP27N7.1, gramOutP27N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `27`, odd sector, plus the
bias. -/
def oddSumLitP27B1 : ℕ := precomputed% 20800 0xbd7e41ad20655142
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 4 : ℤ) * pairsWide 650 oddOutLitP27N4)
      ((gramNodeWeight 27 5 : ℤ) * pairsWide 650 oddOutLitP27N5))
      ((gramNodeWeight 27 6 : ℤ) * pairsWide 650 oddOutLitP27N6))
      ((gramNodeWeight 27 7 : ℤ) * pairsWide 650 oddOutLitP27N7))
    (zBias 256 650)))

/-- On panel `27`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP27B1 : (oddSumLitP27B1 : ℤ) =
    (gramNodeWeight 27 4 : ℤ) * pairsWide 650 (oddOut 27 4) +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 650 (oddOut 27 5) +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 650 (oddOut 27 6) +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 650 (oddOut 27 7) + zBias 256 650 := by
  rw [gramOutP27N4.1, gramOutP27N5.1, gramOutP27N6.1, gramOutP27N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `27`, even sector, plus the
bias. -/
def evenSumLitP27B1 : ℕ := precomputed% 12160 0x5f4e17c6df637c6a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 4 : ℤ) * pairsWide 380 evenOutLitP27N4)
      ((gramNodeWeight 27 5 : ℤ) * pairsWide 380 evenOutLitP27N5))
      ((gramNodeWeight 27 6 : ℤ) * pairsWide 380 evenOutLitP27N6))
      ((gramNodeWeight 27 7 : ℤ) * pairsWide 380 evenOutLitP27N7))
    (zBias 256 380)))

/-- On panel `27`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP27B1 : (evenSumLitP27B1 : ℤ) =
    (gramNodeWeight 27 4 : ℤ) * pairsWide 380 (evenOut 27 4) +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 380 (evenOut 27 5) +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 380 (evenOut 27 6) +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 380 (evenOut 27 7) + zBias 256 380 := by
  rw [gramOutP27N4.2, gramOutP27N5.2, gramOutP27N6.2, gramOutP27N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
