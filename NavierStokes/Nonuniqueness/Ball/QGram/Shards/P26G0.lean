/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `26`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `26`, odd sector. -/
def oddOutLitP26N0 : ℕ := precomputed% 10816 0xd8f096591c9d354f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP26) (slot (80 * 1260) 1 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `26`, even sector. -/
def evenOutLitP26N0 : ℕ := precomputed% 6400 0x0ecea796a428135a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP26) (slot (80 * 1257) 1 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N0 : oddOut 26 0 = oddOutLitP26N0 ∧
    evenOut 26 0 = evenOutLitP26N0 := by
  have h0 := oddGramNodesP26_spec 0
  have h1 := oddGramNodesP26_spec 1
  have h2 := evenGramNodesP26_spec 0
  have h3 := evenGramNodesP26_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N0 : slot 128 (25 * (25 + 1)) (oddOut 26 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 0) = 1 := by
  rw [gramOutP26N0.1, gramOutP26N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `26`, odd sector. -/
def oddOutLitP26N1 : ℕ := precomputed% 10816 0xe94eb6dfe702c760
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP26) (slot (80 * 1260) 3 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `26`, even sector. -/
def evenOutLitP26N1 : ℕ := precomputed% 6400 0x174465bd80117df7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP26) (slot (80 * 1257) 3 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N1 : oddOut 26 1 = oddOutLitP26N1 ∧
    evenOut 26 1 = evenOutLitP26N1 := by
  have h0 := oddGramNodesP26_spec 2
  have h1 := oddGramNodesP26_spec 3
  have h2 := evenGramNodesP26_spec 2
  have h3 := evenGramNodesP26_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N1 : slot 128 (25 * (25 + 1)) (oddOut 26 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 1) = 1 := by
  rw [gramOutP26N1.1, gramOutP26N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `26`, odd sector. -/
def oddOutLitP26N2 : ℕ := precomputed% 10816 0x1dc58737c5f5191a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP26) (slot (80 * 1260) 5 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `26`, even sector. -/
def evenOutLitP26N2 : ℕ := precomputed% 6400 0x23fbb4c3ecca5ce7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP26) (slot (80 * 1257) 5 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N2 : oddOut 26 2 = oddOutLitP26N2 ∧
    evenOut 26 2 = evenOutLitP26N2 := by
  have h0 := oddGramNodesP26_spec 4
  have h1 := oddGramNodesP26_spec 5
  have h2 := evenGramNodesP26_spec 4
  have h3 := evenGramNodesP26_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N2 : slot 128 (25 * (25 + 1)) (oddOut 26 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 2) = 1 := by
  rw [gramOutP26N2.1, gramOutP26N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `26`, odd sector. -/
def oddOutLitP26N3 : ℕ := precomputed% 10816 0xc739d4270d7e05d9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP26) (slot (80 * 1260) 7 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `26`, even sector. -/
def evenOutLitP26N3 : ℕ := precomputed% 6400 0xd058c075f20fc79f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP26) (slot (80 * 1257) 7 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N3 : oddOut 26 3 = oddOutLitP26N3 ∧
    evenOut 26 3 = evenOutLitP26N3 := by
  have h0 := oddGramNodesP26_spec 6
  have h1 := oddGramNodesP26_spec 7
  have h2 := evenGramNodesP26_spec 6
  have h3 := evenGramNodesP26_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N3 : slot 128 (25 * (25 + 1)) (oddOut 26 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 3) = 1 := by
  rw [gramOutP26N3.1, gramOutP26N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `26`, odd sector, plus the
bias. -/
def oddSumLitP26B0 : ℕ := precomputed% 20800 0x23698d3ff4d205be
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 0 : ℤ) * pairsWide 650 oddOutLitP26N0)
      ((gramNodeWeight 26 1 : ℤ) * pairsWide 650 oddOutLitP26N1))
      ((gramNodeWeight 26 2 : ℤ) * pairsWide 650 oddOutLitP26N2))
      ((gramNodeWeight 26 3 : ℤ) * pairsWide 650 oddOutLitP26N3))
    (zBias 256 650)))

/-- On panel `26`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP26B0 : (oddSumLitP26B0 : ℤ) =
    (gramNodeWeight 26 0 : ℤ) * pairsWide 650 (oddOut 26 0) +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 650 (oddOut 26 1) +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 650 (oddOut 26 2) +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 650 (oddOut 26 3) + zBias 256 650 := by
  rw [gramOutP26N0.1, gramOutP26N1.1, gramOutP26N2.1, gramOutP26N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `26`, even sector, plus the
bias. -/
def evenSumLitP26B0 : ℕ := precomputed% 12160 0xa340d2d672d289d0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 0 : ℤ) * pairsWide 380 evenOutLitP26N0)
      ((gramNodeWeight 26 1 : ℤ) * pairsWide 380 evenOutLitP26N1))
      ((gramNodeWeight 26 2 : ℤ) * pairsWide 380 evenOutLitP26N2))
      ((gramNodeWeight 26 3 : ℤ) * pairsWide 380 evenOutLitP26N3))
    (zBias 256 380)))

/-- On panel `26`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP26B0 : (evenSumLitP26B0 : ℤ) =
    (gramNodeWeight 26 0 : ℤ) * pairsWide 380 (evenOut 26 0) +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 380 (evenOut 26 1) +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 380 (evenOut 26 2) +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 380 (evenOut 26 3) + zBias 256 380 := by
  rw [gramOutP26N0.2, gramOutP26N1.2, gramOutP26N2.2, gramOutP26N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `26`, odd sector. -/
def oddOutLitP26N4 : ℕ := precomputed% 10816 0xfb9c777bcf9834d2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP26) (slot (80 * 1260) 9 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `26`, even sector. -/
def evenOutLitP26N4 : ℕ := precomputed% 6400 0x568d9aa94748923e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP26) (slot (80 * 1257) 9 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N4 : oddOut 26 4 = oddOutLitP26N4 ∧
    evenOut 26 4 = evenOutLitP26N4 := by
  have h0 := oddGramNodesP26_spec 8
  have h1 := oddGramNodesP26_spec 9
  have h2 := evenGramNodesP26_spec 8
  have h3 := evenGramNodesP26_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N4 : slot 128 (25 * (25 + 1)) (oddOut 26 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 4) = 1 := by
  rw [gramOutP26N4.1, gramOutP26N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `26`, odd sector. -/
def oddOutLitP26N5 : ℕ := precomputed% 10816 0xaefae7d9fe81d599
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP26) (slot (80 * 1260) 11 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `26`, even sector. -/
def evenOutLitP26N5 : ℕ := precomputed% 6400 0x4aee84903992b6fe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP26) (slot (80 * 1257) 11 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N5 : oddOut 26 5 = oddOutLitP26N5 ∧
    evenOut 26 5 = evenOutLitP26N5 := by
  have h0 := oddGramNodesP26_spec 10
  have h1 := oddGramNodesP26_spec 11
  have h2 := evenGramNodesP26_spec 10
  have h3 := evenGramNodesP26_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N5 : slot 128 (25 * (25 + 1)) (oddOut 26 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 5) = 1 := by
  rw [gramOutP26N5.1, gramOutP26N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `26`, odd sector. -/
def oddOutLitP26N6 : ℕ := precomputed% 10816 0x00c210715f7cced9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP26) (slot (80 * 1260) 13 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `26`, even sector. -/
def evenOutLitP26N6 : ℕ := precomputed% 6400 0xb3aad9f7e1d4ecfb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP26) (slot (80 * 1257) 13 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N6 : oddOut 26 6 = oddOutLitP26N6 ∧
    evenOut 26 6 = evenOutLitP26N6 := by
  have h0 := oddGramNodesP26_spec 12
  have h1 := oddGramNodesP26_spec 13
  have h2 := evenGramNodesP26_spec 12
  have h3 := evenGramNodesP26_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N6 : slot 128 (25 * (25 + 1)) (oddOut 26 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 6) = 1 := by
  rw [gramOutP26N6.1, gramOutP26N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `26`, odd sector. -/
def oddOutLitP26N7 : ℕ := precomputed% 10816 0x56cb6647aeab55d8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP26) (slot (80 * 1260) 15 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `26`, even sector. -/
def evenOutLitP26N7 : ℕ := precomputed% 6400 0x0e20c6ac63ec968e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP26) (slot (80 * 1257) 15 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N7 : oddOut 26 7 = oddOutLitP26N7 ∧
    evenOut 26 7 = evenOutLitP26N7 := by
  have h0 := oddGramNodesP26_spec 14
  have h1 := oddGramNodesP26_spec 15
  have h2 := evenGramNodesP26_spec 14
  have h3 := evenGramNodesP26_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N7 : slot 128 (25 * (25 + 1)) (oddOut 26 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 7) = 1 := by
  rw [gramOutP26N7.1, gramOutP26N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `26`, odd sector, plus the
bias. -/
def oddSumLitP26B1 : ℕ := precomputed% 20800 0xeab488bff4b2c239
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 4 : ℤ) * pairsWide 650 oddOutLitP26N4)
      ((gramNodeWeight 26 5 : ℤ) * pairsWide 650 oddOutLitP26N5))
      ((gramNodeWeight 26 6 : ℤ) * pairsWide 650 oddOutLitP26N6))
      ((gramNodeWeight 26 7 : ℤ) * pairsWide 650 oddOutLitP26N7))
    (zBias 256 650)))

/-- On panel `26`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP26B1 : (oddSumLitP26B1 : ℤ) =
    (gramNodeWeight 26 4 : ℤ) * pairsWide 650 (oddOut 26 4) +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 650 (oddOut 26 5) +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 650 (oddOut 26 6) +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 650 (oddOut 26 7) + zBias 256 650 := by
  rw [gramOutP26N4.1, gramOutP26N5.1, gramOutP26N6.1, gramOutP26N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `26`, even sector, plus the
bias. -/
def evenSumLitP26B1 : ℕ := precomputed% 12160 0xee3475438204c3e2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 4 : ℤ) * pairsWide 380 evenOutLitP26N4)
      ((gramNodeWeight 26 5 : ℤ) * pairsWide 380 evenOutLitP26N5))
      ((gramNodeWeight 26 6 : ℤ) * pairsWide 380 evenOutLitP26N6))
      ((gramNodeWeight 26 7 : ℤ) * pairsWide 380 evenOutLitP26N7))
    (zBias 256 380)))

/-- On panel `26`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP26B1 : (evenSumLitP26B1 : ℤ) =
    (gramNodeWeight 26 4 : ℤ) * pairsWide 380 (evenOut 26 4) +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 380 (evenOut 26 5) +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 380 (evenOut 26 6) +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 380 (evenOut 26 7) + zBias 256 380 := by
  rw [gramOutP26N4.2, gramOutP26N5.2, gramOutP26N6.2, gramOutP26N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
