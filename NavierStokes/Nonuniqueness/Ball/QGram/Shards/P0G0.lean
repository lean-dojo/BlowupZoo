/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `0`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `0`, odd sector. -/
def oddOutLitP0N0 : ℕ := precomputed% 10816 0x696e037301787e4f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP0) (slot (80 * 1260) 1 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `0`, even sector. -/
def evenOutLitP0N0 : ℕ := precomputed% 6400 0xf4a124160c193803
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP0) (slot (80 * 1257) 1 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N0 : oddOut 0 0 = oddOutLitP0N0 ∧
    evenOut 0 0 = evenOutLitP0N0 := by
  have h0 := oddGramNodesP0_spec 0
  have h1 := oddGramNodesP0_spec 1
  have h2 := evenGramNodesP0_spec 0
  have h3 := evenGramNodesP0_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N0 : slot 128 (25 * (25 + 1)) (oddOut 0 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 0) = 1 := by
  rw [gramOutP0N0.1, gramOutP0N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `0`, odd sector. -/
def oddOutLitP0N1 : ℕ := precomputed% 10816 0x0cfbff6cc2aebac6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP0) (slot (80 * 1260) 3 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `0`, even sector. -/
def evenOutLitP0N1 : ℕ := precomputed% 6400 0x676eeff595de5459
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP0) (slot (80 * 1257) 3 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N1 : oddOut 0 1 = oddOutLitP0N1 ∧
    evenOut 0 1 = evenOutLitP0N1 := by
  have h0 := oddGramNodesP0_spec 2
  have h1 := oddGramNodesP0_spec 3
  have h2 := evenGramNodesP0_spec 2
  have h3 := evenGramNodesP0_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N1 : slot 128 (25 * (25 + 1)) (oddOut 0 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 1) = 1 := by
  rw [gramOutP0N1.1, gramOutP0N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `0`, odd sector. -/
def oddOutLitP0N2 : ℕ := precomputed% 10816 0x73d5a9706e0cd120
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP0) (slot (80 * 1260) 5 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `0`, even sector. -/
def evenOutLitP0N2 : ℕ := precomputed% 6400 0xffb13db1ce0d8496
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP0) (slot (80 * 1257) 5 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N2 : oddOut 0 2 = oddOutLitP0N2 ∧
    evenOut 0 2 = evenOutLitP0N2 := by
  have h0 := oddGramNodesP0_spec 4
  have h1 := oddGramNodesP0_spec 5
  have h2 := evenGramNodesP0_spec 4
  have h3 := evenGramNodesP0_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N2 : slot 128 (25 * (25 + 1)) (oddOut 0 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 2) = 1 := by
  rw [gramOutP0N2.1, gramOutP0N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `0`, odd sector. -/
def oddOutLitP0N3 : ℕ := precomputed% 10816 0x715ac8c2640a1f95
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP0) (slot (80 * 1260) 7 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `0`, even sector. -/
def evenOutLitP0N3 : ℕ := precomputed% 6400 0x57ad6a688ae32c5d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP0) (slot (80 * 1257) 7 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N3 : oddOut 0 3 = oddOutLitP0N3 ∧
    evenOut 0 3 = evenOutLitP0N3 := by
  have h0 := oddGramNodesP0_spec 6
  have h1 := oddGramNodesP0_spec 7
  have h2 := evenGramNodesP0_spec 6
  have h3 := evenGramNodesP0_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N3 : slot 128 (25 * (25 + 1)) (oddOut 0 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 3) = 1 := by
  rw [gramOutP0N3.1, gramOutP0N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B0 : ℕ := precomputed% 20800 0x8d6138ee84a28cee
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 0 : ℤ) * pairsWide 650 oddOutLitP0N0)
      ((gramNodeWeight 0 1 : ℤ) * pairsWide 650 oddOutLitP0N1))
      ((gramNodeWeight 0 2 : ℤ) * pairsWide 650 oddOutLitP0N2))
      ((gramNodeWeight 0 3 : ℤ) * pairsWide 650 oddOutLitP0N3))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B0 : (oddSumLitP0B0 : ℤ) =
    (gramNodeWeight 0 0 : ℤ) * pairsWide 650 (oddOut 0 0) +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 650 (oddOut 0 1) +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 650 (oddOut 0 2) +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 650 (oddOut 0 3) + zBias 256 650 := by
  rw [gramOutP0N0.1, gramOutP0N1.1, gramOutP0N2.1, gramOutP0N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B0 : ℕ := precomputed% 12160 0x14f9c6f453d5ff54
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 0 : ℤ) * pairsWide 380 evenOutLitP0N0)
      ((gramNodeWeight 0 1 : ℤ) * pairsWide 380 evenOutLitP0N1))
      ((gramNodeWeight 0 2 : ℤ) * pairsWide 380 evenOutLitP0N2))
      ((gramNodeWeight 0 3 : ℤ) * pairsWide 380 evenOutLitP0N3))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B0 : (evenSumLitP0B0 : ℤ) =
    (gramNodeWeight 0 0 : ℤ) * pairsWide 380 (evenOut 0 0) +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 380 (evenOut 0 1) +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 380 (evenOut 0 2) +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 380 (evenOut 0 3) + zBias 256 380 := by
  rw [gramOutP0N0.2, gramOutP0N1.2, gramOutP0N2.2, gramOutP0N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `0`, odd sector. -/
def oddOutLitP0N4 : ℕ := precomputed% 10816 0xc8fddab9fcf7e5ef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP0) (slot (80 * 1260) 9 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `0`, even sector. -/
def evenOutLitP0N4 : ℕ := precomputed% 6400 0x63955b077828a6e5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP0) (slot (80 * 1257) 9 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N4 : oddOut 0 4 = oddOutLitP0N4 ∧
    evenOut 0 4 = evenOutLitP0N4 := by
  have h0 := oddGramNodesP0_spec 8
  have h1 := oddGramNodesP0_spec 9
  have h2 := evenGramNodesP0_spec 8
  have h3 := evenGramNodesP0_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N4 : slot 128 (25 * (25 + 1)) (oddOut 0 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 4) = 1 := by
  rw [gramOutP0N4.1, gramOutP0N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `0`, odd sector. -/
def oddOutLitP0N5 : ℕ := precomputed% 10816 0x50e8d479803bc151
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP0) (slot (80 * 1260) 11 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `0`, even sector. -/
def evenOutLitP0N5 : ℕ := precomputed% 6400 0x9d35b8214583260f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP0) (slot (80 * 1257) 11 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N5 : oddOut 0 5 = oddOutLitP0N5 ∧
    evenOut 0 5 = evenOutLitP0N5 := by
  have h0 := oddGramNodesP0_spec 10
  have h1 := oddGramNodesP0_spec 11
  have h2 := evenGramNodesP0_spec 10
  have h3 := evenGramNodesP0_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N5 : slot 128 (25 * (25 + 1)) (oddOut 0 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 5) = 1 := by
  rw [gramOutP0N5.1, gramOutP0N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `0`, odd sector. -/
def oddOutLitP0N6 : ℕ := precomputed% 10816 0xbc87781266e80aec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP0) (slot (80 * 1260) 13 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `0`, even sector. -/
def evenOutLitP0N6 : ℕ := precomputed% 6400 0xff338436a2ba3856
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP0) (slot (80 * 1257) 13 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N6 : oddOut 0 6 = oddOutLitP0N6 ∧
    evenOut 0 6 = evenOutLitP0N6 := by
  have h0 := oddGramNodesP0_spec 12
  have h1 := oddGramNodesP0_spec 13
  have h2 := evenGramNodesP0_spec 12
  have h3 := evenGramNodesP0_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N6 : slot 128 (25 * (25 + 1)) (oddOut 0 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 6) = 1 := by
  rw [gramOutP0N6.1, gramOutP0N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `0`, odd sector. -/
def oddOutLitP0N7 : ℕ := precomputed% 10816 0x74452d5e72a608d4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP0) (slot (80 * 1260) 15 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `0`, even sector. -/
def evenOutLitP0N7 : ℕ := precomputed% 6400 0x9d6ca2c1b28ea2ca
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP0) (slot (80 * 1257) 15 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N7 : oddOut 0 7 = oddOutLitP0N7 ∧
    evenOut 0 7 = evenOutLitP0N7 := by
  have h0 := oddGramNodesP0_spec 14
  have h1 := oddGramNodesP0_spec 15
  have h2 := evenGramNodesP0_spec 14
  have h3 := evenGramNodesP0_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N7 : slot 128 (25 * (25 + 1)) (oddOut 0 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 7) = 1 := by
  rw [gramOutP0N7.1, gramOutP0N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B1 : ℕ := precomputed% 20800 0x3dfe5539fccdfbc8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 4 : ℤ) * pairsWide 650 oddOutLitP0N4)
      ((gramNodeWeight 0 5 : ℤ) * pairsWide 650 oddOutLitP0N5))
      ((gramNodeWeight 0 6 : ℤ) * pairsWide 650 oddOutLitP0N6))
      ((gramNodeWeight 0 7 : ℤ) * pairsWide 650 oddOutLitP0N7))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B1 : (oddSumLitP0B1 : ℤ) =
    (gramNodeWeight 0 4 : ℤ) * pairsWide 650 (oddOut 0 4) +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 650 (oddOut 0 5) +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 650 (oddOut 0 6) +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 650 (oddOut 0 7) + zBias 256 650 := by
  rw [gramOutP0N4.1, gramOutP0N5.1, gramOutP0N6.1, gramOutP0N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B1 : ℕ := precomputed% 12160 0xaeb84c2633ffbff0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 4 : ℤ) * pairsWide 380 evenOutLitP0N4)
      ((gramNodeWeight 0 5 : ℤ) * pairsWide 380 evenOutLitP0N5))
      ((gramNodeWeight 0 6 : ℤ) * pairsWide 380 evenOutLitP0N6))
      ((gramNodeWeight 0 7 : ℤ) * pairsWide 380 evenOutLitP0N7))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B1 : (evenSumLitP0B1 : ℤ) =
    (gramNodeWeight 0 4 : ℤ) * pairsWide 380 (evenOut 0 4) +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 380 (evenOut 0 5) +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 380 (evenOut 0 6) +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 380 (evenOut 0 7) + zBias 256 380 := by
  rw [gramOutP0N4.2, gramOutP0N5.2, gramOutP0N6.2, gramOutP0N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
