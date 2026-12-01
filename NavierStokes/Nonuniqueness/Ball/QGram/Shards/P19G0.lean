/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `19`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `19`, odd sector. -/
def oddOutLitP19N0 : ℕ := precomputed% 10816 0x6bf9635693f82ddb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP19) (slot (80 * 1260) 1 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `19`, even sector. -/
def evenOutLitP19N0 : ℕ := precomputed% 6400 0x1820cf8b70c70f19
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP19) (slot (80 * 1257) 1 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N0 : oddOut 19 0 = oddOutLitP19N0 ∧
    evenOut 19 0 = evenOutLitP19N0 := by
  have h0 := oddGramNodesP19_spec 0
  have h1 := oddGramNodesP19_spec 1
  have h2 := evenGramNodesP19_spec 0
  have h3 := evenGramNodesP19_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N0 : slot 128 (25 * (25 + 1)) (oddOut 19 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 0) = 1 := by
  rw [gramOutP19N0.1, gramOutP19N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `19`, odd sector. -/
def oddOutLitP19N1 : ℕ := precomputed% 10816 0xa4470a2c1bfea619
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP19) (slot (80 * 1260) 3 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `19`, even sector. -/
def evenOutLitP19N1 : ℕ := precomputed% 6400 0x0279f52479779ce7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP19) (slot (80 * 1257) 3 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N1 : oddOut 19 1 = oddOutLitP19N1 ∧
    evenOut 19 1 = evenOutLitP19N1 := by
  have h0 := oddGramNodesP19_spec 2
  have h1 := oddGramNodesP19_spec 3
  have h2 := evenGramNodesP19_spec 2
  have h3 := evenGramNodesP19_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N1 : slot 128 (25 * (25 + 1)) (oddOut 19 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 1) = 1 := by
  rw [gramOutP19N1.1, gramOutP19N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `19`, odd sector. -/
def oddOutLitP19N2 : ℕ := precomputed% 10816 0x32b3a136958f5740
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP19) (slot (80 * 1260) 5 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `19`, even sector. -/
def evenOutLitP19N2 : ℕ := precomputed% 6400 0x999402f4cc4802c4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP19) (slot (80 * 1257) 5 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N2 : oddOut 19 2 = oddOutLitP19N2 ∧
    evenOut 19 2 = evenOutLitP19N2 := by
  have h0 := oddGramNodesP19_spec 4
  have h1 := oddGramNodesP19_spec 5
  have h2 := evenGramNodesP19_spec 4
  have h3 := evenGramNodesP19_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N2 : slot 128 (25 * (25 + 1)) (oddOut 19 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 2) = 1 := by
  rw [gramOutP19N2.1, gramOutP19N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `19`, odd sector. -/
def oddOutLitP19N3 : ℕ := precomputed% 10816 0xddd7cde595481980
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP19) (slot (80 * 1260) 7 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `19`, even sector. -/
def evenOutLitP19N3 : ℕ := precomputed% 6400 0x6e114890a30b486f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP19) (slot (80 * 1257) 7 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N3 : oddOut 19 3 = oddOutLitP19N3 ∧
    evenOut 19 3 = evenOutLitP19N3 := by
  have h0 := oddGramNodesP19_spec 6
  have h1 := oddGramNodesP19_spec 7
  have h2 := evenGramNodesP19_spec 6
  have h3 := evenGramNodesP19_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N3 : slot 128 (25 * (25 + 1)) (oddOut 19 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 3) = 1 := by
  rw [gramOutP19N3.1, gramOutP19N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B0 : ℕ := precomputed% 20800 0x07cc98cec6a1d74e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 0 : ℤ) * pairsWide 650 oddOutLitP19N0)
      ((gramNodeWeight 19 1 : ℤ) * pairsWide 650 oddOutLitP19N1))
      ((gramNodeWeight 19 2 : ℤ) * pairsWide 650 oddOutLitP19N2))
      ((gramNodeWeight 19 3 : ℤ) * pairsWide 650 oddOutLitP19N3))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B0 : (oddSumLitP19B0 : ℤ) =
    (gramNodeWeight 19 0 : ℤ) * pairsWide 650 (oddOut 19 0) +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 650 (oddOut 19 1) +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 650 (oddOut 19 2) +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 650 (oddOut 19 3) + zBias 256 650 := by
  rw [gramOutP19N0.1, gramOutP19N1.1, gramOutP19N2.1, gramOutP19N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B0 : ℕ := precomputed% 12160 0x4b2dc2de1bc3cbc2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 0 : ℤ) * pairsWide 380 evenOutLitP19N0)
      ((gramNodeWeight 19 1 : ℤ) * pairsWide 380 evenOutLitP19N1))
      ((gramNodeWeight 19 2 : ℤ) * pairsWide 380 evenOutLitP19N2))
      ((gramNodeWeight 19 3 : ℤ) * pairsWide 380 evenOutLitP19N3))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B0 : (evenSumLitP19B0 : ℤ) =
    (gramNodeWeight 19 0 : ℤ) * pairsWide 380 (evenOut 19 0) +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 380 (evenOut 19 1) +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 380 (evenOut 19 2) +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 380 (evenOut 19 3) + zBias 256 380 := by
  rw [gramOutP19N0.2, gramOutP19N1.2, gramOutP19N2.2, gramOutP19N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `19`, odd sector. -/
def oddOutLitP19N4 : ℕ := precomputed% 10816 0xebedb259277231f2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP19) (slot (80 * 1260) 9 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `19`, even sector. -/
def evenOutLitP19N4 : ℕ := precomputed% 6400 0x35402db69b693f47
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP19) (slot (80 * 1257) 9 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N4 : oddOut 19 4 = oddOutLitP19N4 ∧
    evenOut 19 4 = evenOutLitP19N4 := by
  have h0 := oddGramNodesP19_spec 8
  have h1 := oddGramNodesP19_spec 9
  have h2 := evenGramNodesP19_spec 8
  have h3 := evenGramNodesP19_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N4 : slot 128 (25 * (25 + 1)) (oddOut 19 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 4) = 1 := by
  rw [gramOutP19N4.1, gramOutP19N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `19`, odd sector. -/
def oddOutLitP19N5 : ℕ := precomputed% 10816 0x4f876492012ef7ca
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP19) (slot (80 * 1260) 11 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `19`, even sector. -/
def evenOutLitP19N5 : ℕ := precomputed% 6400 0x97effe943983ec5c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP19) (slot (80 * 1257) 11 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N5 : oddOut 19 5 = oddOutLitP19N5 ∧
    evenOut 19 5 = evenOutLitP19N5 := by
  have h0 := oddGramNodesP19_spec 10
  have h1 := oddGramNodesP19_spec 11
  have h2 := evenGramNodesP19_spec 10
  have h3 := evenGramNodesP19_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N5 : slot 128 (25 * (25 + 1)) (oddOut 19 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 5) = 1 := by
  rw [gramOutP19N5.1, gramOutP19N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `19`, odd sector. -/
def oddOutLitP19N6 : ℕ := precomputed% 10816 0xc0bbaac095f5f55f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP19) (slot (80 * 1260) 13 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `19`, even sector. -/
def evenOutLitP19N6 : ℕ := precomputed% 6400 0x7018b8f8efdc64f0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP19) (slot (80 * 1257) 13 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N6 : oddOut 19 6 = oddOutLitP19N6 ∧
    evenOut 19 6 = evenOutLitP19N6 := by
  have h0 := oddGramNodesP19_spec 12
  have h1 := oddGramNodesP19_spec 13
  have h2 := evenGramNodesP19_spec 12
  have h3 := evenGramNodesP19_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N6 : slot 128 (25 * (25 + 1)) (oddOut 19 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 6) = 1 := by
  rw [gramOutP19N6.1, gramOutP19N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `19`, odd sector. -/
def oddOutLitP19N7 : ℕ := precomputed% 10816 0x10a998a52b61e83f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP19) (slot (80 * 1260) 15 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `19`, even sector. -/
def evenOutLitP19N7 : ℕ := precomputed% 6400 0x03b1a1310ee66bc7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP19) (slot (80 * 1257) 15 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N7 : oddOut 19 7 = oddOutLitP19N7 ∧
    evenOut 19 7 = evenOutLitP19N7 := by
  have h0 := oddGramNodesP19_spec 14
  have h1 := oddGramNodesP19_spec 15
  have h2 := evenGramNodesP19_spec 14
  have h3 := evenGramNodesP19_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N7 : slot 128 (25 * (25 + 1)) (oddOut 19 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 7) = 1 := by
  rw [gramOutP19N7.1, gramOutP19N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B1 : ℕ := precomputed% 20800 0x0f4ecefa406278f7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 4 : ℤ) * pairsWide 650 oddOutLitP19N4)
      ((gramNodeWeight 19 5 : ℤ) * pairsWide 650 oddOutLitP19N5))
      ((gramNodeWeight 19 6 : ℤ) * pairsWide 650 oddOutLitP19N6))
      ((gramNodeWeight 19 7 : ℤ) * pairsWide 650 oddOutLitP19N7))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B1 : (oddSumLitP19B1 : ℤ) =
    (gramNodeWeight 19 4 : ℤ) * pairsWide 650 (oddOut 19 4) +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 650 (oddOut 19 5) +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 650 (oddOut 19 6) +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 650 (oddOut 19 7) + zBias 256 650 := by
  rw [gramOutP19N4.1, gramOutP19N5.1, gramOutP19N6.1, gramOutP19N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B1 : ℕ := precomputed% 12160 0x7ac187578c7d8129
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 4 : ℤ) * pairsWide 380 evenOutLitP19N4)
      ((gramNodeWeight 19 5 : ℤ) * pairsWide 380 evenOutLitP19N5))
      ((gramNodeWeight 19 6 : ℤ) * pairsWide 380 evenOutLitP19N6))
      ((gramNodeWeight 19 7 : ℤ) * pairsWide 380 evenOutLitP19N7))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B1 : (evenSumLitP19B1 : ℤ) =
    (gramNodeWeight 19 4 : ℤ) * pairsWide 380 (evenOut 19 4) +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 380 (evenOut 19 5) +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 380 (evenOut 19 6) +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 380 (evenOut 19 7) + zBias 256 380 := by
  rw [gramOutP19N4.2, gramOutP19N5.2, gramOutP19N6.2, gramOutP19N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
