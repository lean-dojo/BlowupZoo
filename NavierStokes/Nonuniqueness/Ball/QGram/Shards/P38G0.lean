/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `38`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `38`, odd sector. -/
def oddOutLitP38N0 : ℕ := precomputed% 10816 0xfc65e93cf5685706
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP38) (slot (80 * 1260) 1 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `38`, even sector. -/
def evenOutLitP38N0 : ℕ := precomputed% 6400 0xc70fd8528101d2a2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP38) (slot (80 * 1257) 1 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N0 : oddOut 38 0 = oddOutLitP38N0 ∧
    evenOut 38 0 = evenOutLitP38N0 := by
  have h0 := oddGramNodesP38_spec 0
  have h1 := oddGramNodesP38_spec 1
  have h2 := evenGramNodesP38_spec 0
  have h3 := evenGramNodesP38_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N0 : slot 128 (25 * (25 + 1)) (oddOut 38 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 0) = 1 := by
  rw [gramOutP38N0.1, gramOutP38N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `38`, odd sector. -/
def oddOutLitP38N1 : ℕ := precomputed% 10816 0xa5b3532754aec266
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP38) (slot (80 * 1260) 3 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `38`, even sector. -/
def evenOutLitP38N1 : ℕ := precomputed% 6400 0xd96d9481f42fcde4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP38) (slot (80 * 1257) 3 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N1 : oddOut 38 1 = oddOutLitP38N1 ∧
    evenOut 38 1 = evenOutLitP38N1 := by
  have h0 := oddGramNodesP38_spec 2
  have h1 := oddGramNodesP38_spec 3
  have h2 := evenGramNodesP38_spec 2
  have h3 := evenGramNodesP38_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N1 : slot 128 (25 * (25 + 1)) (oddOut 38 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 1) = 1 := by
  rw [gramOutP38N1.1, gramOutP38N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `38`, odd sector. -/
def oddOutLitP38N2 : ℕ := precomputed% 10816 0x32456c7804825257
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP38) (slot (80 * 1260) 5 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `38`, even sector. -/
def evenOutLitP38N2 : ℕ := precomputed% 6400 0x083585dde7420f0c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP38) (slot (80 * 1257) 5 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N2 : oddOut 38 2 = oddOutLitP38N2 ∧
    evenOut 38 2 = evenOutLitP38N2 := by
  have h0 := oddGramNodesP38_spec 4
  have h1 := oddGramNodesP38_spec 5
  have h2 := evenGramNodesP38_spec 4
  have h3 := evenGramNodesP38_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N2 : slot 128 (25 * (25 + 1)) (oddOut 38 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 2) = 1 := by
  rw [gramOutP38N2.1, gramOutP38N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `38`, odd sector. -/
def oddOutLitP38N3 : ℕ := precomputed% 10816 0x55a09ca0cceba6e9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP38) (slot (80 * 1260) 7 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `38`, even sector. -/
def evenOutLitP38N3 : ℕ := precomputed% 6400 0xf056e1405f4673e3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP38) (slot (80 * 1257) 7 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N3 : oddOut 38 3 = oddOutLitP38N3 ∧
    evenOut 38 3 = evenOutLitP38N3 := by
  have h0 := oddGramNodesP38_spec 6
  have h1 := oddGramNodesP38_spec 7
  have h2 := evenGramNodesP38_spec 6
  have h3 := evenGramNodesP38_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N3 : slot 128 (25 * (25 + 1)) (oddOut 38 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 3) = 1 := by
  rw [gramOutP38N3.1, gramOutP38N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B0 : ℕ := precomputed% 20800 0x51548c26c42c8eeb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 0 : ℤ) * pairsWide 650 oddOutLitP38N0)
      ((gramNodeWeight 38 1 : ℤ) * pairsWide 650 oddOutLitP38N1))
      ((gramNodeWeight 38 2 : ℤ) * pairsWide 650 oddOutLitP38N2))
      ((gramNodeWeight 38 3 : ℤ) * pairsWide 650 oddOutLitP38N3))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B0 : (oddSumLitP38B0 : ℤ) =
    (gramNodeWeight 38 0 : ℤ) * pairsWide 650 (oddOut 38 0) +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 650 (oddOut 38 1) +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 650 (oddOut 38 2) +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 650 (oddOut 38 3) + zBias 256 650 := by
  rw [gramOutP38N0.1, gramOutP38N1.1, gramOutP38N2.1, gramOutP38N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B0 : ℕ := precomputed% 12160 0xe54827a80afd1593
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 0 : ℤ) * pairsWide 380 evenOutLitP38N0)
      ((gramNodeWeight 38 1 : ℤ) * pairsWide 380 evenOutLitP38N1))
      ((gramNodeWeight 38 2 : ℤ) * pairsWide 380 evenOutLitP38N2))
      ((gramNodeWeight 38 3 : ℤ) * pairsWide 380 evenOutLitP38N3))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B0 : (evenSumLitP38B0 : ℤ) =
    (gramNodeWeight 38 0 : ℤ) * pairsWide 380 (evenOut 38 0) +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 380 (evenOut 38 1) +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 380 (evenOut 38 2) +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 380 (evenOut 38 3) + zBias 256 380 := by
  rw [gramOutP38N0.2, gramOutP38N1.2, gramOutP38N2.2, gramOutP38N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `38`, odd sector. -/
def oddOutLitP38N4 : ℕ := precomputed% 10816 0xc3586e98c121f2be
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP38) (slot (80 * 1260) 9 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `38`, even sector. -/
def evenOutLitP38N4 : ℕ := precomputed% 6400 0x9fa2030af5dcbd81
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP38) (slot (80 * 1257) 9 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N4 : oddOut 38 4 = oddOutLitP38N4 ∧
    evenOut 38 4 = evenOutLitP38N4 := by
  have h0 := oddGramNodesP38_spec 8
  have h1 := oddGramNodesP38_spec 9
  have h2 := evenGramNodesP38_spec 8
  have h3 := evenGramNodesP38_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N4 : slot 128 (25 * (25 + 1)) (oddOut 38 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 4) = 1 := by
  rw [gramOutP38N4.1, gramOutP38N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `38`, odd sector. -/
def oddOutLitP38N5 : ℕ := precomputed% 10816 0x64852f50472d1b46
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP38) (slot (80 * 1260) 11 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `38`, even sector. -/
def evenOutLitP38N5 : ℕ := precomputed% 6400 0x7709bf12e86effea
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP38) (slot (80 * 1257) 11 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N5 : oddOut 38 5 = oddOutLitP38N5 ∧
    evenOut 38 5 = evenOutLitP38N5 := by
  have h0 := oddGramNodesP38_spec 10
  have h1 := oddGramNodesP38_spec 11
  have h2 := evenGramNodesP38_spec 10
  have h3 := evenGramNodesP38_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N5 : slot 128 (25 * (25 + 1)) (oddOut 38 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 5) = 1 := by
  rw [gramOutP38N5.1, gramOutP38N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `38`, odd sector. -/
def oddOutLitP38N6 : ℕ := precomputed% 10816 0xdc4056d0cbb9b2a4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP38) (slot (80 * 1260) 13 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `38`, even sector. -/
def evenOutLitP38N6 : ℕ := precomputed% 6400 0xd7a052b7932c1ad1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP38) (slot (80 * 1257) 13 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N6 : oddOut 38 6 = oddOutLitP38N6 ∧
    evenOut 38 6 = evenOutLitP38N6 := by
  have h0 := oddGramNodesP38_spec 12
  have h1 := oddGramNodesP38_spec 13
  have h2 := evenGramNodesP38_spec 12
  have h3 := evenGramNodesP38_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N6 : slot 128 (25 * (25 + 1)) (oddOut 38 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 6) = 1 := by
  rw [gramOutP38N6.1, gramOutP38N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `38`, odd sector. -/
def oddOutLitP38N7 : ℕ := precomputed% 10816 0xfb1911d30a03a68e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP38) (slot (80 * 1260) 15 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `38`, even sector. -/
def evenOutLitP38N7 : ℕ := precomputed% 6400 0x14177dcad191caa9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP38) (slot (80 * 1257) 15 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N7 : oddOut 38 7 = oddOutLitP38N7 ∧
    evenOut 38 7 = evenOutLitP38N7 := by
  have h0 := oddGramNodesP38_spec 14
  have h1 := oddGramNodesP38_spec 15
  have h2 := evenGramNodesP38_spec 14
  have h3 := evenGramNodesP38_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N7 : slot 128 (25 * (25 + 1)) (oddOut 38 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 7) = 1 := by
  rw [gramOutP38N7.1, gramOutP38N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B1 : ℕ := precomputed% 20800 0x4e97c3d4cd450369
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 4 : ℤ) * pairsWide 650 oddOutLitP38N4)
      ((gramNodeWeight 38 5 : ℤ) * pairsWide 650 oddOutLitP38N5))
      ((gramNodeWeight 38 6 : ℤ) * pairsWide 650 oddOutLitP38N6))
      ((gramNodeWeight 38 7 : ℤ) * pairsWide 650 oddOutLitP38N7))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B1 : (oddSumLitP38B1 : ℤ) =
    (gramNodeWeight 38 4 : ℤ) * pairsWide 650 (oddOut 38 4) +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 650 (oddOut 38 5) +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 650 (oddOut 38 6) +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 650 (oddOut 38 7) + zBias 256 650 := by
  rw [gramOutP38N4.1, gramOutP38N5.1, gramOutP38N6.1, gramOutP38N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B1 : ℕ := precomputed% 12160 0x7d944c0f1ee5f470
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 4 : ℤ) * pairsWide 380 evenOutLitP38N4)
      ((gramNodeWeight 38 5 : ℤ) * pairsWide 380 evenOutLitP38N5))
      ((gramNodeWeight 38 6 : ℤ) * pairsWide 380 evenOutLitP38N6))
      ((gramNodeWeight 38 7 : ℤ) * pairsWide 380 evenOutLitP38N7))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B1 : (evenSumLitP38B1 : ℤ) =
    (gramNodeWeight 38 4 : ℤ) * pairsWide 380 (evenOut 38 4) +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 380 (evenOut 38 5) +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 380 (evenOut 38 6) +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 380 (evenOut 38 7) + zBias 256 380 := by
  rw [gramOutP38N4.2, gramOutP38N5.2, gramOutP38N6.2, gramOutP38N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
