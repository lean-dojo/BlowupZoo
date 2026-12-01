/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `34`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `34`, odd sector. -/
def oddOutLitP34N0 : ℕ := precomputed% 10816 0x7ad0ff4a7ae4b026
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP34) (slot (80 * 1260) 1 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `34`, even sector. -/
def evenOutLitP34N0 : ℕ := precomputed% 6400 0x32664bda7c547892
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP34) (slot (80 * 1257) 1 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N0 : oddOut 34 0 = oddOutLitP34N0 ∧
    evenOut 34 0 = evenOutLitP34N0 := by
  have h0 := oddGramNodesP34_spec 0
  have h1 := oddGramNodesP34_spec 1
  have h2 := evenGramNodesP34_spec 0
  have h3 := evenGramNodesP34_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N0 : slot 128 (25 * (25 + 1)) (oddOut 34 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 0) = 1 := by
  rw [gramOutP34N0.1, gramOutP34N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `34`, odd sector. -/
def oddOutLitP34N1 : ℕ := precomputed% 10816 0xb85a7f2f61e0a4fa
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP34) (slot (80 * 1260) 3 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `34`, even sector. -/
def evenOutLitP34N1 : ℕ := precomputed% 6400 0x1ca0d3c2f0f6e6c1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP34) (slot (80 * 1257) 3 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N1 : oddOut 34 1 = oddOutLitP34N1 ∧
    evenOut 34 1 = evenOutLitP34N1 := by
  have h0 := oddGramNodesP34_spec 2
  have h1 := oddGramNodesP34_spec 3
  have h2 := evenGramNodesP34_spec 2
  have h3 := evenGramNodesP34_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N1 : slot 128 (25 * (25 + 1)) (oddOut 34 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 1) = 1 := by
  rw [gramOutP34N1.1, gramOutP34N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `34`, odd sector. -/
def oddOutLitP34N2 : ℕ := precomputed% 10816 0xa91f6c2f4a8c98b3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP34) (slot (80 * 1260) 5 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `34`, even sector. -/
def evenOutLitP34N2 : ℕ := precomputed% 6400 0x9a8c6dc2cc7704c6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP34) (slot (80 * 1257) 5 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N2 : oddOut 34 2 = oddOutLitP34N2 ∧
    evenOut 34 2 = evenOutLitP34N2 := by
  have h0 := oddGramNodesP34_spec 4
  have h1 := oddGramNodesP34_spec 5
  have h2 := evenGramNodesP34_spec 4
  have h3 := evenGramNodesP34_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N2 : slot 128 (25 * (25 + 1)) (oddOut 34 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 2) = 1 := by
  rw [gramOutP34N2.1, gramOutP34N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `34`, odd sector. -/
def oddOutLitP34N3 : ℕ := precomputed% 10816 0x3c8ec92fdaa33b5e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP34) (slot (80 * 1260) 7 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `34`, even sector. -/
def evenOutLitP34N3 : ℕ := precomputed% 6400 0x0ecded2c0daffee3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP34) (slot (80 * 1257) 7 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N3 : oddOut 34 3 = oddOutLitP34N3 ∧
    evenOut 34 3 = evenOutLitP34N3 := by
  have h0 := oddGramNodesP34_spec 6
  have h1 := oddGramNodesP34_spec 7
  have h2 := evenGramNodesP34_spec 6
  have h3 := evenGramNodesP34_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N3 : slot 128 (25 * (25 + 1)) (oddOut 34 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 3) = 1 := by
  rw [gramOutP34N3.1, gramOutP34N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B0 : ℕ := precomputed% 20800 0xa1f384b51cedcf59
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 0 : ℤ) * pairsWide 650 oddOutLitP34N0)
      ((gramNodeWeight 34 1 : ℤ) * pairsWide 650 oddOutLitP34N1))
      ((gramNodeWeight 34 2 : ℤ) * pairsWide 650 oddOutLitP34N2))
      ((gramNodeWeight 34 3 : ℤ) * pairsWide 650 oddOutLitP34N3))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B0 : (oddSumLitP34B0 : ℤ) =
    (gramNodeWeight 34 0 : ℤ) * pairsWide 650 (oddOut 34 0) +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 650 (oddOut 34 1) +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 650 (oddOut 34 2) +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 650 (oddOut 34 3) + zBias 256 650 := by
  rw [gramOutP34N0.1, gramOutP34N1.1, gramOutP34N2.1, gramOutP34N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B0 : ℕ := precomputed% 12160 0x296531b70494f6cc
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 0 : ℤ) * pairsWide 380 evenOutLitP34N0)
      ((gramNodeWeight 34 1 : ℤ) * pairsWide 380 evenOutLitP34N1))
      ((gramNodeWeight 34 2 : ℤ) * pairsWide 380 evenOutLitP34N2))
      ((gramNodeWeight 34 3 : ℤ) * pairsWide 380 evenOutLitP34N3))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B0 : (evenSumLitP34B0 : ℤ) =
    (gramNodeWeight 34 0 : ℤ) * pairsWide 380 (evenOut 34 0) +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 380 (evenOut 34 1) +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 380 (evenOut 34 2) +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 380 (evenOut 34 3) + zBias 256 380 := by
  rw [gramOutP34N0.2, gramOutP34N1.2, gramOutP34N2.2, gramOutP34N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `34`, odd sector. -/
def oddOutLitP34N4 : ℕ := precomputed% 10816 0x9ad21088de304f8d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP34) (slot (80 * 1260) 9 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `34`, even sector. -/
def evenOutLitP34N4 : ℕ := precomputed% 6400 0x220bb2b74ba121db
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP34) (slot (80 * 1257) 9 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N4 : oddOut 34 4 = oddOutLitP34N4 ∧
    evenOut 34 4 = evenOutLitP34N4 := by
  have h0 := oddGramNodesP34_spec 8
  have h1 := oddGramNodesP34_spec 9
  have h2 := evenGramNodesP34_spec 8
  have h3 := evenGramNodesP34_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N4 : slot 128 (25 * (25 + 1)) (oddOut 34 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 4) = 1 := by
  rw [gramOutP34N4.1, gramOutP34N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `34`, odd sector. -/
def oddOutLitP34N5 : ℕ := precomputed% 10816 0xe1368e6b8a3e9e25
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP34) (slot (80 * 1260) 11 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `34`, even sector. -/
def evenOutLitP34N5 : ℕ := precomputed% 6400 0x1ce4ad46f5eb0e79
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP34) (slot (80 * 1257) 11 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N5 : oddOut 34 5 = oddOutLitP34N5 ∧
    evenOut 34 5 = evenOutLitP34N5 := by
  have h0 := oddGramNodesP34_spec 10
  have h1 := oddGramNodesP34_spec 11
  have h2 := evenGramNodesP34_spec 10
  have h3 := evenGramNodesP34_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N5 : slot 128 (25 * (25 + 1)) (oddOut 34 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 5) = 1 := by
  rw [gramOutP34N5.1, gramOutP34N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `34`, odd sector. -/
def oddOutLitP34N6 : ℕ := precomputed% 10816 0xf0fe3e8e9f05edbd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP34) (slot (80 * 1260) 13 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `34`, even sector. -/
def evenOutLitP34N6 : ℕ := precomputed% 6400 0xd94d942f13e5aeb4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP34) (slot (80 * 1257) 13 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N6 : oddOut 34 6 = oddOutLitP34N6 ∧
    evenOut 34 6 = evenOutLitP34N6 := by
  have h0 := oddGramNodesP34_spec 12
  have h1 := oddGramNodesP34_spec 13
  have h2 := evenGramNodesP34_spec 12
  have h3 := evenGramNodesP34_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N6 : slot 128 (25 * (25 + 1)) (oddOut 34 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 6) = 1 := by
  rw [gramOutP34N6.1, gramOutP34N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `34`, odd sector. -/
def oddOutLitP34N7 : ℕ := precomputed% 10816 0xdb1c8e9cc3b6bc91
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP34) (slot (80 * 1260) 15 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `34`, even sector. -/
def evenOutLitP34N7 : ℕ := precomputed% 6400 0xfaec3c0c7bfbdda0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP34) (slot (80 * 1257) 15 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N7 : oddOut 34 7 = oddOutLitP34N7 ∧
    evenOut 34 7 = evenOutLitP34N7 := by
  have h0 := oddGramNodesP34_spec 14
  have h1 := oddGramNodesP34_spec 15
  have h2 := evenGramNodesP34_spec 14
  have h3 := evenGramNodesP34_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N7 : slot 128 (25 * (25 + 1)) (oddOut 34 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 7) = 1 := by
  rw [gramOutP34N7.1, gramOutP34N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B1 : ℕ := precomputed% 20800 0x70890a067019ab86
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 4 : ℤ) * pairsWide 650 oddOutLitP34N4)
      ((gramNodeWeight 34 5 : ℤ) * pairsWide 650 oddOutLitP34N5))
      ((gramNodeWeight 34 6 : ℤ) * pairsWide 650 oddOutLitP34N6))
      ((gramNodeWeight 34 7 : ℤ) * pairsWide 650 oddOutLitP34N7))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B1 : (oddSumLitP34B1 : ℤ) =
    (gramNodeWeight 34 4 : ℤ) * pairsWide 650 (oddOut 34 4) +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 650 (oddOut 34 5) +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 650 (oddOut 34 6) +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 650 (oddOut 34 7) + zBias 256 650 := by
  rw [gramOutP34N4.1, gramOutP34N5.1, gramOutP34N6.1, gramOutP34N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B1 : ℕ := precomputed% 12160 0x32de0b6bc4e13b5b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 4 : ℤ) * pairsWide 380 evenOutLitP34N4)
      ((gramNodeWeight 34 5 : ℤ) * pairsWide 380 evenOutLitP34N5))
      ((gramNodeWeight 34 6 : ℤ) * pairsWide 380 evenOutLitP34N6))
      ((gramNodeWeight 34 7 : ℤ) * pairsWide 380 evenOutLitP34N7))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B1 : (evenSumLitP34B1 : ℤ) =
    (gramNodeWeight 34 4 : ℤ) * pairsWide 380 (evenOut 34 4) +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 380 (evenOut 34 5) +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 380 (evenOut 34 6) +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 380 (evenOut 34 7) + zBias 256 380 := by
  rw [gramOutP34N4.2, gramOutP34N5.2, gramOutP34N6.2, gramOutP34N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
