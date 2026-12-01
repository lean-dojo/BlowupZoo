/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `32`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `32`, odd sector. -/
def oddOutLitP32N0 : ℕ := precomputed% 10816 0x3568f99a600d3ba7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP32) (slot (80 * 1260) 1 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `32`, even sector. -/
def evenOutLitP32N0 : ℕ := precomputed% 6400 0x11fa976d697ec138
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP32) (slot (80 * 1257) 1 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N0 : oddOut 32 0 = oddOutLitP32N0 ∧
    evenOut 32 0 = evenOutLitP32N0 := by
  have h0 := oddGramNodesP32_spec 0
  have h1 := oddGramNodesP32_spec 1
  have h2 := evenGramNodesP32_spec 0
  have h3 := evenGramNodesP32_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N0 : slot 128 (25 * (25 + 1)) (oddOut 32 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 0) = 1 := by
  rw [gramOutP32N0.1, gramOutP32N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `32`, odd sector. -/
def oddOutLitP32N1 : ℕ := precomputed% 10816 0x5ad43285c92a516d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP32) (slot (80 * 1260) 3 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `32`, even sector. -/
def evenOutLitP32N1 : ℕ := precomputed% 6400 0xbef792c8ff4c6667
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP32) (slot (80 * 1257) 3 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N1 : oddOut 32 1 = oddOutLitP32N1 ∧
    evenOut 32 1 = evenOutLitP32N1 := by
  have h0 := oddGramNodesP32_spec 2
  have h1 := oddGramNodesP32_spec 3
  have h2 := evenGramNodesP32_spec 2
  have h3 := evenGramNodesP32_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N1 : slot 128 (25 * (25 + 1)) (oddOut 32 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 1) = 1 := by
  rw [gramOutP32N1.1, gramOutP32N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `32`, odd sector. -/
def oddOutLitP32N2 : ℕ := precomputed% 10816 0x996a64ee437a77cc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP32) (slot (80 * 1260) 5 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `32`, even sector. -/
def evenOutLitP32N2 : ℕ := precomputed% 6400 0xa276d16cccb1b273
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP32) (slot (80 * 1257) 5 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N2 : oddOut 32 2 = oddOutLitP32N2 ∧
    evenOut 32 2 = evenOutLitP32N2 := by
  have h0 := oddGramNodesP32_spec 4
  have h1 := oddGramNodesP32_spec 5
  have h2 := evenGramNodesP32_spec 4
  have h3 := evenGramNodesP32_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N2 : slot 128 (25 * (25 + 1)) (oddOut 32 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 2) = 1 := by
  rw [gramOutP32N2.1, gramOutP32N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `32`, odd sector. -/
def oddOutLitP32N3 : ℕ := precomputed% 10816 0x3d826ab8cf904a9c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP32) (slot (80 * 1260) 7 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `32`, even sector. -/
def evenOutLitP32N3 : ℕ := precomputed% 6400 0x4afae85f403fcf02
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP32) (slot (80 * 1257) 7 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N3 : oddOut 32 3 = oddOutLitP32N3 ∧
    evenOut 32 3 = evenOutLitP32N3 := by
  have h0 := oddGramNodesP32_spec 6
  have h1 := oddGramNodesP32_spec 7
  have h2 := evenGramNodesP32_spec 6
  have h3 := evenGramNodesP32_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N3 : slot 128 (25 * (25 + 1)) (oddOut 32 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 3) = 1 := by
  rw [gramOutP32N3.1, gramOutP32N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `32`, odd sector, plus the
bias. -/
def oddSumLitP32B0 : ℕ := precomputed% 20800 0xd40276cb735b5ce9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 0 : ℤ) * pairsWide 650 oddOutLitP32N0)
      ((gramNodeWeight 32 1 : ℤ) * pairsWide 650 oddOutLitP32N1))
      ((gramNodeWeight 32 2 : ℤ) * pairsWide 650 oddOutLitP32N2))
      ((gramNodeWeight 32 3 : ℤ) * pairsWide 650 oddOutLitP32N3))
    (zBias 256 650)))

/-- On panel `32`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP32B0 : (oddSumLitP32B0 : ℤ) =
    (gramNodeWeight 32 0 : ℤ) * pairsWide 650 (oddOut 32 0) +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 650 (oddOut 32 1) +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 650 (oddOut 32 2) +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 650 (oddOut 32 3) + zBias 256 650 := by
  rw [gramOutP32N0.1, gramOutP32N1.1, gramOutP32N2.1, gramOutP32N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `32`, even sector, plus the
bias. -/
def evenSumLitP32B0 : ℕ := precomputed% 12160 0xbf5ab0e52f99d633
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 0 : ℤ) * pairsWide 380 evenOutLitP32N0)
      ((gramNodeWeight 32 1 : ℤ) * pairsWide 380 evenOutLitP32N1))
      ((gramNodeWeight 32 2 : ℤ) * pairsWide 380 evenOutLitP32N2))
      ((gramNodeWeight 32 3 : ℤ) * pairsWide 380 evenOutLitP32N3))
    (zBias 256 380)))

/-- On panel `32`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP32B0 : (evenSumLitP32B0 : ℤ) =
    (gramNodeWeight 32 0 : ℤ) * pairsWide 380 (evenOut 32 0) +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 380 (evenOut 32 1) +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 380 (evenOut 32 2) +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 380 (evenOut 32 3) + zBias 256 380 := by
  rw [gramOutP32N0.2, gramOutP32N1.2, gramOutP32N2.2, gramOutP32N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `32`, odd sector. -/
def oddOutLitP32N4 : ℕ := precomputed% 10816 0x6fd57e9b48cc6294
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP32) (slot (80 * 1260) 9 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `32`, even sector. -/
def evenOutLitP32N4 : ℕ := precomputed% 6400 0xb53c22520d4927e7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP32) (slot (80 * 1257) 9 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N4 : oddOut 32 4 = oddOutLitP32N4 ∧
    evenOut 32 4 = evenOutLitP32N4 := by
  have h0 := oddGramNodesP32_spec 8
  have h1 := oddGramNodesP32_spec 9
  have h2 := evenGramNodesP32_spec 8
  have h3 := evenGramNodesP32_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N4 : slot 128 (25 * (25 + 1)) (oddOut 32 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 4) = 1 := by
  rw [gramOutP32N4.1, gramOutP32N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `32`, odd sector. -/
def oddOutLitP32N5 : ℕ := precomputed% 10816 0x52836e218163d576
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP32) (slot (80 * 1260) 11 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `32`, even sector. -/
def evenOutLitP32N5 : ℕ := precomputed% 6400 0xc8ae92c0d75301ad
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP32) (slot (80 * 1257) 11 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N5 : oddOut 32 5 = oddOutLitP32N5 ∧
    evenOut 32 5 = evenOutLitP32N5 := by
  have h0 := oddGramNodesP32_spec 10
  have h1 := oddGramNodesP32_spec 11
  have h2 := evenGramNodesP32_spec 10
  have h3 := evenGramNodesP32_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N5 : slot 128 (25 * (25 + 1)) (oddOut 32 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 5) = 1 := by
  rw [gramOutP32N5.1, gramOutP32N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `32`, odd sector. -/
def oddOutLitP32N6 : ℕ := precomputed% 10816 0x8218284534db2f71
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP32) (slot (80 * 1260) 13 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `32`, even sector. -/
def evenOutLitP32N6 : ℕ := precomputed% 6400 0x53b6e69f83428fa6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP32) (slot (80 * 1257) 13 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N6 : oddOut 32 6 = oddOutLitP32N6 ∧
    evenOut 32 6 = evenOutLitP32N6 := by
  have h0 := oddGramNodesP32_spec 12
  have h1 := oddGramNodesP32_spec 13
  have h2 := evenGramNodesP32_spec 12
  have h3 := evenGramNodesP32_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N6 : slot 128 (25 * (25 + 1)) (oddOut 32 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 6) = 1 := by
  rw [gramOutP32N6.1, gramOutP32N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `32`, odd sector. -/
def oddOutLitP32N7 : ℕ := precomputed% 10816 0x7781c1516c3236e1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP32) (slot (80 * 1260) 15 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `32`, even sector. -/
def evenOutLitP32N7 : ℕ := precomputed% 6400 0x33c7370c735c82c7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP32) (slot (80 * 1257) 15 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N7 : oddOut 32 7 = oddOutLitP32N7 ∧
    evenOut 32 7 = evenOutLitP32N7 := by
  have h0 := oddGramNodesP32_spec 14
  have h1 := oddGramNodesP32_spec 15
  have h2 := evenGramNodesP32_spec 14
  have h3 := evenGramNodesP32_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N7 : slot 128 (25 * (25 + 1)) (oddOut 32 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 7) = 1 := by
  rw [gramOutP32N7.1, gramOutP32N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `32`, odd sector, plus the
bias. -/
def oddSumLitP32B1 : ℕ := precomputed% 20800 0xac0f5792e7bed482
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 4 : ℤ) * pairsWide 650 oddOutLitP32N4)
      ((gramNodeWeight 32 5 : ℤ) * pairsWide 650 oddOutLitP32N5))
      ((gramNodeWeight 32 6 : ℤ) * pairsWide 650 oddOutLitP32N6))
      ((gramNodeWeight 32 7 : ℤ) * pairsWide 650 oddOutLitP32N7))
    (zBias 256 650)))

/-- On panel `32`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP32B1 : (oddSumLitP32B1 : ℤ) =
    (gramNodeWeight 32 4 : ℤ) * pairsWide 650 (oddOut 32 4) +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 650 (oddOut 32 5) +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 650 (oddOut 32 6) +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 650 (oddOut 32 7) + zBias 256 650 := by
  rw [gramOutP32N4.1, gramOutP32N5.1, gramOutP32N6.1, gramOutP32N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `32`, even sector, plus the
bias. -/
def evenSumLitP32B1 : ℕ := precomputed% 12160 0xec43555c3d327a08
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 4 : ℤ) * pairsWide 380 evenOutLitP32N4)
      ((gramNodeWeight 32 5 : ℤ) * pairsWide 380 evenOutLitP32N5))
      ((gramNodeWeight 32 6 : ℤ) * pairsWide 380 evenOutLitP32N6))
      ((gramNodeWeight 32 7 : ℤ) * pairsWide 380 evenOutLitP32N7))
    (zBias 256 380)))

/-- On panel `32`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP32B1 : (evenSumLitP32B1 : ℤ) =
    (gramNodeWeight 32 4 : ℤ) * pairsWide 380 (evenOut 32 4) +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 380 (evenOut 32 5) +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 380 (evenOut 32 6) +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 380 (evenOut 32 7) + zBias 256 380 := by
  rw [gramOutP32N4.2, gramOutP32N5.2, gramOutP32N6.2, gramOutP32N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
