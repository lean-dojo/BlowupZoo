/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `17`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `17`, odd sector. -/
def oddOutLitP17N0 : ℕ := precomputed% 10816 0x6e15c1c31116db63
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP17) (slot (80 * 1260) 1 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `17`, even sector. -/
def evenOutLitP17N0 : ℕ := precomputed% 6400 0x91e94eb8a2f8e49b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP17) (slot (80 * 1257) 1 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N0 : oddOut 17 0 = oddOutLitP17N0 ∧
    evenOut 17 0 = evenOutLitP17N0 := by
  have h0 := oddGramNodesP17_spec 0
  have h1 := oddGramNodesP17_spec 1
  have h2 := evenGramNodesP17_spec 0
  have h3 := evenGramNodesP17_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N0 : slot 128 (25 * (25 + 1)) (oddOut 17 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 0) = 1 := by
  rw [gramOutP17N0.1, gramOutP17N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `17`, odd sector. -/
def oddOutLitP17N1 : ℕ := precomputed% 10816 0xa1e8797418566833
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP17) (slot (80 * 1260) 3 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `17`, even sector. -/
def evenOutLitP17N1 : ℕ := precomputed% 6400 0x42967b84f65bbdcd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP17) (slot (80 * 1257) 3 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N1 : oddOut 17 1 = oddOutLitP17N1 ∧
    evenOut 17 1 = evenOutLitP17N1 := by
  have h0 := oddGramNodesP17_spec 2
  have h1 := oddGramNodesP17_spec 3
  have h2 := evenGramNodesP17_spec 2
  have h3 := evenGramNodesP17_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N1 : slot 128 (25 * (25 + 1)) (oddOut 17 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 1) = 1 := by
  rw [gramOutP17N1.1, gramOutP17N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `17`, odd sector. -/
def oddOutLitP17N2 : ℕ := precomputed% 10816 0x6153a4756038eeda
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP17) (slot (80 * 1260) 5 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `17`, even sector. -/
def evenOutLitP17N2 : ℕ := precomputed% 6400 0xa2d03d1b5cbee69e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP17) (slot (80 * 1257) 5 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N2 : oddOut 17 2 = oddOutLitP17N2 ∧
    evenOut 17 2 = evenOutLitP17N2 := by
  have h0 := oddGramNodesP17_spec 4
  have h1 := oddGramNodesP17_spec 5
  have h2 := evenGramNodesP17_spec 4
  have h3 := evenGramNodesP17_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N2 : slot 128 (25 * (25 + 1)) (oddOut 17 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 2) = 1 := by
  rw [gramOutP17N2.1, gramOutP17N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `17`, odd sector. -/
def oddOutLitP17N3 : ℕ := precomputed% 10816 0x7e18234d69fc3dff
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP17) (slot (80 * 1260) 7 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `17`, even sector. -/
def evenOutLitP17N3 : ℕ := precomputed% 6400 0xdbb70cdb7393c020
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP17) (slot (80 * 1257) 7 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N3 : oddOut 17 3 = oddOutLitP17N3 ∧
    evenOut 17 3 = evenOutLitP17N3 := by
  have h0 := oddGramNodesP17_spec 6
  have h1 := oddGramNodesP17_spec 7
  have h2 := evenGramNodesP17_spec 6
  have h3 := evenGramNodesP17_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N3 : slot 128 (25 * (25 + 1)) (oddOut 17 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 3) = 1 := by
  rw [gramOutP17N3.1, gramOutP17N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `17`, odd sector, plus the
bias. -/
def oddSumLitP17B0 : ℕ := precomputed% 20800 0xc3f31f42ebcf5ec6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 0 : ℤ) * pairsWide 650 oddOutLitP17N0)
      ((gramNodeWeight 17 1 : ℤ) * pairsWide 650 oddOutLitP17N1))
      ((gramNodeWeight 17 2 : ℤ) * pairsWide 650 oddOutLitP17N2))
      ((gramNodeWeight 17 3 : ℤ) * pairsWide 650 oddOutLitP17N3))
    (zBias 256 650)))

/-- On panel `17`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP17B0 : (oddSumLitP17B0 : ℤ) =
    (gramNodeWeight 17 0 : ℤ) * pairsWide 650 (oddOut 17 0) +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 650 (oddOut 17 1) +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 650 (oddOut 17 2) +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 650 (oddOut 17 3) + zBias 256 650 := by
  rw [gramOutP17N0.1, gramOutP17N1.1, gramOutP17N2.1, gramOutP17N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `17`, even sector, plus the
bias. -/
def evenSumLitP17B0 : ℕ := precomputed% 12160 0x608e357d2c951f79
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 0 : ℤ) * pairsWide 380 evenOutLitP17N0)
      ((gramNodeWeight 17 1 : ℤ) * pairsWide 380 evenOutLitP17N1))
      ((gramNodeWeight 17 2 : ℤ) * pairsWide 380 evenOutLitP17N2))
      ((gramNodeWeight 17 3 : ℤ) * pairsWide 380 evenOutLitP17N3))
    (zBias 256 380)))

/-- On panel `17`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP17B0 : (evenSumLitP17B0 : ℤ) =
    (gramNodeWeight 17 0 : ℤ) * pairsWide 380 (evenOut 17 0) +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 380 (evenOut 17 1) +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 380 (evenOut 17 2) +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 380 (evenOut 17 3) + zBias 256 380 := by
  rw [gramOutP17N0.2, gramOutP17N1.2, gramOutP17N2.2, gramOutP17N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `17`, odd sector. -/
def oddOutLitP17N4 : ℕ := precomputed% 10816 0x09fd583788716a0c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP17) (slot (80 * 1260) 9 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `17`, even sector. -/
def evenOutLitP17N4 : ℕ := precomputed% 6400 0x98d20dbec9808573
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP17) (slot (80 * 1257) 9 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N4 : oddOut 17 4 = oddOutLitP17N4 ∧
    evenOut 17 4 = evenOutLitP17N4 := by
  have h0 := oddGramNodesP17_spec 8
  have h1 := oddGramNodesP17_spec 9
  have h2 := evenGramNodesP17_spec 8
  have h3 := evenGramNodesP17_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N4 : slot 128 (25 * (25 + 1)) (oddOut 17 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 4) = 1 := by
  rw [gramOutP17N4.1, gramOutP17N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `17`, odd sector. -/
def oddOutLitP17N5 : ℕ := precomputed% 10816 0xd6a6443f5a5ea7d5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP17) (slot (80 * 1260) 11 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `17`, even sector. -/
def evenOutLitP17N5 : ℕ := precomputed% 6400 0x81ff0bbe25392ac0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP17) (slot (80 * 1257) 11 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N5 : oddOut 17 5 = oddOutLitP17N5 ∧
    evenOut 17 5 = evenOutLitP17N5 := by
  have h0 := oddGramNodesP17_spec 10
  have h1 := oddGramNodesP17_spec 11
  have h2 := evenGramNodesP17_spec 10
  have h3 := evenGramNodesP17_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N5 : slot 128 (25 * (25 + 1)) (oddOut 17 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 5) = 1 := by
  rw [gramOutP17N5.1, gramOutP17N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `17`, odd sector. -/
def oddOutLitP17N6 : ℕ := precomputed% 10816 0xefea265c0b18df6e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP17) (slot (80 * 1260) 13 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `17`, even sector. -/
def evenOutLitP17N6 : ℕ := precomputed% 6400 0x93f1b5651ba87b56
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP17) (slot (80 * 1257) 13 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N6 : oddOut 17 6 = oddOutLitP17N6 ∧
    evenOut 17 6 = evenOutLitP17N6 := by
  have h0 := oddGramNodesP17_spec 12
  have h1 := oddGramNodesP17_spec 13
  have h2 := evenGramNodesP17_spec 12
  have h3 := evenGramNodesP17_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N6 : slot 128 (25 * (25 + 1)) (oddOut 17 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 6) = 1 := by
  rw [gramOutP17N6.1, gramOutP17N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `17`, odd sector. -/
def oddOutLitP17N7 : ℕ := precomputed% 10816 0xf724d45d04a4ee85
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP17) (slot (80 * 1260) 15 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `17`, even sector. -/
def evenOutLitP17N7 : ℕ := precomputed% 6400 0x9672f2acf7a2ec07
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP17) (slot (80 * 1257) 15 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N7 : oddOut 17 7 = oddOutLitP17N7 ∧
    evenOut 17 7 = evenOutLitP17N7 := by
  have h0 := oddGramNodesP17_spec 14
  have h1 := oddGramNodesP17_spec 15
  have h2 := evenGramNodesP17_spec 14
  have h3 := evenGramNodesP17_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N7 : slot 128 (25 * (25 + 1)) (oddOut 17 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 7) = 1 := by
  rw [gramOutP17N7.1, gramOutP17N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `17`, odd sector, plus the
bias. -/
def oddSumLitP17B1 : ℕ := precomputed% 20800 0xa219c0171d20de52
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 4 : ℤ) * pairsWide 650 oddOutLitP17N4)
      ((gramNodeWeight 17 5 : ℤ) * pairsWide 650 oddOutLitP17N5))
      ((gramNodeWeight 17 6 : ℤ) * pairsWide 650 oddOutLitP17N6))
      ((gramNodeWeight 17 7 : ℤ) * pairsWide 650 oddOutLitP17N7))
    (zBias 256 650)))

/-- On panel `17`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP17B1 : (oddSumLitP17B1 : ℤ) =
    (gramNodeWeight 17 4 : ℤ) * pairsWide 650 (oddOut 17 4) +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 650 (oddOut 17 5) +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 650 (oddOut 17 6) +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 650 (oddOut 17 7) + zBias 256 650 := by
  rw [gramOutP17N4.1, gramOutP17N5.1, gramOutP17N6.1, gramOutP17N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `17`, even sector, plus the
bias. -/
def evenSumLitP17B1 : ℕ := precomputed% 12160 0x154d559675eba61d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 4 : ℤ) * pairsWide 380 evenOutLitP17N4)
      ((gramNodeWeight 17 5 : ℤ) * pairsWide 380 evenOutLitP17N5))
      ((gramNodeWeight 17 6 : ℤ) * pairsWide 380 evenOutLitP17N6))
      ((gramNodeWeight 17 7 : ℤ) * pairsWide 380 evenOutLitP17N7))
    (zBias 256 380)))

/-- On panel `17`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP17B1 : (evenSumLitP17B1 : ℤ) =
    (gramNodeWeight 17 4 : ℤ) * pairsWide 380 (evenOut 17 4) +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 380 (evenOut 17 5) +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 380 (evenOut 17 6) +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 380 (evenOut 17 7) + zBias 256 380 := by
  rw [gramOutP17N4.2, gramOutP17N5.2, gramOutP17N6.2, gramOutP17N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
