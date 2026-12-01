/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `21`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `21`, odd sector. -/
def oddOutLitP21N0 : ℕ := precomputed% 10816 0x6c13fd26c1deea35
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP21) (slot (80 * 1260) 1 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `21`, even sector. -/
def evenOutLitP21N0 : ℕ := precomputed% 6400 0x85954287a5c2d4f5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP21) (slot (80 * 1257) 1 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N0 : oddOut 21 0 = oddOutLitP21N0 ∧
    evenOut 21 0 = evenOutLitP21N0 := by
  have h0 := oddGramNodesP21_spec 0
  have h1 := oddGramNodesP21_spec 1
  have h2 := evenGramNodesP21_spec 0
  have h3 := evenGramNodesP21_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N0 : slot 128 (25 * (25 + 1)) (oddOut 21 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 0) = 1 := by
  rw [gramOutP21N0.1, gramOutP21N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `21`, odd sector. -/
def oddOutLitP21N1 : ℕ := precomputed% 10816 0x866131185348c584
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP21) (slot (80 * 1260) 3 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `21`, even sector. -/
def evenOutLitP21N1 : ℕ := precomputed% 6400 0xd5a236eb1ad60b61
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP21) (slot (80 * 1257) 3 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N1 : oddOut 21 1 = oddOutLitP21N1 ∧
    evenOut 21 1 = evenOutLitP21N1 := by
  have h0 := oddGramNodesP21_spec 2
  have h1 := oddGramNodesP21_spec 3
  have h2 := evenGramNodesP21_spec 2
  have h3 := evenGramNodesP21_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N1 : slot 128 (25 * (25 + 1)) (oddOut 21 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 1) = 1 := by
  rw [gramOutP21N1.1, gramOutP21N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `21`, odd sector. -/
def oddOutLitP21N2 : ℕ := precomputed% 10816 0xe3a4212b2ff852b1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP21) (slot (80 * 1260) 5 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `21`, even sector. -/
def evenOutLitP21N2 : ℕ := precomputed% 6400 0x2eef539f23303264
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP21) (slot (80 * 1257) 5 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N2 : oddOut 21 2 = oddOutLitP21N2 ∧
    evenOut 21 2 = evenOutLitP21N2 := by
  have h0 := oddGramNodesP21_spec 4
  have h1 := oddGramNodesP21_spec 5
  have h2 := evenGramNodesP21_spec 4
  have h3 := evenGramNodesP21_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N2 : slot 128 (25 * (25 + 1)) (oddOut 21 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 2) = 1 := by
  rw [gramOutP21N2.1, gramOutP21N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `21`, odd sector. -/
def oddOutLitP21N3 : ℕ := precomputed% 10816 0xf324de34157bae05
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP21) (slot (80 * 1260) 7 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `21`, even sector. -/
def evenOutLitP21N3 : ℕ := precomputed% 6400 0xd21da8e42bd01519
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP21) (slot (80 * 1257) 7 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N3 : oddOut 21 3 = oddOutLitP21N3 ∧
    evenOut 21 3 = evenOutLitP21N3 := by
  have h0 := oddGramNodesP21_spec 6
  have h1 := oddGramNodesP21_spec 7
  have h2 := evenGramNodesP21_spec 6
  have h3 := evenGramNodesP21_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N3 : slot 128 (25 * (25 + 1)) (oddOut 21 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 3) = 1 := by
  rw [gramOutP21N3.1, gramOutP21N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `21`, odd sector, plus the
bias. -/
def oddSumLitP21B0 : ℕ := precomputed% 20800 0x2288c2a33511e7c5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 0 : ℤ) * pairsWide 650 oddOutLitP21N0)
      ((gramNodeWeight 21 1 : ℤ) * pairsWide 650 oddOutLitP21N1))
      ((gramNodeWeight 21 2 : ℤ) * pairsWide 650 oddOutLitP21N2))
      ((gramNodeWeight 21 3 : ℤ) * pairsWide 650 oddOutLitP21N3))
    (zBias 256 650)))

/-- On panel `21`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP21B0 : (oddSumLitP21B0 : ℤ) =
    (gramNodeWeight 21 0 : ℤ) * pairsWide 650 (oddOut 21 0) +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 650 (oddOut 21 1) +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 650 (oddOut 21 2) +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 650 (oddOut 21 3) + zBias 256 650 := by
  rw [gramOutP21N0.1, gramOutP21N1.1, gramOutP21N2.1, gramOutP21N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `21`, even sector, plus the
bias. -/
def evenSumLitP21B0 : ℕ := precomputed% 12160 0x564a7c5f871501f5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 0 : ℤ) * pairsWide 380 evenOutLitP21N0)
      ((gramNodeWeight 21 1 : ℤ) * pairsWide 380 evenOutLitP21N1))
      ((gramNodeWeight 21 2 : ℤ) * pairsWide 380 evenOutLitP21N2))
      ((gramNodeWeight 21 3 : ℤ) * pairsWide 380 evenOutLitP21N3))
    (zBias 256 380)))

/-- On panel `21`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP21B0 : (evenSumLitP21B0 : ℤ) =
    (gramNodeWeight 21 0 : ℤ) * pairsWide 380 (evenOut 21 0) +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 380 (evenOut 21 1) +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 380 (evenOut 21 2) +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 380 (evenOut 21 3) + zBias 256 380 := by
  rw [gramOutP21N0.2, gramOutP21N1.2, gramOutP21N2.2, gramOutP21N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `21`, odd sector. -/
def oddOutLitP21N4 : ℕ := precomputed% 10816 0xb2bcc2ee3ea3f8f5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP21) (slot (80 * 1260) 9 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `21`, even sector. -/
def evenOutLitP21N4 : ℕ := precomputed% 6400 0x5c89de87655a5be7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP21) (slot (80 * 1257) 9 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N4 : oddOut 21 4 = oddOutLitP21N4 ∧
    evenOut 21 4 = evenOutLitP21N4 := by
  have h0 := oddGramNodesP21_spec 8
  have h1 := oddGramNodesP21_spec 9
  have h2 := evenGramNodesP21_spec 8
  have h3 := evenGramNodesP21_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N4 : slot 128 (25 * (25 + 1)) (oddOut 21 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 4) = 1 := by
  rw [gramOutP21N4.1, gramOutP21N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `21`, odd sector. -/
def oddOutLitP21N5 : ℕ := precomputed% 10816 0xa285b7f5e3f82501
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP21) (slot (80 * 1260) 11 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `21`, even sector. -/
def evenOutLitP21N5 : ℕ := precomputed% 6400 0x348534baad5cad8e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP21) (slot (80 * 1257) 11 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N5 : oddOut 21 5 = oddOutLitP21N5 ∧
    evenOut 21 5 = evenOutLitP21N5 := by
  have h0 := oddGramNodesP21_spec 10
  have h1 := oddGramNodesP21_spec 11
  have h2 := evenGramNodesP21_spec 10
  have h3 := evenGramNodesP21_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N5 : slot 128 (25 * (25 + 1)) (oddOut 21 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 5) = 1 := by
  rw [gramOutP21N5.1, gramOutP21N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `21`, odd sector. -/
def oddOutLitP21N6 : ℕ := precomputed% 10816 0xf7b7e428b024d2ad
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP21) (slot (80 * 1260) 13 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `21`, even sector. -/
def evenOutLitP21N6 : ℕ := precomputed% 6400 0x0a153eda33f39ff1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP21) (slot (80 * 1257) 13 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N6 : oddOut 21 6 = oddOutLitP21N6 ∧
    evenOut 21 6 = evenOutLitP21N6 := by
  have h0 := oddGramNodesP21_spec 12
  have h1 := oddGramNodesP21_spec 13
  have h2 := evenGramNodesP21_spec 12
  have h3 := evenGramNodesP21_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N6 : slot 128 (25 * (25 + 1)) (oddOut 21 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 6) = 1 := by
  rw [gramOutP21N6.1, gramOutP21N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `21`, odd sector. -/
def oddOutLitP21N7 : ℕ := precomputed% 10816 0x73d8c526c93d1e25
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP21) (slot (80 * 1260) 15 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `21`, even sector. -/
def evenOutLitP21N7 : ℕ := precomputed% 6400 0xce6fce3e9c05e3c0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP21) (slot (80 * 1257) 15 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N7 : oddOut 21 7 = oddOutLitP21N7 ∧
    evenOut 21 7 = evenOutLitP21N7 := by
  have h0 := oddGramNodesP21_spec 14
  have h1 := oddGramNodesP21_spec 15
  have h2 := evenGramNodesP21_spec 14
  have h3 := evenGramNodesP21_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N7 : slot 128 (25 * (25 + 1)) (oddOut 21 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 7) = 1 := by
  rw [gramOutP21N7.1, gramOutP21N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `21`, odd sector, plus the
bias. -/
def oddSumLitP21B1 : ℕ := precomputed% 20800 0xb5ad66e5e71ac5ee
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 4 : ℤ) * pairsWide 650 oddOutLitP21N4)
      ((gramNodeWeight 21 5 : ℤ) * pairsWide 650 oddOutLitP21N5))
      ((gramNodeWeight 21 6 : ℤ) * pairsWide 650 oddOutLitP21N6))
      ((gramNodeWeight 21 7 : ℤ) * pairsWide 650 oddOutLitP21N7))
    (zBias 256 650)))

/-- On panel `21`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP21B1 : (oddSumLitP21B1 : ℤ) =
    (gramNodeWeight 21 4 : ℤ) * pairsWide 650 (oddOut 21 4) +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 650 (oddOut 21 5) +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 650 (oddOut 21 6) +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 650 (oddOut 21 7) + zBias 256 650 := by
  rw [gramOutP21N4.1, gramOutP21N5.1, gramOutP21N6.1, gramOutP21N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `21`, even sector, plus the
bias. -/
def evenSumLitP21B1 : ℕ := precomputed% 12160 0x59658cccc1719bcc
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 4 : ℤ) * pairsWide 380 evenOutLitP21N4)
      ((gramNodeWeight 21 5 : ℤ) * pairsWide 380 evenOutLitP21N5))
      ((gramNodeWeight 21 6 : ℤ) * pairsWide 380 evenOutLitP21N6))
      ((gramNodeWeight 21 7 : ℤ) * pairsWide 380 evenOutLitP21N7))
    (zBias 256 380)))

/-- On panel `21`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP21B1 : (evenSumLitP21B1 : ℤ) =
    (gramNodeWeight 21 4 : ℤ) * pairsWide 380 (evenOut 21 4) +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 380 (evenOut 21 5) +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 380 (evenOut 21 6) +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 380 (evenOut 21 7) + zBias 256 380 := by
  rw [gramOutP21N4.2, gramOutP21N5.2, gramOutP21N6.2, gramOutP21N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
