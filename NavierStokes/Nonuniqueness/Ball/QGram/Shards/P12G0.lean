/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `12`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `12`, odd sector. -/
def oddOutLitP12N0 : ℕ := precomputed% 10816 0x8f0752807d4a0d30
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP12) (slot (80 * 1260) 1 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `12`, even sector. -/
def evenOutLitP12N0 : ℕ := precomputed% 6400 0x27beb811837c3a56
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP12) (slot (80 * 1257) 1 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N0 : oddOut 12 0 = oddOutLitP12N0 ∧
    evenOut 12 0 = evenOutLitP12N0 := by
  have h0 := oddGramNodesP12_spec 0
  have h1 := oddGramNodesP12_spec 1
  have h2 := evenGramNodesP12_spec 0
  have h3 := evenGramNodesP12_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N0 : slot 128 (25 * (25 + 1)) (oddOut 12 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 0) = 1 := by
  rw [gramOutP12N0.1, gramOutP12N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `12`, odd sector. -/
def oddOutLitP12N1 : ℕ := precomputed% 10816 0xa67c95d98c76b25f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP12) (slot (80 * 1260) 3 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `12`, even sector. -/
def evenOutLitP12N1 : ℕ := precomputed% 6400 0x8724ac78a105a1ef
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP12) (slot (80 * 1257) 3 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N1 : oddOut 12 1 = oddOutLitP12N1 ∧
    evenOut 12 1 = evenOutLitP12N1 := by
  have h0 := oddGramNodesP12_spec 2
  have h1 := oddGramNodesP12_spec 3
  have h2 := evenGramNodesP12_spec 2
  have h3 := evenGramNodesP12_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N1 : slot 128 (25 * (25 + 1)) (oddOut 12 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 1) = 1 := by
  rw [gramOutP12N1.1, gramOutP12N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `12`, odd sector. -/
def oddOutLitP12N2 : ℕ := precomputed% 10816 0x5dd1571efa4c18c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP12) (slot (80 * 1260) 5 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `12`, even sector. -/
def evenOutLitP12N2 : ℕ := precomputed% 6400 0xa61291068566a051
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP12) (slot (80 * 1257) 5 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N2 : oddOut 12 2 = oddOutLitP12N2 ∧
    evenOut 12 2 = evenOutLitP12N2 := by
  have h0 := oddGramNodesP12_spec 4
  have h1 := oddGramNodesP12_spec 5
  have h2 := evenGramNodesP12_spec 4
  have h3 := evenGramNodesP12_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N2 : slot 128 (25 * (25 + 1)) (oddOut 12 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 2) = 1 := by
  rw [gramOutP12N2.1, gramOutP12N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `12`, odd sector. -/
def oddOutLitP12N3 : ℕ := precomputed% 10816 0xca43dd3f931e839a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP12) (slot (80 * 1260) 7 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `12`, even sector. -/
def evenOutLitP12N3 : ℕ := precomputed% 6400 0xc6a26ec7b3a014ed
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP12) (slot (80 * 1257) 7 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N3 : oddOut 12 3 = oddOutLitP12N3 ∧
    evenOut 12 3 = evenOutLitP12N3 := by
  have h0 := oddGramNodesP12_spec 6
  have h1 := oddGramNodesP12_spec 7
  have h2 := evenGramNodesP12_spec 6
  have h3 := evenGramNodesP12_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N3 : slot 128 (25 * (25 + 1)) (oddOut 12 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 3) = 1 := by
  rw [gramOutP12N3.1, gramOutP12N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `12`, odd sector, plus the
bias. -/
def oddSumLitP12B0 : ℕ := precomputed% 20800 0x6049e388862f6d8f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 0 : ℤ) * pairsWide 650 oddOutLitP12N0)
      ((gramNodeWeight 12 1 : ℤ) * pairsWide 650 oddOutLitP12N1))
      ((gramNodeWeight 12 2 : ℤ) * pairsWide 650 oddOutLitP12N2))
      ((gramNodeWeight 12 3 : ℤ) * pairsWide 650 oddOutLitP12N3))
    (zBias 256 650)))

/-- On panel `12`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP12B0 : (oddSumLitP12B0 : ℤ) =
    (gramNodeWeight 12 0 : ℤ) * pairsWide 650 (oddOut 12 0) +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 650 (oddOut 12 1) +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 650 (oddOut 12 2) +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 650 (oddOut 12 3) + zBias 256 650 := by
  rw [gramOutP12N0.1, gramOutP12N1.1, gramOutP12N2.1, gramOutP12N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `12`, even sector, plus the
bias. -/
def evenSumLitP12B0 : ℕ := precomputed% 12160 0x223acc7d472b7014
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 0 : ℤ) * pairsWide 380 evenOutLitP12N0)
      ((gramNodeWeight 12 1 : ℤ) * pairsWide 380 evenOutLitP12N1))
      ((gramNodeWeight 12 2 : ℤ) * pairsWide 380 evenOutLitP12N2))
      ((gramNodeWeight 12 3 : ℤ) * pairsWide 380 evenOutLitP12N3))
    (zBias 256 380)))

/-- On panel `12`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP12B0 : (evenSumLitP12B0 : ℤ) =
    (gramNodeWeight 12 0 : ℤ) * pairsWide 380 (evenOut 12 0) +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 380 (evenOut 12 1) +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 380 (evenOut 12 2) +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 380 (evenOut 12 3) + zBias 256 380 := by
  rw [gramOutP12N0.2, gramOutP12N1.2, gramOutP12N2.2, gramOutP12N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `12`, odd sector. -/
def oddOutLitP12N4 : ℕ := precomputed% 10816 0x9a956ad6cf9f1068
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP12) (slot (80 * 1260) 9 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `12`, even sector. -/
def evenOutLitP12N4 : ℕ := precomputed% 6400 0xebf63394821e269c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP12) (slot (80 * 1257) 9 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N4 : oddOut 12 4 = oddOutLitP12N4 ∧
    evenOut 12 4 = evenOutLitP12N4 := by
  have h0 := oddGramNodesP12_spec 8
  have h1 := oddGramNodesP12_spec 9
  have h2 := evenGramNodesP12_spec 8
  have h3 := evenGramNodesP12_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N4 : slot 128 (25 * (25 + 1)) (oddOut 12 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 4) = 1 := by
  rw [gramOutP12N4.1, gramOutP12N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `12`, odd sector. -/
def oddOutLitP12N5 : ℕ := precomputed% 10816 0x044748126aeaae72
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP12) (slot (80 * 1260) 11 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `12`, even sector. -/
def evenOutLitP12N5 : ℕ := precomputed% 6400 0xdea7e06b533dacc1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP12) (slot (80 * 1257) 11 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N5 : oddOut 12 5 = oddOutLitP12N5 ∧
    evenOut 12 5 = evenOutLitP12N5 := by
  have h0 := oddGramNodesP12_spec 10
  have h1 := oddGramNodesP12_spec 11
  have h2 := evenGramNodesP12_spec 10
  have h3 := evenGramNodesP12_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N5 : slot 128 (25 * (25 + 1)) (oddOut 12 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 5) = 1 := by
  rw [gramOutP12N5.1, gramOutP12N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `12`, odd sector. -/
def oddOutLitP12N6 : ℕ := precomputed% 10816 0x1435687823a0cc96
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP12) (slot (80 * 1260) 13 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `12`, even sector. -/
def evenOutLitP12N6 : ℕ := precomputed% 6400 0x08817edabe562c1e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP12) (slot (80 * 1257) 13 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N6 : oddOut 12 6 = oddOutLitP12N6 ∧
    evenOut 12 6 = evenOutLitP12N6 := by
  have h0 := oddGramNodesP12_spec 12
  have h1 := oddGramNodesP12_spec 13
  have h2 := evenGramNodesP12_spec 12
  have h3 := evenGramNodesP12_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N6 : slot 128 (25 * (25 + 1)) (oddOut 12 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 6) = 1 := by
  rw [gramOutP12N6.1, gramOutP12N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `12`, odd sector. -/
def oddOutLitP12N7 : ℕ := precomputed% 10816 0x63d22a4a4091bb8f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP12) (slot (80 * 1260) 15 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `12`, even sector. -/
def evenOutLitP12N7 : ℕ := precomputed% 6400 0xc5b75f607c0b2dc6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP12) (slot (80 * 1257) 15 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N7 : oddOut 12 7 = oddOutLitP12N7 ∧
    evenOut 12 7 = evenOutLitP12N7 := by
  have h0 := oddGramNodesP12_spec 14
  have h1 := oddGramNodesP12_spec 15
  have h2 := evenGramNodesP12_spec 14
  have h3 := evenGramNodesP12_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N7 : slot 128 (25 * (25 + 1)) (oddOut 12 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 7) = 1 := by
  rw [gramOutP12N7.1, gramOutP12N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `12`, odd sector, plus the
bias. -/
def oddSumLitP12B1 : ℕ := precomputed% 20800 0x868c0d26fddb8919
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 4 : ℤ) * pairsWide 650 oddOutLitP12N4)
      ((gramNodeWeight 12 5 : ℤ) * pairsWide 650 oddOutLitP12N5))
      ((gramNodeWeight 12 6 : ℤ) * pairsWide 650 oddOutLitP12N6))
      ((gramNodeWeight 12 7 : ℤ) * pairsWide 650 oddOutLitP12N7))
    (zBias 256 650)))

/-- On panel `12`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP12B1 : (oddSumLitP12B1 : ℤ) =
    (gramNodeWeight 12 4 : ℤ) * pairsWide 650 (oddOut 12 4) +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 650 (oddOut 12 5) +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 650 (oddOut 12 6) +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 650 (oddOut 12 7) + zBias 256 650 := by
  rw [gramOutP12N4.1, gramOutP12N5.1, gramOutP12N6.1, gramOutP12N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `12`, even sector, plus the
bias. -/
def evenSumLitP12B1 : ℕ := precomputed% 12160 0xecb7b0f200669229
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 4 : ℤ) * pairsWide 380 evenOutLitP12N4)
      ((gramNodeWeight 12 5 : ℤ) * pairsWide 380 evenOutLitP12N5))
      ((gramNodeWeight 12 6 : ℤ) * pairsWide 380 evenOutLitP12N6))
      ((gramNodeWeight 12 7 : ℤ) * pairsWide 380 evenOutLitP12N7))
    (zBias 256 380)))

/-- On panel `12`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP12B1 : (evenSumLitP12B1 : ℤ) =
    (gramNodeWeight 12 4 : ℤ) * pairsWide 380 (evenOut 12 4) +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 380 (evenOut 12 5) +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 380 (evenOut 12 6) +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 380 (evenOut 12 7) + zBias 256 380 := by
  rw [gramOutP12N4.2, gramOutP12N5.2, gramOutP12N6.2, gramOutP12N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
