/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `11`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `11`, odd sector. -/
def oddOutLitP11N0 : ℕ := precomputed% 10816 0x674f0bc8e1fca428
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP11) (slot (80 * 1260) 1 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `11`, even sector. -/
def evenOutLitP11N0 : ℕ := precomputed% 6400 0x1745861ee58d9834
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP11) (slot (80 * 1257) 1 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N0 : oddOut 11 0 = oddOutLitP11N0 ∧
    evenOut 11 0 = evenOutLitP11N0 := by
  have h0 := oddGramNodesP11_spec 0
  have h1 := oddGramNodesP11_spec 1
  have h2 := evenGramNodesP11_spec 0
  have h3 := evenGramNodesP11_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N0 : slot 128 (25 * (25 + 1)) (oddOut 11 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 0) = 1 := by
  rw [gramOutP11N0.1, gramOutP11N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `11`, odd sector. -/
def oddOutLitP11N1 : ℕ := precomputed% 10816 0xb9a91c4a0b6802f9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP11) (slot (80 * 1260) 3 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `11`, even sector. -/
def evenOutLitP11N1 : ℕ := precomputed% 6400 0x8954c6f534edcfd7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP11) (slot (80 * 1257) 3 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N1 : oddOut 11 1 = oddOutLitP11N1 ∧
    evenOut 11 1 = evenOutLitP11N1 := by
  have h0 := oddGramNodesP11_spec 2
  have h1 := oddGramNodesP11_spec 3
  have h2 := evenGramNodesP11_spec 2
  have h3 := evenGramNodesP11_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N1 : slot 128 (25 * (25 + 1)) (oddOut 11 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 1) = 1 := by
  rw [gramOutP11N1.1, gramOutP11N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `11`, odd sector. -/
def oddOutLitP11N2 : ℕ := precomputed% 10816 0x3434146606985f52
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP11) (slot (80 * 1260) 5 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `11`, even sector. -/
def evenOutLitP11N2 : ℕ := precomputed% 6400 0x5a4531a86b353c44
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP11) (slot (80 * 1257) 5 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N2 : oddOut 11 2 = oddOutLitP11N2 ∧
    evenOut 11 2 = evenOutLitP11N2 := by
  have h0 := oddGramNodesP11_spec 4
  have h1 := oddGramNodesP11_spec 5
  have h2 := evenGramNodesP11_spec 4
  have h3 := evenGramNodesP11_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N2 : slot 128 (25 * (25 + 1)) (oddOut 11 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 2) = 1 := by
  rw [gramOutP11N2.1, gramOutP11N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `11`, odd sector. -/
def oddOutLitP11N3 : ℕ := precomputed% 10816 0xafa81b46713e3993
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP11) (slot (80 * 1260) 7 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `11`, even sector. -/
def evenOutLitP11N3 : ℕ := precomputed% 6400 0xaca0bf003b7b453d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP11) (slot (80 * 1257) 7 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N3 : oddOut 11 3 = oddOutLitP11N3 ∧
    evenOut 11 3 = evenOutLitP11N3 := by
  have h0 := oddGramNodesP11_spec 6
  have h1 := oddGramNodesP11_spec 7
  have h2 := evenGramNodesP11_spec 6
  have h3 := evenGramNodesP11_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N3 : slot 128 (25 * (25 + 1)) (oddOut 11 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 3) = 1 := by
  rw [gramOutP11N3.1, gramOutP11N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B0 : ℕ := precomputed% 20800 0x666e45b3de0c05cc
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 0 : ℤ) * pairsWide 650 oddOutLitP11N0)
      ((gramNodeWeight 11 1 : ℤ) * pairsWide 650 oddOutLitP11N1))
      ((gramNodeWeight 11 2 : ℤ) * pairsWide 650 oddOutLitP11N2))
      ((gramNodeWeight 11 3 : ℤ) * pairsWide 650 oddOutLitP11N3))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B0 : (oddSumLitP11B0 : ℤ) =
    (gramNodeWeight 11 0 : ℤ) * pairsWide 650 (oddOut 11 0) +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 650 (oddOut 11 1) +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 650 (oddOut 11 2) +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 650 (oddOut 11 3) + zBias 256 650 := by
  rw [gramOutP11N0.1, gramOutP11N1.1, gramOutP11N2.1, gramOutP11N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B0 : ℕ := precomputed% 12160 0x25f86dad066d32b1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 0 : ℤ) * pairsWide 380 evenOutLitP11N0)
      ((gramNodeWeight 11 1 : ℤ) * pairsWide 380 evenOutLitP11N1))
      ((gramNodeWeight 11 2 : ℤ) * pairsWide 380 evenOutLitP11N2))
      ((gramNodeWeight 11 3 : ℤ) * pairsWide 380 evenOutLitP11N3))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B0 : (evenSumLitP11B0 : ℤ) =
    (gramNodeWeight 11 0 : ℤ) * pairsWide 380 (evenOut 11 0) +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 380 (evenOut 11 1) +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 380 (evenOut 11 2) +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 380 (evenOut 11 3) + zBias 256 380 := by
  rw [gramOutP11N0.2, gramOutP11N1.2, gramOutP11N2.2, gramOutP11N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `11`, odd sector. -/
def oddOutLitP11N4 : ℕ := precomputed% 10816 0x9005b265f16f619c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP11) (slot (80 * 1260) 9 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `11`, even sector. -/
def evenOutLitP11N4 : ℕ := precomputed% 6400 0x9c418bb479e8beec
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP11) (slot (80 * 1257) 9 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N4 : oddOut 11 4 = oddOutLitP11N4 ∧
    evenOut 11 4 = evenOutLitP11N4 := by
  have h0 := oddGramNodesP11_spec 8
  have h1 := oddGramNodesP11_spec 9
  have h2 := evenGramNodesP11_spec 8
  have h3 := evenGramNodesP11_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N4 : slot 128 (25 * (25 + 1)) (oddOut 11 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 4) = 1 := by
  rw [gramOutP11N4.1, gramOutP11N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `11`, odd sector. -/
def oddOutLitP11N5 : ℕ := precomputed% 10816 0xf11da7cb66b203e1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP11) (slot (80 * 1260) 11 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `11`, even sector. -/
def evenOutLitP11N5 : ℕ := precomputed% 6400 0xc708514006546d1f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP11) (slot (80 * 1257) 11 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N5 : oddOut 11 5 = oddOutLitP11N5 ∧
    evenOut 11 5 = evenOutLitP11N5 := by
  have h0 := oddGramNodesP11_spec 10
  have h1 := oddGramNodesP11_spec 11
  have h2 := evenGramNodesP11_spec 10
  have h3 := evenGramNodesP11_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N5 : slot 128 (25 * (25 + 1)) (oddOut 11 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 5) = 1 := by
  rw [gramOutP11N5.1, gramOutP11N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `11`, odd sector. -/
def oddOutLitP11N6 : ℕ := precomputed% 10816 0x1adb2096a0a7cbb5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP11) (slot (80 * 1260) 13 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `11`, even sector. -/
def evenOutLitP11N6 : ℕ := precomputed% 6400 0xe963540b80bd09a9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP11) (slot (80 * 1257) 13 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N6 : oddOut 11 6 = oddOutLitP11N6 ∧
    evenOut 11 6 = evenOutLitP11N6 := by
  have h0 := oddGramNodesP11_spec 12
  have h1 := oddGramNodesP11_spec 13
  have h2 := evenGramNodesP11_spec 12
  have h3 := evenGramNodesP11_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N6 : slot 128 (25 * (25 + 1)) (oddOut 11 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 6) = 1 := by
  rw [gramOutP11N6.1, gramOutP11N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `11`, odd sector. -/
def oddOutLitP11N7 : ℕ := precomputed% 10816 0xee1e61e48dcb7c80
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP11) (slot (80 * 1260) 15 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `11`, even sector. -/
def evenOutLitP11N7 : ℕ := precomputed% 6400 0x3fbca59a8d8671ea
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP11) (slot (80 * 1257) 15 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N7 : oddOut 11 7 = oddOutLitP11N7 ∧
    evenOut 11 7 = evenOutLitP11N7 := by
  have h0 := oddGramNodesP11_spec 14
  have h1 := oddGramNodesP11_spec 15
  have h2 := evenGramNodesP11_spec 14
  have h3 := evenGramNodesP11_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N7 : slot 128 (25 * (25 + 1)) (oddOut 11 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 7) = 1 := by
  rw [gramOutP11N7.1, gramOutP11N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B1 : ℕ := precomputed% 20800 0x4ab0ac78e9064177
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 4 : ℤ) * pairsWide 650 oddOutLitP11N4)
      ((gramNodeWeight 11 5 : ℤ) * pairsWide 650 oddOutLitP11N5))
      ((gramNodeWeight 11 6 : ℤ) * pairsWide 650 oddOutLitP11N6))
      ((gramNodeWeight 11 7 : ℤ) * pairsWide 650 oddOutLitP11N7))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B1 : (oddSumLitP11B1 : ℤ) =
    (gramNodeWeight 11 4 : ℤ) * pairsWide 650 (oddOut 11 4) +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 650 (oddOut 11 5) +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 650 (oddOut 11 6) +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 650 (oddOut 11 7) + zBias 256 650 := by
  rw [gramOutP11N4.1, gramOutP11N5.1, gramOutP11N6.1, gramOutP11N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B1 : ℕ := precomputed% 12160 0x81dbd0474dca18ad
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 4 : ℤ) * pairsWide 380 evenOutLitP11N4)
      ((gramNodeWeight 11 5 : ℤ) * pairsWide 380 evenOutLitP11N5))
      ((gramNodeWeight 11 6 : ℤ) * pairsWide 380 evenOutLitP11N6))
      ((gramNodeWeight 11 7 : ℤ) * pairsWide 380 evenOutLitP11N7))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B1 : (evenSumLitP11B1 : ℤ) =
    (gramNodeWeight 11 4 : ℤ) * pairsWide 380 (evenOut 11 4) +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 380 (evenOut 11 5) +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 380 (evenOut 11 6) +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 380 (evenOut 11 7) + zBias 256 380 := by
  rw [gramOutP11N4.2, gramOutP11N5.2, gramOutP11N6.2, gramOutP11N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
