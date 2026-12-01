/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `27`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `27`, odd sector. -/
def oddOutLitP27N8 : ℕ := precomputed% 10816 0x882e121a24a12c1a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP27) (slot (80 * 1260) 17 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `27`, even sector. -/
def evenOutLitP27N8 : ℕ := precomputed% 6400 0xe2a7dbaaaf0a1c94
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP27) (slot (80 * 1257) 17 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N8 : oddOut 27 8 = oddOutLitP27N8 ∧
    evenOut 27 8 = evenOutLitP27N8 := by
  have h0 := oddGramNodesP27_spec 16
  have h1 := oddGramNodesP27_spec 17
  have h2 := evenGramNodesP27_spec 16
  have h3 := evenGramNodesP27_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N8 : slot 128 (25 * (25 + 1)) (oddOut 27 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 8) = 1 := by
  rw [gramOutP27N8.1, gramOutP27N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `27`, odd sector. -/
def oddOutLitP27N9 : ℕ := precomputed% 10816 0x68bfc1cedb2cb800
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP27) (slot (80 * 1260) 19 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `27`, even sector. -/
def evenOutLitP27N9 : ℕ := precomputed% 6400 0xb9cb15edbafc2a1d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP27) (slot (80 * 1257) 19 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N9 : oddOut 27 9 = oddOutLitP27N9 ∧
    evenOut 27 9 = evenOutLitP27N9 := by
  have h0 := oddGramNodesP27_spec 18
  have h1 := oddGramNodesP27_spec 19
  have h2 := evenGramNodesP27_spec 18
  have h3 := evenGramNodesP27_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N9 : slot 128 (25 * (25 + 1)) (oddOut 27 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 9) = 1 := by
  rw [gramOutP27N9.1, gramOutP27N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `27`, odd sector. -/
def oddOutLitP27N10 : ℕ := precomputed% 10816 0xfa3e95e4da6ac6c6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP27) (slot (80 * 1260) 21 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `27`, even sector. -/
def evenOutLitP27N10 : ℕ := precomputed% 6400 0x298451ae4a471965
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP27) (slot (80 * 1257) 21 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N10 : oddOut 27 10 = oddOutLitP27N10 ∧
    evenOut 27 10 = evenOutLitP27N10 := by
  have h0 := oddGramNodesP27_spec 20
  have h1 := oddGramNodesP27_spec 21
  have h2 := evenGramNodesP27_spec 20
  have h3 := evenGramNodesP27_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N10 : slot 128 (25 * (25 + 1)) (oddOut 27 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 10) = 1 := by
  rw [gramOutP27N10.1, gramOutP27N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `27`, odd sector. -/
def oddOutLitP27N11 : ℕ := precomputed% 10816 0x6ddf6a7ac1ae23b9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP27) (slot (80 * 1260) 23 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `27`, even sector. -/
def evenOutLitP27N11 : ℕ := precomputed% 6400 0x12db96308445d093
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP27) (slot (80 * 1257) 23 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N11 : oddOut 27 11 = oddOutLitP27N11 ∧
    evenOut 27 11 = evenOutLitP27N11 := by
  have h0 := oddGramNodesP27_spec 22
  have h1 := oddGramNodesP27_spec 23
  have h2 := evenGramNodesP27_spec 22
  have h3 := evenGramNodesP27_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N11 : slot 128 (25 * (25 + 1)) (oddOut 27 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 11) = 1 := by
  rw [gramOutP27N11.1, gramOutP27N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `27`, odd sector, plus the
bias. -/
def oddSumLitP27B2 : ℕ := precomputed% 20800 0x3a163b73a7d69803
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 8 : ℤ) * pairsWide 650 oddOutLitP27N8)
      ((gramNodeWeight 27 9 : ℤ) * pairsWide 650 oddOutLitP27N9))
      ((gramNodeWeight 27 10 : ℤ) * pairsWide 650 oddOutLitP27N10))
      ((gramNodeWeight 27 11 : ℤ) * pairsWide 650 oddOutLitP27N11))
    (zBias 256 650)))

/-- On panel `27`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP27B2 : (oddSumLitP27B2 : ℤ) =
    (gramNodeWeight 27 8 : ℤ) * pairsWide 650 (oddOut 27 8) +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 650 (oddOut 27 9) +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 650 (oddOut 27 10) +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 650 (oddOut 27 11) + zBias 256 650 := by
  rw [gramOutP27N8.1, gramOutP27N9.1, gramOutP27N10.1, gramOutP27N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `27`, even sector, plus the
bias. -/
def evenSumLitP27B2 : ℕ := precomputed% 12160 0x067b894c1aaf7014
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 8 : ℤ) * pairsWide 380 evenOutLitP27N8)
      ((gramNodeWeight 27 9 : ℤ) * pairsWide 380 evenOutLitP27N9))
      ((gramNodeWeight 27 10 : ℤ) * pairsWide 380 evenOutLitP27N10))
      ((gramNodeWeight 27 11 : ℤ) * pairsWide 380 evenOutLitP27N11))
    (zBias 256 380)))

/-- On panel `27`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP27B2 : (evenSumLitP27B2 : ℤ) =
    (gramNodeWeight 27 8 : ℤ) * pairsWide 380 (evenOut 27 8) +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 380 (evenOut 27 9) +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 380 (evenOut 27 10) +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 380 (evenOut 27 11) + zBias 256 380 := by
  rw [gramOutP27N8.2, gramOutP27N9.2, gramOutP27N10.2, gramOutP27N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `27`, odd sector. -/
def oddOutLitP27N12 : ℕ := precomputed% 10816 0xf188ed7f4dd3f2bd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP27) (slot (80 * 1260) 25 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `27`, even sector. -/
def evenOutLitP27N12 : ℕ := precomputed% 6400 0x8823288422fd7e7a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP27) (slot (80 * 1257) 25 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N12 : oddOut 27 12 = oddOutLitP27N12 ∧
    evenOut 27 12 = evenOutLitP27N12 := by
  have h0 := oddGramNodesP27_spec 24
  have h1 := oddGramNodesP27_spec 25
  have h2 := evenGramNodesP27_spec 24
  have h3 := evenGramNodesP27_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N12 : slot 128 (25 * (25 + 1)) (oddOut 27 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 12) = 1 := by
  rw [gramOutP27N12.1, gramOutP27N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `27`, odd sector. -/
def oddOutLitP27N13 : ℕ := precomputed% 10816 0xaf55c3e614640fc7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP27) (slot (80 * 1260) 27 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `27`, even sector. -/
def evenOutLitP27N13 : ℕ := precomputed% 6400 0xf7cbbde5e3158203
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP27) (slot (80 * 1257) 27 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N13 : oddOut 27 13 = oddOutLitP27N13 ∧
    evenOut 27 13 = evenOutLitP27N13 := by
  have h0 := oddGramNodesP27_spec 26
  have h1 := oddGramNodesP27_spec 27
  have h2 := evenGramNodesP27_spec 26
  have h3 := evenGramNodesP27_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N13 : slot 128 (25 * (25 + 1)) (oddOut 27 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 13) = 1 := by
  rw [gramOutP27N13.1, gramOutP27N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `27`, odd sector. -/
def oddOutLitP27N14 : ℕ := precomputed% 10816 0xfbfb0d704da02d28
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP27) (slot (80 * 1260) 29 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `27`, even sector. -/
def evenOutLitP27N14 : ℕ := precomputed% 6400 0x4b44b7958dee4846
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP27) (slot (80 * 1257) 29 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N14 : oddOut 27 14 = oddOutLitP27N14 ∧
    evenOut 27 14 = evenOutLitP27N14 := by
  have h0 := oddGramNodesP27_spec 28
  have h1 := oddGramNodesP27_spec 29
  have h2 := evenGramNodesP27_spec 28
  have h3 := evenGramNodesP27_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N14 : slot 128 (25 * (25 + 1)) (oddOut 27 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 14) = 1 := by
  rw [gramOutP27N14.1, gramOutP27N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `27`, odd sector. -/
def oddOutLitP27N15 : ℕ := precomputed% 10816 0xd302ed94ca48506c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP27) (slot (80 * 1260) 31 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `27`, even sector. -/
def evenOutLitP27N15 : ℕ := precomputed% 6400 0xbd49a477701a5eaa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP27) (slot (80 * 1257) 31 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N15 : oddOut 27 15 = oddOutLitP27N15 ∧
    evenOut 27 15 = evenOutLitP27N15 := by
  have h0 := oddGramNodesP27_spec 30
  have h1 := oddGramNodesP27_spec 31
  have h2 := evenGramNodesP27_spec 30
  have h3 := evenGramNodesP27_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N15 : slot 128 (25 * (25 + 1)) (oddOut 27 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 15) = 1 := by
  rw [gramOutP27N15.1, gramOutP27N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `27`, odd sector, plus the
bias. -/
def oddSumLitP27B3 : ℕ := precomputed% 20800 0xf5a45160d7b2a497
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 12 : ℤ) * pairsWide 650 oddOutLitP27N12)
      ((gramNodeWeight 27 13 : ℤ) * pairsWide 650 oddOutLitP27N13))
      ((gramNodeWeight 27 14 : ℤ) * pairsWide 650 oddOutLitP27N14))
      ((gramNodeWeight 27 15 : ℤ) * pairsWide 650 oddOutLitP27N15))
    (zBias 256 650)))

/-- On panel `27`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP27B3 : (oddSumLitP27B3 : ℤ) =
    (gramNodeWeight 27 12 : ℤ) * pairsWide 650 (oddOut 27 12) +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 650 (oddOut 27 13) +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 650 (oddOut 27 14) +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 650 (oddOut 27 15) + zBias 256 650 := by
  rw [gramOutP27N12.1, gramOutP27N13.1, gramOutP27N14.1, gramOutP27N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `27`, even sector, plus the
bias. -/
def evenSumLitP27B3 : ℕ := precomputed% 12160 0x72400d29808d93af
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 12 : ℤ) * pairsWide 380 evenOutLitP27N12)
      ((gramNodeWeight 27 13 : ℤ) * pairsWide 380 evenOutLitP27N13))
      ((gramNodeWeight 27 14 : ℤ) * pairsWide 380 evenOutLitP27N14))
      ((gramNodeWeight 27 15 : ℤ) * pairsWide 380 evenOutLitP27N15))
    (zBias 256 380)))

/-- On panel `27`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP27B3 : (evenSumLitP27B3 : ℤ) =
    (gramNodeWeight 27 12 : ℤ) * pairsWide 380 (evenOut 27 12) +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 380 (evenOut 27 13) +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 380 (evenOut 27 14) +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 380 (evenOut 27 15) + zBias 256 380 := by
  rw [gramOutP27N12.2, gramOutP27N13.2, gramOutP27N14.2, gramOutP27N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
