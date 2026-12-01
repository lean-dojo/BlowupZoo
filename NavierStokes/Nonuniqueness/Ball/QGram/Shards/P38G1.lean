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
# The Gram kernel at nodes `8`, …, `15` of panel `38`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `38`, odd sector. -/
def oddOutLitP38N8 : ℕ := precomputed% 10816 0xb47af45946817a6c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP38) (slot (80 * 1260) 17 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `38`, even sector. -/
def evenOutLitP38N8 : ℕ := precomputed% 6400 0xb87638da2847013c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP38) (slot (80 * 1257) 17 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N8 : oddOut 38 8 = oddOutLitP38N8 ∧
    evenOut 38 8 = evenOutLitP38N8 := by
  have h0 := oddGramNodesP38_spec 16
  have h1 := oddGramNodesP38_spec 17
  have h2 := evenGramNodesP38_spec 16
  have h3 := evenGramNodesP38_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N8 : slot 128 (25 * (25 + 1)) (oddOut 38 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 8) = 1 := by
  rw [gramOutP38N8.1, gramOutP38N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `38`, odd sector. -/
def oddOutLitP38N9 : ℕ := precomputed% 10816 0x796c5dbe61a8c4a1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP38) (slot (80 * 1260) 19 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `38`, even sector. -/
def evenOutLitP38N9 : ℕ := precomputed% 6400 0x25bdc4d5bdb0c660
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP38) (slot (80 * 1257) 19 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N9 : oddOut 38 9 = oddOutLitP38N9 ∧
    evenOut 38 9 = evenOutLitP38N9 := by
  have h0 := oddGramNodesP38_spec 18
  have h1 := oddGramNodesP38_spec 19
  have h2 := evenGramNodesP38_spec 18
  have h3 := evenGramNodesP38_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N9 : slot 128 (25 * (25 + 1)) (oddOut 38 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 9) = 1 := by
  rw [gramOutP38N9.1, gramOutP38N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `38`, odd sector. -/
def oddOutLitP38N10 : ℕ := precomputed% 10816 0xb085e7babdcc4264
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP38) (slot (80 * 1260) 21 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `38`, even sector. -/
def evenOutLitP38N10 : ℕ := precomputed% 6400 0x829a6faae5407cc2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP38) (slot (80 * 1257) 21 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N10 : oddOut 38 10 = oddOutLitP38N10 ∧
    evenOut 38 10 = evenOutLitP38N10 := by
  have h0 := oddGramNodesP38_spec 20
  have h1 := oddGramNodesP38_spec 21
  have h2 := evenGramNodesP38_spec 20
  have h3 := evenGramNodesP38_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N10 : slot 128 (25 * (25 + 1)) (oddOut 38 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 10) = 1 := by
  rw [gramOutP38N10.1, gramOutP38N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `38`, odd sector. -/
def oddOutLitP38N11 : ℕ := precomputed% 10816 0x7e7a21c6c4ec48d3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP38) (slot (80 * 1260) 23 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `38`, even sector. -/
def evenOutLitP38N11 : ℕ := precomputed% 6400 0x7077751ae5d9eb4a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP38) (slot (80 * 1257) 23 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N11 : oddOut 38 11 = oddOutLitP38N11 ∧
    evenOut 38 11 = evenOutLitP38N11 := by
  have h0 := oddGramNodesP38_spec 22
  have h1 := oddGramNodesP38_spec 23
  have h2 := evenGramNodesP38_spec 22
  have h3 := evenGramNodesP38_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N11 : slot 128 (25 * (25 + 1)) (oddOut 38 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 11) = 1 := by
  rw [gramOutP38N11.1, gramOutP38N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B2 : ℕ := precomputed% 20800 0x9d555a9527097208
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 8 : ℤ) * pairsWide 650 oddOutLitP38N8)
      ((gramNodeWeight 38 9 : ℤ) * pairsWide 650 oddOutLitP38N9))
      ((gramNodeWeight 38 10 : ℤ) * pairsWide 650 oddOutLitP38N10))
      ((gramNodeWeight 38 11 : ℤ) * pairsWide 650 oddOutLitP38N11))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B2 : (oddSumLitP38B2 : ℤ) =
    (gramNodeWeight 38 8 : ℤ) * pairsWide 650 (oddOut 38 8) +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 650 (oddOut 38 9) +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 650 (oddOut 38 10) +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 650 (oddOut 38 11) + zBias 256 650 := by
  rw [gramOutP38N8.1, gramOutP38N9.1, gramOutP38N10.1, gramOutP38N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B2 : ℕ := precomputed% 12160 0x5f922eb263c7d0e4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 8 : ℤ) * pairsWide 380 evenOutLitP38N8)
      ((gramNodeWeight 38 9 : ℤ) * pairsWide 380 evenOutLitP38N9))
      ((gramNodeWeight 38 10 : ℤ) * pairsWide 380 evenOutLitP38N10))
      ((gramNodeWeight 38 11 : ℤ) * pairsWide 380 evenOutLitP38N11))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B2 : (evenSumLitP38B2 : ℤ) =
    (gramNodeWeight 38 8 : ℤ) * pairsWide 380 (evenOut 38 8) +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 380 (evenOut 38 9) +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 380 (evenOut 38 10) +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 380 (evenOut 38 11) + zBias 256 380 := by
  rw [gramOutP38N8.2, gramOutP38N9.2, gramOutP38N10.2, gramOutP38N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `38`, odd sector. -/
def oddOutLitP38N12 : ℕ := precomputed% 10816 0xa9e68ab31a30843b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP38) (slot (80 * 1260) 25 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `38`, even sector. -/
def evenOutLitP38N12 : ℕ := precomputed% 6400 0xd52209ecc380269c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP38) (slot (80 * 1257) 25 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N12 : oddOut 38 12 = oddOutLitP38N12 ∧
    evenOut 38 12 = evenOutLitP38N12 := by
  have h0 := oddGramNodesP38_spec 24
  have h1 := oddGramNodesP38_spec 25
  have h2 := evenGramNodesP38_spec 24
  have h3 := evenGramNodesP38_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N12 : slot 128 (25 * (25 + 1)) (oddOut 38 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 12) = 1 := by
  rw [gramOutP38N12.1, gramOutP38N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `38`, odd sector. -/
def oddOutLitP38N13 : ℕ := precomputed% 10816 0xc733809138dc70dc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP38) (slot (80 * 1260) 27 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `38`, even sector. -/
def evenOutLitP38N13 : ℕ := precomputed% 6400 0xbddffa75afb232b1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP38) (slot (80 * 1257) 27 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N13 : oddOut 38 13 = oddOutLitP38N13 ∧
    evenOut 38 13 = evenOutLitP38N13 := by
  have h0 := oddGramNodesP38_spec 26
  have h1 := oddGramNodesP38_spec 27
  have h2 := evenGramNodesP38_spec 26
  have h3 := evenGramNodesP38_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N13 : slot 128 (25 * (25 + 1)) (oddOut 38 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 13) = 1 := by
  rw [gramOutP38N13.1, gramOutP38N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `38`, odd sector. -/
def oddOutLitP38N14 : ℕ := precomputed% 10816 0xbd5155940d9bd86f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP38) (slot (80 * 1260) 29 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `38`, even sector. -/
def evenOutLitP38N14 : ℕ := precomputed% 6400 0xc738e4515ec2a1da
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP38) (slot (80 * 1257) 29 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N14 : oddOut 38 14 = oddOutLitP38N14 ∧
    evenOut 38 14 = evenOutLitP38N14 := by
  have h0 := oddGramNodesP38_spec 28
  have h1 := oddGramNodesP38_spec 29
  have h2 := evenGramNodesP38_spec 28
  have h3 := evenGramNodesP38_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N14 : slot 128 (25 * (25 + 1)) (oddOut 38 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 14) = 1 := by
  rw [gramOutP38N14.1, gramOutP38N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `38`, odd sector. -/
def oddOutLitP38N15 : ℕ := precomputed% 10816 0xa4182df439af001e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP38) (slot (80 * 1260) 31 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `38`, even sector. -/
def evenOutLitP38N15 : ℕ := precomputed% 6400 0xebdc96fc1511bbae
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP38) (slot (80 * 1257) 31 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N15 : oddOut 38 15 = oddOutLitP38N15 ∧
    evenOut 38 15 = evenOutLitP38N15 := by
  have h0 := oddGramNodesP38_spec 30
  have h1 := oddGramNodesP38_spec 31
  have h2 := evenGramNodesP38_spec 30
  have h3 := evenGramNodesP38_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N15 : slot 128 (25 * (25 + 1)) (oddOut 38 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 15) = 1 := by
  rw [gramOutP38N15.1, gramOutP38N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B3 : ℕ := precomputed% 20800 0x49022126ec431a39
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 12 : ℤ) * pairsWide 650 oddOutLitP38N12)
      ((gramNodeWeight 38 13 : ℤ) * pairsWide 650 oddOutLitP38N13))
      ((gramNodeWeight 38 14 : ℤ) * pairsWide 650 oddOutLitP38N14))
      ((gramNodeWeight 38 15 : ℤ) * pairsWide 650 oddOutLitP38N15))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B3 : (oddSumLitP38B3 : ℤ) =
    (gramNodeWeight 38 12 : ℤ) * pairsWide 650 (oddOut 38 12) +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 650 (oddOut 38 13) +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 650 (oddOut 38 14) +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 650 (oddOut 38 15) + zBias 256 650 := by
  rw [gramOutP38N12.1, gramOutP38N13.1, gramOutP38N14.1, gramOutP38N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B3 : ℕ := precomputed% 12160 0x97775e7e7162fd93
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 12 : ℤ) * pairsWide 380 evenOutLitP38N12)
      ((gramNodeWeight 38 13 : ℤ) * pairsWide 380 evenOutLitP38N13))
      ((gramNodeWeight 38 14 : ℤ) * pairsWide 380 evenOutLitP38N14))
      ((gramNodeWeight 38 15 : ℤ) * pairsWide 380 evenOutLitP38N15))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B3 : (evenSumLitP38B3 : ℤ) =
    (gramNodeWeight 38 12 : ℤ) * pairsWide 380 (evenOut 38 12) +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 380 (evenOut 38 13) +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 380 (evenOut 38 14) +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 380 (evenOut 38 15) + zBias 256 380 := by
  rw [gramOutP38N12.2, gramOutP38N13.2, gramOutP38N14.2, gramOutP38N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
