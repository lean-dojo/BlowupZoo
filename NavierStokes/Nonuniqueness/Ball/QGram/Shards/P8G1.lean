/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `8`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `8`, odd sector. -/
def oddOutLitP8N8 : ℕ := precomputed% 10816 0xa178dfe239f43e13
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP8) (slot (80 * 1260) 17 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `8`, even sector. -/
def evenOutLitP8N8 : ℕ := precomputed% 6400 0x48e2b6271c0de2e8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP8) (slot (80 * 1257) 17 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N8 : oddOut 8 8 = oddOutLitP8N8 ∧
    evenOut 8 8 = evenOutLitP8N8 := by
  have h0 := oddGramNodesP8_spec 16
  have h1 := oddGramNodesP8_spec 17
  have h2 := evenGramNodesP8_spec 16
  have h3 := evenGramNodesP8_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N8 : slot 128 (25 * (25 + 1)) (oddOut 8 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 8) = 1 := by
  rw [gramOutP8N8.1, gramOutP8N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `8`, odd sector. -/
def oddOutLitP8N9 : ℕ := precomputed% 10816 0x3324ab132e8e82b7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP8) (slot (80 * 1260) 19 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `8`, even sector. -/
def evenOutLitP8N9 : ℕ := precomputed% 6400 0xe0ed9b1e375592a3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP8) (slot (80 * 1257) 19 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N9 : oddOut 8 9 = oddOutLitP8N9 ∧
    evenOut 8 9 = evenOutLitP8N9 := by
  have h0 := oddGramNodesP8_spec 18
  have h1 := oddGramNodesP8_spec 19
  have h2 := evenGramNodesP8_spec 18
  have h3 := evenGramNodesP8_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N9 : slot 128 (25 * (25 + 1)) (oddOut 8 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 9) = 1 := by
  rw [gramOutP8N9.1, gramOutP8N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `8`, odd sector. -/
def oddOutLitP8N10 : ℕ := precomputed% 10816 0x943d0730c813b19a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP8) (slot (80 * 1260) 21 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `8`, even sector. -/
def evenOutLitP8N10 : ℕ := precomputed% 6400 0xa8627cb5dc8eec89
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP8) (slot (80 * 1257) 21 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N10 : oddOut 8 10 = oddOutLitP8N10 ∧
    evenOut 8 10 = evenOutLitP8N10 := by
  have h0 := oddGramNodesP8_spec 20
  have h1 := oddGramNodesP8_spec 21
  have h2 := evenGramNodesP8_spec 20
  have h3 := evenGramNodesP8_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N10 : slot 128 (25 * (25 + 1)) (oddOut 8 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 10) = 1 := by
  rw [gramOutP8N10.1, gramOutP8N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `8`, odd sector. -/
def oddOutLitP8N11 : ℕ := precomputed% 10816 0x3fc277c7f621ff7e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP8) (slot (80 * 1260) 23 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `8`, even sector. -/
def evenOutLitP8N11 : ℕ := precomputed% 6400 0xdbaa38fa5bc8e0ac
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP8) (slot (80 * 1257) 23 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N11 : oddOut 8 11 = oddOutLitP8N11 ∧
    evenOut 8 11 = evenOutLitP8N11 := by
  have h0 := oddGramNodesP8_spec 22
  have h1 := oddGramNodesP8_spec 23
  have h2 := evenGramNodesP8_spec 22
  have h3 := evenGramNodesP8_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N11 : slot 128 (25 * (25 + 1)) (oddOut 8 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 11) = 1 := by
  rw [gramOutP8N11.1, gramOutP8N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B2 : ℕ := precomputed% 20800 0x51f17bd4761e4382
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 8 : ℤ) * pairsWide 650 oddOutLitP8N8)
      ((gramNodeWeight 8 9 : ℤ) * pairsWide 650 oddOutLitP8N9))
      ((gramNodeWeight 8 10 : ℤ) * pairsWide 650 oddOutLitP8N10))
      ((gramNodeWeight 8 11 : ℤ) * pairsWide 650 oddOutLitP8N11))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B2 : (oddSumLitP8B2 : ℤ) =
    (gramNodeWeight 8 8 : ℤ) * pairsWide 650 (oddOut 8 8) +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 650 (oddOut 8 9) +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 650 (oddOut 8 10) +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 650 (oddOut 8 11) + zBias 256 650 := by
  rw [gramOutP8N8.1, gramOutP8N9.1, gramOutP8N10.1, gramOutP8N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B2 : ℕ := precomputed% 12160 0xa5dbc398ee7501d7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 8 : ℤ) * pairsWide 380 evenOutLitP8N8)
      ((gramNodeWeight 8 9 : ℤ) * pairsWide 380 evenOutLitP8N9))
      ((gramNodeWeight 8 10 : ℤ) * pairsWide 380 evenOutLitP8N10))
      ((gramNodeWeight 8 11 : ℤ) * pairsWide 380 evenOutLitP8N11))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B2 : (evenSumLitP8B2 : ℤ) =
    (gramNodeWeight 8 8 : ℤ) * pairsWide 380 (evenOut 8 8) +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 380 (evenOut 8 9) +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 380 (evenOut 8 10) +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 380 (evenOut 8 11) + zBias 256 380 := by
  rw [gramOutP8N8.2, gramOutP8N9.2, gramOutP8N10.2, gramOutP8N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `8`, odd sector. -/
def oddOutLitP8N12 : ℕ := precomputed% 10816 0xd8c71961671194c2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP8) (slot (80 * 1260) 25 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `8`, even sector. -/
def evenOutLitP8N12 : ℕ := precomputed% 6400 0xd3894d54b304d578
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP8) (slot (80 * 1257) 25 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N12 : oddOut 8 12 = oddOutLitP8N12 ∧
    evenOut 8 12 = evenOutLitP8N12 := by
  have h0 := oddGramNodesP8_spec 24
  have h1 := oddGramNodesP8_spec 25
  have h2 := evenGramNodesP8_spec 24
  have h3 := evenGramNodesP8_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N12 : slot 128 (25 * (25 + 1)) (oddOut 8 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 12) = 1 := by
  rw [gramOutP8N12.1, gramOutP8N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `8`, odd sector. -/
def oddOutLitP8N13 : ℕ := precomputed% 10816 0x65ff5d337f4e85e8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP8) (slot (80 * 1260) 27 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `8`, even sector. -/
def evenOutLitP8N13 : ℕ := precomputed% 6400 0x3954003aaa636ca7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP8) (slot (80 * 1257) 27 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N13 : oddOut 8 13 = oddOutLitP8N13 ∧
    evenOut 8 13 = evenOutLitP8N13 := by
  have h0 := oddGramNodesP8_spec 26
  have h1 := oddGramNodesP8_spec 27
  have h2 := evenGramNodesP8_spec 26
  have h3 := evenGramNodesP8_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N13 : slot 128 (25 * (25 + 1)) (oddOut 8 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 13) = 1 := by
  rw [gramOutP8N13.1, gramOutP8N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `8`, odd sector. -/
def oddOutLitP8N14 : ℕ := precomputed% 10816 0xc2d45331286baca2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP8) (slot (80 * 1260) 29 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `8`, even sector. -/
def evenOutLitP8N14 : ℕ := precomputed% 6400 0xd363e651f4940fc4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP8) (slot (80 * 1257) 29 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N14 : oddOut 8 14 = oddOutLitP8N14 ∧
    evenOut 8 14 = evenOutLitP8N14 := by
  have h0 := oddGramNodesP8_spec 28
  have h1 := oddGramNodesP8_spec 29
  have h2 := evenGramNodesP8_spec 28
  have h3 := evenGramNodesP8_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N14 : slot 128 (25 * (25 + 1)) (oddOut 8 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 14) = 1 := by
  rw [gramOutP8N14.1, gramOutP8N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `8`, odd sector. -/
def oddOutLitP8N15 : ℕ := precomputed% 10816 0xd90e7ff09193d745
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP8) (slot (80 * 1260) 31 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `8`, even sector. -/
def evenOutLitP8N15 : ℕ := precomputed% 6400 0x258a102d7b3a4111
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP8) (slot (80 * 1257) 31 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N15 : oddOut 8 15 = oddOutLitP8N15 ∧
    evenOut 8 15 = evenOutLitP8N15 := by
  have h0 := oddGramNodesP8_spec 30
  have h1 := oddGramNodesP8_spec 31
  have h2 := evenGramNodesP8_spec 30
  have h3 := evenGramNodesP8_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N15 : slot 128 (25 * (25 + 1)) (oddOut 8 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 15) = 1 := by
  rw [gramOutP8N15.1, gramOutP8N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B3 : ℕ := precomputed% 20800 0x66633551a6b67f66
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 12 : ℤ) * pairsWide 650 oddOutLitP8N12)
      ((gramNodeWeight 8 13 : ℤ) * pairsWide 650 oddOutLitP8N13))
      ((gramNodeWeight 8 14 : ℤ) * pairsWide 650 oddOutLitP8N14))
      ((gramNodeWeight 8 15 : ℤ) * pairsWide 650 oddOutLitP8N15))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B3 : (oddSumLitP8B3 : ℤ) =
    (gramNodeWeight 8 12 : ℤ) * pairsWide 650 (oddOut 8 12) +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 650 (oddOut 8 13) +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 650 (oddOut 8 14) +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 650 (oddOut 8 15) + zBias 256 650 := by
  rw [gramOutP8N12.1, gramOutP8N13.1, gramOutP8N14.1, gramOutP8N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B3 : ℕ := precomputed% 12160 0x6532ec94fadc5dd7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 12 : ℤ) * pairsWide 380 evenOutLitP8N12)
      ((gramNodeWeight 8 13 : ℤ) * pairsWide 380 evenOutLitP8N13))
      ((gramNodeWeight 8 14 : ℤ) * pairsWide 380 evenOutLitP8N14))
      ((gramNodeWeight 8 15 : ℤ) * pairsWide 380 evenOutLitP8N15))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B3 : (evenSumLitP8B3 : ℤ) =
    (gramNodeWeight 8 12 : ℤ) * pairsWide 380 (evenOut 8 12) +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 380 (evenOut 8 13) +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 380 (evenOut 8 14) +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 380 (evenOut 8 15) + zBias 256 380 := by
  rw [gramOutP8N12.2, gramOutP8N13.2, gramOutP8N14.2, gramOutP8N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
