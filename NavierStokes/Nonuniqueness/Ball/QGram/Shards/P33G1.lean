/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `33`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `33`, odd sector. -/
def oddOutLitP33N8 : ℕ := precomputed% 10816 0x1aa0b27a3b8e8562
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP33) (slot (80 * 1260) 17 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `33`, even sector. -/
def evenOutLitP33N8 : ℕ := precomputed% 6400 0x20ea0f2604d38060
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP33) (slot (80 * 1257) 17 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N8 : oddOut 33 8 = oddOutLitP33N8 ∧
    evenOut 33 8 = evenOutLitP33N8 := by
  have h0 := oddGramNodesP33_spec 16
  have h1 := oddGramNodesP33_spec 17
  have h2 := evenGramNodesP33_spec 16
  have h3 := evenGramNodesP33_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N8 : slot 128 (25 * (25 + 1)) (oddOut 33 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 8) = 1 := by
  rw [gramOutP33N8.1, gramOutP33N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `33`, odd sector. -/
def oddOutLitP33N9 : ℕ := precomputed% 10816 0x8e6b4fdb87d249ef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP33) (slot (80 * 1260) 19 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `33`, even sector. -/
def evenOutLitP33N9 : ℕ := precomputed% 6400 0xecbcf53e2697524f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP33) (slot (80 * 1257) 19 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N9 : oddOut 33 9 = oddOutLitP33N9 ∧
    evenOut 33 9 = evenOutLitP33N9 := by
  have h0 := oddGramNodesP33_spec 18
  have h1 := oddGramNodesP33_spec 19
  have h2 := evenGramNodesP33_spec 18
  have h3 := evenGramNodesP33_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N9 : slot 128 (25 * (25 + 1)) (oddOut 33 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 9) = 1 := by
  rw [gramOutP33N9.1, gramOutP33N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `33`, odd sector. -/
def oddOutLitP33N10 : ℕ := precomputed% 10816 0x96ef96e89f8c5ba1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP33) (slot (80 * 1260) 21 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `33`, even sector. -/
def evenOutLitP33N10 : ℕ := precomputed% 6400 0x6490331c8d8af9e7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP33) (slot (80 * 1257) 21 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N10 : oddOut 33 10 = oddOutLitP33N10 ∧
    evenOut 33 10 = evenOutLitP33N10 := by
  have h0 := oddGramNodesP33_spec 20
  have h1 := oddGramNodesP33_spec 21
  have h2 := evenGramNodesP33_spec 20
  have h3 := evenGramNodesP33_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N10 : slot 128 (25 * (25 + 1)) (oddOut 33 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 10) = 1 := by
  rw [gramOutP33N10.1, gramOutP33N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `33`, odd sector. -/
def oddOutLitP33N11 : ℕ := precomputed% 10816 0x7ac2a4425d43e10a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP33) (slot (80 * 1260) 23 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `33`, even sector. -/
def evenOutLitP33N11 : ℕ := precomputed% 6400 0x93ac1b4894042d97
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP33) (slot (80 * 1257) 23 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N11 : oddOut 33 11 = oddOutLitP33N11 ∧
    evenOut 33 11 = evenOutLitP33N11 := by
  have h0 := oddGramNodesP33_spec 22
  have h1 := oddGramNodesP33_spec 23
  have h2 := evenGramNodesP33_spec 22
  have h3 := evenGramNodesP33_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N11 : slot 128 (25 * (25 + 1)) (oddOut 33 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 11) = 1 := by
  rw [gramOutP33N11.1, gramOutP33N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B2 : ℕ := precomputed% 20800 0x32435a10aa4cf469
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 8 : ℤ) * pairsWide 650 oddOutLitP33N8)
      ((gramNodeWeight 33 9 : ℤ) * pairsWide 650 oddOutLitP33N9))
      ((gramNodeWeight 33 10 : ℤ) * pairsWide 650 oddOutLitP33N10))
      ((gramNodeWeight 33 11 : ℤ) * pairsWide 650 oddOutLitP33N11))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B2 : (oddSumLitP33B2 : ℤ) =
    (gramNodeWeight 33 8 : ℤ) * pairsWide 650 (oddOut 33 8) +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 650 (oddOut 33 9) +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 650 (oddOut 33 10) +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 650 (oddOut 33 11) + zBias 256 650 := by
  rw [gramOutP33N8.1, gramOutP33N9.1, gramOutP33N10.1, gramOutP33N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B2 : ℕ := precomputed% 12160 0x64885a9385b5b148
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 8 : ℤ) * pairsWide 380 evenOutLitP33N8)
      ((gramNodeWeight 33 9 : ℤ) * pairsWide 380 evenOutLitP33N9))
      ((gramNodeWeight 33 10 : ℤ) * pairsWide 380 evenOutLitP33N10))
      ((gramNodeWeight 33 11 : ℤ) * pairsWide 380 evenOutLitP33N11))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B2 : (evenSumLitP33B2 : ℤ) =
    (gramNodeWeight 33 8 : ℤ) * pairsWide 380 (evenOut 33 8) +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 380 (evenOut 33 9) +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 380 (evenOut 33 10) +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 380 (evenOut 33 11) + zBias 256 380 := by
  rw [gramOutP33N8.2, gramOutP33N9.2, gramOutP33N10.2, gramOutP33N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `33`, odd sector. -/
def oddOutLitP33N12 : ℕ := precomputed% 10816 0x079547c4ff59a029
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP33) (slot (80 * 1260) 25 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `33`, even sector. -/
def evenOutLitP33N12 : ℕ := precomputed% 6400 0xed5729aea8fb963d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP33) (slot (80 * 1257) 25 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N12 : oddOut 33 12 = oddOutLitP33N12 ∧
    evenOut 33 12 = evenOutLitP33N12 := by
  have h0 := oddGramNodesP33_spec 24
  have h1 := oddGramNodesP33_spec 25
  have h2 := evenGramNodesP33_spec 24
  have h3 := evenGramNodesP33_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N12 : slot 128 (25 * (25 + 1)) (oddOut 33 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 12) = 1 := by
  rw [gramOutP33N12.1, gramOutP33N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `33`, odd sector. -/
def oddOutLitP33N13 : ℕ := precomputed% 10816 0xc74b0829baef4ab9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP33) (slot (80 * 1260) 27 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `33`, even sector. -/
def evenOutLitP33N13 : ℕ := precomputed% 6400 0xa87c66dfad3494e0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP33) (slot (80 * 1257) 27 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N13 : oddOut 33 13 = oddOutLitP33N13 ∧
    evenOut 33 13 = evenOutLitP33N13 := by
  have h0 := oddGramNodesP33_spec 26
  have h1 := oddGramNodesP33_spec 27
  have h2 := evenGramNodesP33_spec 26
  have h3 := evenGramNodesP33_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N13 : slot 128 (25 * (25 + 1)) (oddOut 33 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 13) = 1 := by
  rw [gramOutP33N13.1, gramOutP33N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `33`, odd sector. -/
def oddOutLitP33N14 : ℕ := precomputed% 10816 0x45e14fbe72ffa56b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP33) (slot (80 * 1260) 29 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `33`, even sector. -/
def evenOutLitP33N14 : ℕ := precomputed% 6400 0xc0938ec8cbb64f43
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP33) (slot (80 * 1257) 29 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N14 : oddOut 33 14 = oddOutLitP33N14 ∧
    evenOut 33 14 = evenOutLitP33N14 := by
  have h0 := oddGramNodesP33_spec 28
  have h1 := oddGramNodesP33_spec 29
  have h2 := evenGramNodesP33_spec 28
  have h3 := evenGramNodesP33_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N14 : slot 128 (25 * (25 + 1)) (oddOut 33 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 14) = 1 := by
  rw [gramOutP33N14.1, gramOutP33N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `33`, odd sector. -/
def oddOutLitP33N15 : ℕ := precomputed% 10816 0xa8ed9f064e280f5c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP33) (slot (80 * 1260) 31 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `33`, even sector. -/
def evenOutLitP33N15 : ℕ := precomputed% 6400 0x85d7ddafcc2cb0cb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP33) (slot (80 * 1257) 31 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N15 : oddOut 33 15 = oddOutLitP33N15 ∧
    evenOut 33 15 = evenOutLitP33N15 := by
  have h0 := oddGramNodesP33_spec 30
  have h1 := oddGramNodesP33_spec 31
  have h2 := evenGramNodesP33_spec 30
  have h3 := evenGramNodesP33_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N15 : slot 128 (25 * (25 + 1)) (oddOut 33 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 15) = 1 := by
  rw [gramOutP33N15.1, gramOutP33N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B3 : ℕ := precomputed% 20800 0xf0a76d9de530e6cc
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 12 : ℤ) * pairsWide 650 oddOutLitP33N12)
      ((gramNodeWeight 33 13 : ℤ) * pairsWide 650 oddOutLitP33N13))
      ((gramNodeWeight 33 14 : ℤ) * pairsWide 650 oddOutLitP33N14))
      ((gramNodeWeight 33 15 : ℤ) * pairsWide 650 oddOutLitP33N15))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B3 : (oddSumLitP33B3 : ℤ) =
    (gramNodeWeight 33 12 : ℤ) * pairsWide 650 (oddOut 33 12) +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 650 (oddOut 33 13) +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 650 (oddOut 33 14) +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 650 (oddOut 33 15) + zBias 256 650 := by
  rw [gramOutP33N12.1, gramOutP33N13.1, gramOutP33N14.1, gramOutP33N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B3 : ℕ := precomputed% 12160 0x8ecb68c9ffff1328
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 12 : ℤ) * pairsWide 380 evenOutLitP33N12)
      ((gramNodeWeight 33 13 : ℤ) * pairsWide 380 evenOutLitP33N13))
      ((gramNodeWeight 33 14 : ℤ) * pairsWide 380 evenOutLitP33N14))
      ((gramNodeWeight 33 15 : ℤ) * pairsWide 380 evenOutLitP33N15))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B3 : (evenSumLitP33B3 : ℤ) =
    (gramNodeWeight 33 12 : ℤ) * pairsWide 380 (evenOut 33 12) +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 380 (evenOut 33 13) +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 380 (evenOut 33 14) +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 380 (evenOut 33 15) + zBias 256 380 := by
  rw [gramOutP33N12.2, gramOutP33N13.2, gramOutP33N14.2, gramOutP33N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
