/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `3`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `3`, odd sector. -/
def oddOutLitP3N8 : ℕ := precomputed% 10816 0x17dc3ded601a941a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP3) (slot (80 * 1260) 17 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `3`, even sector. -/
def evenOutLitP3N8 : ℕ := precomputed% 6400 0x76de43d6f35b18af
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP3) (slot (80 * 1257) 17 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N8 : oddOut 3 8 = oddOutLitP3N8 ∧
    evenOut 3 8 = evenOutLitP3N8 := by
  have h0 := oddGramNodesP3_spec 16
  have h1 := oddGramNodesP3_spec 17
  have h2 := evenGramNodesP3_spec 16
  have h3 := evenGramNodesP3_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N8 : slot 128 (25 * (25 + 1)) (oddOut 3 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 8) = 1 := by
  rw [gramOutP3N8.1, gramOutP3N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `3`, odd sector. -/
def oddOutLitP3N9 : ℕ := precomputed% 10816 0x3ca535304bea6e73
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP3) (slot (80 * 1260) 19 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `3`, even sector. -/
def evenOutLitP3N9 : ℕ := precomputed% 6400 0x9ecd5e9c4549f27d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP3) (slot (80 * 1257) 19 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N9 : oddOut 3 9 = oddOutLitP3N9 ∧
    evenOut 3 9 = evenOutLitP3N9 := by
  have h0 := oddGramNodesP3_spec 18
  have h1 := oddGramNodesP3_spec 19
  have h2 := evenGramNodesP3_spec 18
  have h3 := evenGramNodesP3_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N9 : slot 128 (25 * (25 + 1)) (oddOut 3 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 9) = 1 := by
  rw [gramOutP3N9.1, gramOutP3N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `3`, odd sector. -/
def oddOutLitP3N10 : ℕ := precomputed% 10816 0xd2e742ab89a932c5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP3) (slot (80 * 1260) 21 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `3`, even sector. -/
def evenOutLitP3N10 : ℕ := precomputed% 6400 0x0f47537934a43078
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP3) (slot (80 * 1257) 21 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N10 : oddOut 3 10 = oddOutLitP3N10 ∧
    evenOut 3 10 = evenOutLitP3N10 := by
  have h0 := oddGramNodesP3_spec 20
  have h1 := oddGramNodesP3_spec 21
  have h2 := evenGramNodesP3_spec 20
  have h3 := evenGramNodesP3_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N10 : slot 128 (25 * (25 + 1)) (oddOut 3 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 10) = 1 := by
  rw [gramOutP3N10.1, gramOutP3N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `3`, odd sector. -/
def oddOutLitP3N11 : ℕ := precomputed% 10816 0x8792a63a82a5b551
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP3) (slot (80 * 1260) 23 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `3`, even sector. -/
def evenOutLitP3N11 : ℕ := precomputed% 6400 0xf28f041ec5d2165f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP3) (slot (80 * 1257) 23 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N11 : oddOut 3 11 = oddOutLitP3N11 ∧
    evenOut 3 11 = evenOutLitP3N11 := by
  have h0 := oddGramNodesP3_spec 22
  have h1 := oddGramNodesP3_spec 23
  have h2 := evenGramNodesP3_spec 22
  have h3 := evenGramNodesP3_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N11 : slot 128 (25 * (25 + 1)) (oddOut 3 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 11) = 1 := by
  rw [gramOutP3N11.1, gramOutP3N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `3`, odd sector, plus the
bias. -/
def oddSumLitP3B2 : ℕ := precomputed% 20800 0x8d42bafccca56d33
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 8 : ℤ) * pairsWide 650 oddOutLitP3N8)
      ((gramNodeWeight 3 9 : ℤ) * pairsWide 650 oddOutLitP3N9))
      ((gramNodeWeight 3 10 : ℤ) * pairsWide 650 oddOutLitP3N10))
      ((gramNodeWeight 3 11 : ℤ) * pairsWide 650 oddOutLitP3N11))
    (zBias 256 650)))

/-- On panel `3`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP3B2 : (oddSumLitP3B2 : ℤ) =
    (gramNodeWeight 3 8 : ℤ) * pairsWide 650 (oddOut 3 8) +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 650 (oddOut 3 9) +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 650 (oddOut 3 10) +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 650 (oddOut 3 11) + zBias 256 650 := by
  rw [gramOutP3N8.1, gramOutP3N9.1, gramOutP3N10.1, gramOutP3N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `3`, even sector, plus the
bias. -/
def evenSumLitP3B2 : ℕ := precomputed% 12160 0xa20fe05b9623608e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 8 : ℤ) * pairsWide 380 evenOutLitP3N8)
      ((gramNodeWeight 3 9 : ℤ) * pairsWide 380 evenOutLitP3N9))
      ((gramNodeWeight 3 10 : ℤ) * pairsWide 380 evenOutLitP3N10))
      ((gramNodeWeight 3 11 : ℤ) * pairsWide 380 evenOutLitP3N11))
    (zBias 256 380)))

/-- On panel `3`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP3B2 : (evenSumLitP3B2 : ℤ) =
    (gramNodeWeight 3 8 : ℤ) * pairsWide 380 (evenOut 3 8) +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 380 (evenOut 3 9) +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 380 (evenOut 3 10) +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 380 (evenOut 3 11) + zBias 256 380 := by
  rw [gramOutP3N8.2, gramOutP3N9.2, gramOutP3N10.2, gramOutP3N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `3`, odd sector. -/
def oddOutLitP3N12 : ℕ := precomputed% 10816 0xdfb1a1171cb1f551
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP3) (slot (80 * 1260) 25 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `3`, even sector. -/
def evenOutLitP3N12 : ℕ := precomputed% 6400 0xf8189669ff3f2d3b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP3) (slot (80 * 1257) 25 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N12 : oddOut 3 12 = oddOutLitP3N12 ∧
    evenOut 3 12 = evenOutLitP3N12 := by
  have h0 := oddGramNodesP3_spec 24
  have h1 := oddGramNodesP3_spec 25
  have h2 := evenGramNodesP3_spec 24
  have h3 := evenGramNodesP3_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N12 : slot 128 (25 * (25 + 1)) (oddOut 3 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 12) = 1 := by
  rw [gramOutP3N12.1, gramOutP3N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `3`, odd sector. -/
def oddOutLitP3N13 : ℕ := precomputed% 10816 0x0b56e5c21987434b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP3) (slot (80 * 1260) 27 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `3`, even sector. -/
def evenOutLitP3N13 : ℕ := precomputed% 6400 0xc3a9f035fe6b0897
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP3) (slot (80 * 1257) 27 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N13 : oddOut 3 13 = oddOutLitP3N13 ∧
    evenOut 3 13 = evenOutLitP3N13 := by
  have h0 := oddGramNodesP3_spec 26
  have h1 := oddGramNodesP3_spec 27
  have h2 := evenGramNodesP3_spec 26
  have h3 := evenGramNodesP3_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N13 : slot 128 (25 * (25 + 1)) (oddOut 3 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 13) = 1 := by
  rw [gramOutP3N13.1, gramOutP3N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `3`, odd sector. -/
def oddOutLitP3N14 : ℕ := precomputed% 10816 0xb1a67fd5d4acd8f1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP3) (slot (80 * 1260) 29 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `3`, even sector. -/
def evenOutLitP3N14 : ℕ := precomputed% 6400 0x3c958f9e17baefa5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP3) (slot (80 * 1257) 29 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N14 : oddOut 3 14 = oddOutLitP3N14 ∧
    evenOut 3 14 = evenOutLitP3N14 := by
  have h0 := oddGramNodesP3_spec 28
  have h1 := oddGramNodesP3_spec 29
  have h2 := evenGramNodesP3_spec 28
  have h3 := evenGramNodesP3_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N14 : slot 128 (25 * (25 + 1)) (oddOut 3 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 14) = 1 := by
  rw [gramOutP3N14.1, gramOutP3N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `3`, odd sector. -/
def oddOutLitP3N15 : ℕ := precomputed% 10816 0xc806897ef0d69c8d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP3) (slot (80 * 1260) 31 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `3`, even sector. -/
def evenOutLitP3N15 : ℕ := precomputed% 6400 0x341a3ff189196609
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP3) (slot (80 * 1257) 31 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N15 : oddOut 3 15 = oddOutLitP3N15 ∧
    evenOut 3 15 = evenOutLitP3N15 := by
  have h0 := oddGramNodesP3_spec 30
  have h1 := oddGramNodesP3_spec 31
  have h2 := evenGramNodesP3_spec 30
  have h3 := evenGramNodesP3_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N15 : slot 128 (25 * (25 + 1)) (oddOut 3 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 15) = 1 := by
  rw [gramOutP3N15.1, gramOutP3N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `3`, odd sector, plus the
bias. -/
def oddSumLitP3B3 : ℕ := precomputed% 20800 0x4776e1a7a32a9cc0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 12 : ℤ) * pairsWide 650 oddOutLitP3N12)
      ((gramNodeWeight 3 13 : ℤ) * pairsWide 650 oddOutLitP3N13))
      ((gramNodeWeight 3 14 : ℤ) * pairsWide 650 oddOutLitP3N14))
      ((gramNodeWeight 3 15 : ℤ) * pairsWide 650 oddOutLitP3N15))
    (zBias 256 650)))

/-- On panel `3`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP3B3 : (oddSumLitP3B3 : ℤ) =
    (gramNodeWeight 3 12 : ℤ) * pairsWide 650 (oddOut 3 12) +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 650 (oddOut 3 13) +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 650 (oddOut 3 14) +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 650 (oddOut 3 15) + zBias 256 650 := by
  rw [gramOutP3N12.1, gramOutP3N13.1, gramOutP3N14.1, gramOutP3N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `3`, even sector, plus the
bias. -/
def evenSumLitP3B3 : ℕ := precomputed% 12160 0xc9d2e5ed3c8285fd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 12 : ℤ) * pairsWide 380 evenOutLitP3N12)
      ((gramNodeWeight 3 13 : ℤ) * pairsWide 380 evenOutLitP3N13))
      ((gramNodeWeight 3 14 : ℤ) * pairsWide 380 evenOutLitP3N14))
      ((gramNodeWeight 3 15 : ℤ) * pairsWide 380 evenOutLitP3N15))
    (zBias 256 380)))

/-- On panel `3`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP3B3 : (evenSumLitP3B3 : ℤ) =
    (gramNodeWeight 3 12 : ℤ) * pairsWide 380 (evenOut 3 12) +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 380 (evenOut 3 13) +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 380 (evenOut 3 14) +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 380 (evenOut 3 15) + zBias 256 380 := by
  rw [gramOutP3N12.2, gramOutP3N13.2, gramOutP3N14.2, gramOutP3N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
