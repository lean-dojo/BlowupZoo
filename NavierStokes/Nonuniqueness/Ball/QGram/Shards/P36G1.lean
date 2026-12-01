/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `36`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `36`, odd sector. -/
def oddOutLitP36N8 : ℕ := precomputed% 10816 0x0e3084ddba50b48e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP36) (slot (80 * 1260) 17 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `36`, even sector. -/
def evenOutLitP36N8 : ℕ := precomputed% 6400 0x78e3d6bc3cf5be01
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP36) (slot (80 * 1257) 17 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N8 : oddOut 36 8 = oddOutLitP36N8 ∧
    evenOut 36 8 = evenOutLitP36N8 := by
  have h0 := oddGramNodesP36_spec 16
  have h1 := oddGramNodesP36_spec 17
  have h2 := evenGramNodesP36_spec 16
  have h3 := evenGramNodesP36_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N8 : slot 128 (25 * (25 + 1)) (oddOut 36 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 8) = 1 := by
  rw [gramOutP36N8.1, gramOutP36N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `36`, odd sector. -/
def oddOutLitP36N9 : ℕ := precomputed% 10816 0xf62aa6e19104c64e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP36) (slot (80 * 1260) 19 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `36`, even sector. -/
def evenOutLitP36N9 : ℕ := precomputed% 6400 0x936252ba60de79cf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP36) (slot (80 * 1257) 19 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N9 : oddOut 36 9 = oddOutLitP36N9 ∧
    evenOut 36 9 = evenOutLitP36N9 := by
  have h0 := oddGramNodesP36_spec 18
  have h1 := oddGramNodesP36_spec 19
  have h2 := evenGramNodesP36_spec 18
  have h3 := evenGramNodesP36_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N9 : slot 128 (25 * (25 + 1)) (oddOut 36 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 9) = 1 := by
  rw [gramOutP36N9.1, gramOutP36N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `36`, odd sector. -/
def oddOutLitP36N10 : ℕ := precomputed% 10816 0xa81a858e79c0b065
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP36) (slot (80 * 1260) 21 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `36`, even sector. -/
def evenOutLitP36N10 : ℕ := precomputed% 6400 0xb6fb4852ed4cce89
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP36) (slot (80 * 1257) 21 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N10 : oddOut 36 10 = oddOutLitP36N10 ∧
    evenOut 36 10 = evenOutLitP36N10 := by
  have h0 := oddGramNodesP36_spec 20
  have h1 := oddGramNodesP36_spec 21
  have h2 := evenGramNodesP36_spec 20
  have h3 := evenGramNodesP36_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N10 : slot 128 (25 * (25 + 1)) (oddOut 36 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 10) = 1 := by
  rw [gramOutP36N10.1, gramOutP36N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `36`, odd sector. -/
def oddOutLitP36N11 : ℕ := precomputed% 10816 0x6ac4973a5276a283
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP36) (slot (80 * 1260) 23 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `36`, even sector. -/
def evenOutLitP36N11 : ℕ := precomputed% 6400 0x434c30348d443e58
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP36) (slot (80 * 1257) 23 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N11 : oddOut 36 11 = oddOutLitP36N11 ∧
    evenOut 36 11 = evenOutLitP36N11 := by
  have h0 := oddGramNodesP36_spec 22
  have h1 := oddGramNodesP36_spec 23
  have h2 := evenGramNodesP36_spec 22
  have h3 := evenGramNodesP36_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N11 : slot 128 (25 * (25 + 1)) (oddOut 36 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 11) = 1 := by
  rw [gramOutP36N11.1, gramOutP36N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B2 : ℕ := precomputed% 20800 0x3f5f6de09234df3d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 8 : ℤ) * pairsWide 650 oddOutLitP36N8)
      ((gramNodeWeight 36 9 : ℤ) * pairsWide 650 oddOutLitP36N9))
      ((gramNodeWeight 36 10 : ℤ) * pairsWide 650 oddOutLitP36N10))
      ((gramNodeWeight 36 11 : ℤ) * pairsWide 650 oddOutLitP36N11))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B2 : (oddSumLitP36B2 : ℤ) =
    (gramNodeWeight 36 8 : ℤ) * pairsWide 650 (oddOut 36 8) +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 650 (oddOut 36 9) +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 650 (oddOut 36 10) +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 650 (oddOut 36 11) + zBias 256 650 := by
  rw [gramOutP36N8.1, gramOutP36N9.1, gramOutP36N10.1, gramOutP36N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B2 : ℕ := precomputed% 12160 0x8ff1a05094d08e7f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 8 : ℤ) * pairsWide 380 evenOutLitP36N8)
      ((gramNodeWeight 36 9 : ℤ) * pairsWide 380 evenOutLitP36N9))
      ((gramNodeWeight 36 10 : ℤ) * pairsWide 380 evenOutLitP36N10))
      ((gramNodeWeight 36 11 : ℤ) * pairsWide 380 evenOutLitP36N11))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B2 : (evenSumLitP36B2 : ℤ) =
    (gramNodeWeight 36 8 : ℤ) * pairsWide 380 (evenOut 36 8) +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 380 (evenOut 36 9) +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 380 (evenOut 36 10) +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 380 (evenOut 36 11) + zBias 256 380 := by
  rw [gramOutP36N8.2, gramOutP36N9.2, gramOutP36N10.2, gramOutP36N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `36`, odd sector. -/
def oddOutLitP36N12 : ℕ := precomputed% 10816 0x344c98170285b322
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP36) (slot (80 * 1260) 25 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `36`, even sector. -/
def evenOutLitP36N12 : ℕ := precomputed% 6400 0x874f7b41f57d1778
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP36) (slot (80 * 1257) 25 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N12 : oddOut 36 12 = oddOutLitP36N12 ∧
    evenOut 36 12 = evenOutLitP36N12 := by
  have h0 := oddGramNodesP36_spec 24
  have h1 := oddGramNodesP36_spec 25
  have h2 := evenGramNodesP36_spec 24
  have h3 := evenGramNodesP36_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N12 : slot 128 (25 * (25 + 1)) (oddOut 36 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 12) = 1 := by
  rw [gramOutP36N12.1, gramOutP36N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `36`, odd sector. -/
def oddOutLitP36N13 : ℕ := precomputed% 10816 0x693487c70749bef2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP36) (slot (80 * 1260) 27 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `36`, even sector. -/
def evenOutLitP36N13 : ℕ := precomputed% 6400 0x5f8a07f3c28a0744
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP36) (slot (80 * 1257) 27 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N13 : oddOut 36 13 = oddOutLitP36N13 ∧
    evenOut 36 13 = evenOutLitP36N13 := by
  have h0 := oddGramNodesP36_spec 26
  have h1 := oddGramNodesP36_spec 27
  have h2 := evenGramNodesP36_spec 26
  have h3 := evenGramNodesP36_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N13 : slot 128 (25 * (25 + 1)) (oddOut 36 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 13) = 1 := by
  rw [gramOutP36N13.1, gramOutP36N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `36`, odd sector. -/
def oddOutLitP36N14 : ℕ := precomputed% 10816 0x58d74ccd7800d68a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP36) (slot (80 * 1260) 29 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `36`, even sector. -/
def evenOutLitP36N14 : ℕ := precomputed% 6400 0xd5aa920429712fda
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP36) (slot (80 * 1257) 29 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N14 : oddOut 36 14 = oddOutLitP36N14 ∧
    evenOut 36 14 = evenOutLitP36N14 := by
  have h0 := oddGramNodesP36_spec 28
  have h1 := oddGramNodesP36_spec 29
  have h2 := evenGramNodesP36_spec 28
  have h3 := evenGramNodesP36_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N14 : slot 128 (25 * (25 + 1)) (oddOut 36 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 14) = 1 := by
  rw [gramOutP36N14.1, gramOutP36N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `36`, odd sector. -/
def oddOutLitP36N15 : ℕ := precomputed% 10816 0x31c0bfb82287eefd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP36) (slot (80 * 1260) 31 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `36`, even sector. -/
def evenOutLitP36N15 : ℕ := precomputed% 6400 0x5f066f52fd6018ad
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP36) (slot (80 * 1257) 31 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N15 : oddOut 36 15 = oddOutLitP36N15 ∧
    evenOut 36 15 = evenOutLitP36N15 := by
  have h0 := oddGramNodesP36_spec 30
  have h1 := oddGramNodesP36_spec 31
  have h2 := evenGramNodesP36_spec 30
  have h3 := evenGramNodesP36_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N15 : slot 128 (25 * (25 + 1)) (oddOut 36 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 15) = 1 := by
  rw [gramOutP36N15.1, gramOutP36N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B3 : ℕ := precomputed% 20800 0x995123c4552a4c94
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 12 : ℤ) * pairsWide 650 oddOutLitP36N12)
      ((gramNodeWeight 36 13 : ℤ) * pairsWide 650 oddOutLitP36N13))
      ((gramNodeWeight 36 14 : ℤ) * pairsWide 650 oddOutLitP36N14))
      ((gramNodeWeight 36 15 : ℤ) * pairsWide 650 oddOutLitP36N15))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B3 : (oddSumLitP36B3 : ℤ) =
    (gramNodeWeight 36 12 : ℤ) * pairsWide 650 (oddOut 36 12) +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 650 (oddOut 36 13) +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 650 (oddOut 36 14) +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 650 (oddOut 36 15) + zBias 256 650 := by
  rw [gramOutP36N12.1, gramOutP36N13.1, gramOutP36N14.1, gramOutP36N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B3 : ℕ := precomputed% 12160 0x81317c7acfcfac86
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 12 : ℤ) * pairsWide 380 evenOutLitP36N12)
      ((gramNodeWeight 36 13 : ℤ) * pairsWide 380 evenOutLitP36N13))
      ((gramNodeWeight 36 14 : ℤ) * pairsWide 380 evenOutLitP36N14))
      ((gramNodeWeight 36 15 : ℤ) * pairsWide 380 evenOutLitP36N15))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B3 : (evenSumLitP36B3 : ℤ) =
    (gramNodeWeight 36 12 : ℤ) * pairsWide 380 (evenOut 36 12) +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 380 (evenOut 36 13) +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 380 (evenOut 36 14) +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 380 (evenOut 36 15) + zBias 256 380 := by
  rw [gramOutP36N12.2, gramOutP36N13.2, gramOutP36N14.2, gramOutP36N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
