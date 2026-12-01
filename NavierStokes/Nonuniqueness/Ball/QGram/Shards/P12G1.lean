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
# The Gram kernel at nodes `8`, …, `15` of panel `12`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `12`, odd sector. -/
def oddOutLitP12N8 : ℕ := precomputed% 10816 0x961824f6334a38f5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP12) (slot (80 * 1260) 17 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `12`, even sector. -/
def evenOutLitP12N8 : ℕ := precomputed% 6400 0xf16ca6e8ef7a96f5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP12) (slot (80 * 1257) 17 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N8 : oddOut 12 8 = oddOutLitP12N8 ∧
    evenOut 12 8 = evenOutLitP12N8 := by
  have h0 := oddGramNodesP12_spec 16
  have h1 := oddGramNodesP12_spec 17
  have h2 := evenGramNodesP12_spec 16
  have h3 := evenGramNodesP12_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N8 : slot 128 (25 * (25 + 1)) (oddOut 12 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 8) = 1 := by
  rw [gramOutP12N8.1, gramOutP12N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `12`, odd sector. -/
def oddOutLitP12N9 : ℕ := precomputed% 10816 0x2b247a58864f889c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP12) (slot (80 * 1260) 19 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `12`, even sector. -/
def evenOutLitP12N9 : ℕ := precomputed% 6400 0x08f4570c1e9a377f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP12) (slot (80 * 1257) 19 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N9 : oddOut 12 9 = oddOutLitP12N9 ∧
    evenOut 12 9 = evenOutLitP12N9 := by
  have h0 := oddGramNodesP12_spec 18
  have h1 := oddGramNodesP12_spec 19
  have h2 := evenGramNodesP12_spec 18
  have h3 := evenGramNodesP12_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N9 : slot 128 (25 * (25 + 1)) (oddOut 12 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 9) = 1 := by
  rw [gramOutP12N9.1, gramOutP12N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `12`, odd sector. -/
def oddOutLitP12N10 : ℕ := precomputed% 10816 0xdb4fc4bd0e66c711
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP12) (slot (80 * 1260) 21 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `12`, even sector. -/
def evenOutLitP12N10 : ℕ := precomputed% 6400 0xf9796685ff76b546
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP12) (slot (80 * 1257) 21 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N10 : oddOut 12 10 = oddOutLitP12N10 ∧
    evenOut 12 10 = evenOutLitP12N10 := by
  have h0 := oddGramNodesP12_spec 20
  have h1 := oddGramNodesP12_spec 21
  have h2 := evenGramNodesP12_spec 20
  have h3 := evenGramNodesP12_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N10 : slot 128 (25 * (25 + 1)) (oddOut 12 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 10) = 1 := by
  rw [gramOutP12N10.1, gramOutP12N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `12`, odd sector. -/
def oddOutLitP12N11 : ℕ := precomputed% 10816 0x34797f0bb15c4caf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP12) (slot (80 * 1260) 23 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `12`, even sector. -/
def evenOutLitP12N11 : ℕ := precomputed% 6400 0x37654b55fb85732d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP12) (slot (80 * 1257) 23 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N11 : oddOut 12 11 = oddOutLitP12N11 ∧
    evenOut 12 11 = evenOutLitP12N11 := by
  have h0 := oddGramNodesP12_spec 22
  have h1 := oddGramNodesP12_spec 23
  have h2 := evenGramNodesP12_spec 22
  have h3 := evenGramNodesP12_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N11 : slot 128 (25 * (25 + 1)) (oddOut 12 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 11) = 1 := by
  rw [gramOutP12N11.1, gramOutP12N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `12`, odd sector, plus the
bias. -/
def oddSumLitP12B2 : ℕ := precomputed% 20800 0xbd03d6b03070de98
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 8 : ℤ) * pairsWide 650 oddOutLitP12N8)
      ((gramNodeWeight 12 9 : ℤ) * pairsWide 650 oddOutLitP12N9))
      ((gramNodeWeight 12 10 : ℤ) * pairsWide 650 oddOutLitP12N10))
      ((gramNodeWeight 12 11 : ℤ) * pairsWide 650 oddOutLitP12N11))
    (zBias 256 650)))

/-- On panel `12`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP12B2 : (oddSumLitP12B2 : ℤ) =
    (gramNodeWeight 12 8 : ℤ) * pairsWide 650 (oddOut 12 8) +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 650 (oddOut 12 9) +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 650 (oddOut 12 10) +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 650 (oddOut 12 11) + zBias 256 650 := by
  rw [gramOutP12N8.1, gramOutP12N9.1, gramOutP12N10.1, gramOutP12N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `12`, even sector, plus the
bias. -/
def evenSumLitP12B2 : ℕ := precomputed% 12160 0x6942ddce8dfdeae5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 8 : ℤ) * pairsWide 380 evenOutLitP12N8)
      ((gramNodeWeight 12 9 : ℤ) * pairsWide 380 evenOutLitP12N9))
      ((gramNodeWeight 12 10 : ℤ) * pairsWide 380 evenOutLitP12N10))
      ((gramNodeWeight 12 11 : ℤ) * pairsWide 380 evenOutLitP12N11))
    (zBias 256 380)))

/-- On panel `12`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP12B2 : (evenSumLitP12B2 : ℤ) =
    (gramNodeWeight 12 8 : ℤ) * pairsWide 380 (evenOut 12 8) +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 380 (evenOut 12 9) +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 380 (evenOut 12 10) +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 380 (evenOut 12 11) + zBias 256 380 := by
  rw [gramOutP12N8.2, gramOutP12N9.2, gramOutP12N10.2, gramOutP12N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `12`, odd sector. -/
def oddOutLitP12N12 : ℕ := precomputed% 10816 0x87ebf604e225d3f0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP12) (slot (80 * 1260) 25 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `12`, even sector. -/
def evenOutLitP12N12 : ℕ := precomputed% 6400 0xb8f32b7aa67528a4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP12) (slot (80 * 1257) 25 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N12 : oddOut 12 12 = oddOutLitP12N12 ∧
    evenOut 12 12 = evenOutLitP12N12 := by
  have h0 := oddGramNodesP12_spec 24
  have h1 := oddGramNodesP12_spec 25
  have h2 := evenGramNodesP12_spec 24
  have h3 := evenGramNodesP12_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N12 : slot 128 (25 * (25 + 1)) (oddOut 12 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 12) = 1 := by
  rw [gramOutP12N12.1, gramOutP12N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `12`, odd sector. -/
def oddOutLitP12N13 : ℕ := precomputed% 10816 0x4d76a36c6d2d8c7f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP12) (slot (80 * 1260) 27 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `12`, even sector. -/
def evenOutLitP12N13 : ℕ := precomputed% 6400 0xfde0534dc0a4e3b1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP12) (slot (80 * 1257) 27 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N13 : oddOut 12 13 = oddOutLitP12N13 ∧
    evenOut 12 13 = evenOutLitP12N13 := by
  have h0 := oddGramNodesP12_spec 26
  have h1 := oddGramNodesP12_spec 27
  have h2 := evenGramNodesP12_spec 26
  have h3 := evenGramNodesP12_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N13 : slot 128 (25 * (25 + 1)) (oddOut 12 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 13) = 1 := by
  rw [gramOutP12N13.1, gramOutP12N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `12`, odd sector. -/
def oddOutLitP12N14 : ℕ := precomputed% 10816 0x173f1a2019af5b1d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP12) (slot (80 * 1260) 29 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `12`, even sector. -/
def evenOutLitP12N14 : ℕ := precomputed% 6400 0x330130ce2037da7e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP12) (slot (80 * 1257) 29 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N14 : oddOut 12 14 = oddOutLitP12N14 ∧
    evenOut 12 14 = evenOutLitP12N14 := by
  have h0 := oddGramNodesP12_spec 28
  have h1 := oddGramNodesP12_spec 29
  have h2 := evenGramNodesP12_spec 28
  have h3 := evenGramNodesP12_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N14 : slot 128 (25 * (25 + 1)) (oddOut 12 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 14) = 1 := by
  rw [gramOutP12N14.1, gramOutP12N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `12`, odd sector. -/
def oddOutLitP12N15 : ℕ := precomputed% 10816 0x3789c93f74bec9dd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP12) (slot (80 * 1260) 31 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `12`, even sector. -/
def evenOutLitP12N15 : ℕ := precomputed% 6400 0xc9bc40c18c6ac0be
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP12) (slot (80 * 1257) 31 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N15 : oddOut 12 15 = oddOutLitP12N15 ∧
    evenOut 12 15 = evenOutLitP12N15 := by
  have h0 := oddGramNodesP12_spec 30
  have h1 := oddGramNodesP12_spec 31
  have h2 := evenGramNodesP12_spec 30
  have h3 := evenGramNodesP12_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N15 : slot 128 (25 * (25 + 1)) (oddOut 12 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 15) = 1 := by
  rw [gramOutP12N15.1, gramOutP12N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `12`, odd sector, plus the
bias. -/
def oddSumLitP12B3 : ℕ := precomputed% 20800 0x4ee318542f21ac86
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 12 : ℤ) * pairsWide 650 oddOutLitP12N12)
      ((gramNodeWeight 12 13 : ℤ) * pairsWide 650 oddOutLitP12N13))
      ((gramNodeWeight 12 14 : ℤ) * pairsWide 650 oddOutLitP12N14))
      ((gramNodeWeight 12 15 : ℤ) * pairsWide 650 oddOutLitP12N15))
    (zBias 256 650)))

/-- On panel `12`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP12B3 : (oddSumLitP12B3 : ℤ) =
    (gramNodeWeight 12 12 : ℤ) * pairsWide 650 (oddOut 12 12) +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 650 (oddOut 12 13) +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 650 (oddOut 12 14) +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 650 (oddOut 12 15) + zBias 256 650 := by
  rw [gramOutP12N12.1, gramOutP12N13.1, gramOutP12N14.1, gramOutP12N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `12`, even sector, plus the
bias. -/
def evenSumLitP12B3 : ℕ := precomputed% 12160 0x8b687a2ee7c55a3d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 12 : ℤ) * pairsWide 380 evenOutLitP12N12)
      ((gramNodeWeight 12 13 : ℤ) * pairsWide 380 evenOutLitP12N13))
      ((gramNodeWeight 12 14 : ℤ) * pairsWide 380 evenOutLitP12N14))
      ((gramNodeWeight 12 15 : ℤ) * pairsWide 380 evenOutLitP12N15))
    (zBias 256 380)))

/-- On panel `12`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP12B3 : (evenSumLitP12B3 : ℤ) =
    (gramNodeWeight 12 12 : ℤ) * pairsWide 380 (evenOut 12 12) +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 380 (evenOut 12 13) +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 380 (evenOut 12 14) +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 380 (evenOut 12 15) + zBias 256 380 := by
  rw [gramOutP12N12.2, gramOutP12N13.2, gramOutP12N14.2, gramOutP12N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
