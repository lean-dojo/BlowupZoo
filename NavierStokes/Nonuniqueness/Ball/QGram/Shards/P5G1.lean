/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `5`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `5`, odd sector. -/
def oddOutLitP5N8 : ℕ := precomputed% 10816 0xe30b4ec0b7055621
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP5) (slot (80 * 1260) 17 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `5`, even sector. -/
def evenOutLitP5N8 : ℕ := precomputed% 6400 0x1280af1f02bbf31a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP5) (slot (80 * 1257) 17 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N8 : oddOut 5 8 = oddOutLitP5N8 ∧
    evenOut 5 8 = evenOutLitP5N8 := by
  have h0 := oddGramNodesP5_spec 16
  have h1 := oddGramNodesP5_spec 17
  have h2 := evenGramNodesP5_spec 16
  have h3 := evenGramNodesP5_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N8 : slot 128 (25 * (25 + 1)) (oddOut 5 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 8) = 1 := by
  rw [gramOutP5N8.1, gramOutP5N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `5`, odd sector. -/
def oddOutLitP5N9 : ℕ := precomputed% 10816 0x8f3e32bfe72540f3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP5) (slot (80 * 1260) 19 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `5`, even sector. -/
def evenOutLitP5N9 : ℕ := precomputed% 6400 0xec66af231b0828a9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP5) (slot (80 * 1257) 19 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N9 : oddOut 5 9 = oddOutLitP5N9 ∧
    evenOut 5 9 = evenOutLitP5N9 := by
  have h0 := oddGramNodesP5_spec 18
  have h1 := oddGramNodesP5_spec 19
  have h2 := evenGramNodesP5_spec 18
  have h3 := evenGramNodesP5_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N9 : slot 128 (25 * (25 + 1)) (oddOut 5 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 9) = 1 := by
  rw [gramOutP5N9.1, gramOutP5N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `5`, odd sector. -/
def oddOutLitP5N10 : ℕ := precomputed% 10816 0x460a2f8e25f4ecd4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP5) (slot (80 * 1260) 21 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `5`, even sector. -/
def evenOutLitP5N10 : ℕ := precomputed% 6400 0x006d94024eda2ebd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP5) (slot (80 * 1257) 21 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N10 : oddOut 5 10 = oddOutLitP5N10 ∧
    evenOut 5 10 = evenOutLitP5N10 := by
  have h0 := oddGramNodesP5_spec 20
  have h1 := oddGramNodesP5_spec 21
  have h2 := evenGramNodesP5_spec 20
  have h3 := evenGramNodesP5_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N10 : slot 128 (25 * (25 + 1)) (oddOut 5 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 10) = 1 := by
  rw [gramOutP5N10.1, gramOutP5N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `5`, odd sector. -/
def oddOutLitP5N11 : ℕ := precomputed% 10816 0xa709d97e236ee149
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP5) (slot (80 * 1260) 23 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `5`, even sector. -/
def evenOutLitP5N11 : ℕ := precomputed% 6400 0xf9221426b0b9560c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP5) (slot (80 * 1257) 23 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N11 : oddOut 5 11 = oddOutLitP5N11 ∧
    evenOut 5 11 = evenOutLitP5N11 := by
  have h0 := oddGramNodesP5_spec 22
  have h1 := oddGramNodesP5_spec 23
  have h2 := evenGramNodesP5_spec 22
  have h3 := evenGramNodesP5_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N11 : slot 128 (25 * (25 + 1)) (oddOut 5 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 11) = 1 := by
  rw [gramOutP5N11.1, gramOutP5N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `5`, odd sector, plus the
bias. -/
def oddSumLitP5B2 : ℕ := precomputed% 20800 0xad7ab893672b1e8b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 8 : ℤ) * pairsWide 650 oddOutLitP5N8)
      ((gramNodeWeight 5 9 : ℤ) * pairsWide 650 oddOutLitP5N9))
      ((gramNodeWeight 5 10 : ℤ) * pairsWide 650 oddOutLitP5N10))
      ((gramNodeWeight 5 11 : ℤ) * pairsWide 650 oddOutLitP5N11))
    (zBias 256 650)))

/-- On panel `5`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP5B2 : (oddSumLitP5B2 : ℤ) =
    (gramNodeWeight 5 8 : ℤ) * pairsWide 650 (oddOut 5 8) +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 650 (oddOut 5 9) +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 650 (oddOut 5 10) +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 650 (oddOut 5 11) + zBias 256 650 := by
  rw [gramOutP5N8.1, gramOutP5N9.1, gramOutP5N10.1, gramOutP5N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `5`, even sector, plus the
bias. -/
def evenSumLitP5B2 : ℕ := precomputed% 12160 0x2db82276faadf76f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 8 : ℤ) * pairsWide 380 evenOutLitP5N8)
      ((gramNodeWeight 5 9 : ℤ) * pairsWide 380 evenOutLitP5N9))
      ((gramNodeWeight 5 10 : ℤ) * pairsWide 380 evenOutLitP5N10))
      ((gramNodeWeight 5 11 : ℤ) * pairsWide 380 evenOutLitP5N11))
    (zBias 256 380)))

/-- On panel `5`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP5B2 : (evenSumLitP5B2 : ℤ) =
    (gramNodeWeight 5 8 : ℤ) * pairsWide 380 (evenOut 5 8) +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 380 (evenOut 5 9) +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 380 (evenOut 5 10) +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 380 (evenOut 5 11) + zBias 256 380 := by
  rw [gramOutP5N8.2, gramOutP5N9.2, gramOutP5N10.2, gramOutP5N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `5`, odd sector. -/
def oddOutLitP5N12 : ℕ := precomputed% 10816 0x43c6275ce77a836a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP5) (slot (80 * 1260) 25 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `5`, even sector. -/
def evenOutLitP5N12 : ℕ := precomputed% 6400 0xc2f36e4d4602df17
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP5) (slot (80 * 1257) 25 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N12 : oddOut 5 12 = oddOutLitP5N12 ∧
    evenOut 5 12 = evenOutLitP5N12 := by
  have h0 := oddGramNodesP5_spec 24
  have h1 := oddGramNodesP5_spec 25
  have h2 := evenGramNodesP5_spec 24
  have h3 := evenGramNodesP5_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N12 : slot 128 (25 * (25 + 1)) (oddOut 5 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 12) = 1 := by
  rw [gramOutP5N12.1, gramOutP5N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `5`, odd sector. -/
def oddOutLitP5N13 : ℕ := precomputed% 10816 0xbb903c954eaa0b17
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP5) (slot (80 * 1260) 27 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `5`, even sector. -/
def evenOutLitP5N13 : ℕ := precomputed% 6400 0xe462e029b8047e8e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP5) (slot (80 * 1257) 27 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N13 : oddOut 5 13 = oddOutLitP5N13 ∧
    evenOut 5 13 = evenOutLitP5N13 := by
  have h0 := oddGramNodesP5_spec 26
  have h1 := oddGramNodesP5_spec 27
  have h2 := evenGramNodesP5_spec 26
  have h3 := evenGramNodesP5_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N13 : slot 128 (25 * (25 + 1)) (oddOut 5 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 13) = 1 := by
  rw [gramOutP5N13.1, gramOutP5N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `5`, odd sector. -/
def oddOutLitP5N14 : ℕ := precomputed% 10816 0xc2e85e627dac29ec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP5) (slot (80 * 1260) 29 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `5`, even sector. -/
def evenOutLitP5N14 : ℕ := precomputed% 6400 0x808a45fe7cf658a0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP5) (slot (80 * 1257) 29 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N14 : oddOut 5 14 = oddOutLitP5N14 ∧
    evenOut 5 14 = evenOutLitP5N14 := by
  have h0 := oddGramNodesP5_spec 28
  have h1 := oddGramNodesP5_spec 29
  have h2 := evenGramNodesP5_spec 28
  have h3 := evenGramNodesP5_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N14 : slot 128 (25 * (25 + 1)) (oddOut 5 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 14) = 1 := by
  rw [gramOutP5N14.1, gramOutP5N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `5`, odd sector. -/
def oddOutLitP5N15 : ℕ := precomputed% 10816 0x234fb4924a6b121d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP5) (slot (80 * 1260) 31 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `5`, even sector. -/
def evenOutLitP5N15 : ℕ := precomputed% 6400 0x819bbe5345c6e372
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP5) (slot (80 * 1257) 31 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N15 : oddOut 5 15 = oddOutLitP5N15 ∧
    evenOut 5 15 = evenOutLitP5N15 := by
  have h0 := oddGramNodesP5_spec 30
  have h1 := oddGramNodesP5_spec 31
  have h2 := evenGramNodesP5_spec 30
  have h3 := evenGramNodesP5_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N15 : slot 128 (25 * (25 + 1)) (oddOut 5 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 15) = 1 := by
  rw [gramOutP5N15.1, gramOutP5N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `5`, odd sector, plus the
bias. -/
def oddSumLitP5B3 : ℕ := precomputed% 20800 0x6a23e62a4229551b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 12 : ℤ) * pairsWide 650 oddOutLitP5N12)
      ((gramNodeWeight 5 13 : ℤ) * pairsWide 650 oddOutLitP5N13))
      ((gramNodeWeight 5 14 : ℤ) * pairsWide 650 oddOutLitP5N14))
      ((gramNodeWeight 5 15 : ℤ) * pairsWide 650 oddOutLitP5N15))
    (zBias 256 650)))

/-- On panel `5`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP5B3 : (oddSumLitP5B3 : ℤ) =
    (gramNodeWeight 5 12 : ℤ) * pairsWide 650 (oddOut 5 12) +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 650 (oddOut 5 13) +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 650 (oddOut 5 14) +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 650 (oddOut 5 15) + zBias 256 650 := by
  rw [gramOutP5N12.1, gramOutP5N13.1, gramOutP5N14.1, gramOutP5N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `5`, even sector, plus the
bias. -/
def evenSumLitP5B3 : ℕ := precomputed% 12160 0xf71ae81b4c3441ea
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 12 : ℤ) * pairsWide 380 evenOutLitP5N12)
      ((gramNodeWeight 5 13 : ℤ) * pairsWide 380 evenOutLitP5N13))
      ((gramNodeWeight 5 14 : ℤ) * pairsWide 380 evenOutLitP5N14))
      ((gramNodeWeight 5 15 : ℤ) * pairsWide 380 evenOutLitP5N15))
    (zBias 256 380)))

/-- On panel `5`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP5B3 : (evenSumLitP5B3 : ℤ) =
    (gramNodeWeight 5 12 : ℤ) * pairsWide 380 (evenOut 5 12) +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 380 (evenOut 5 13) +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 380 (evenOut 5 14) +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 380 (evenOut 5 15) + zBias 256 380 := by
  rw [gramOutP5N12.2, gramOutP5N13.2, gramOutP5N14.2, gramOutP5N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
