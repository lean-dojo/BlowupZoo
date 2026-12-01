/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `10`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `10`, odd sector. -/
def oddOutLitP10N8 : ℕ := precomputed% 10816 0x8ff046646cfb508a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP10) (slot (80 * 1260) 17 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `10`, even sector. -/
def evenOutLitP10N8 : ℕ := precomputed% 6400 0xccdaa86ba609f615
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP10) (slot (80 * 1257) 17 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N8 : oddOut 10 8 = oddOutLitP10N8 ∧
    evenOut 10 8 = evenOutLitP10N8 := by
  have h0 := oddGramNodesP10_spec 16
  have h1 := oddGramNodesP10_spec 17
  have h2 := evenGramNodesP10_spec 16
  have h3 := evenGramNodesP10_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N8 : slot 128 (25 * (25 + 1)) (oddOut 10 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 8) = 1 := by
  rw [gramOutP10N8.1, gramOutP10N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `10`, odd sector. -/
def oddOutLitP10N9 : ℕ := precomputed% 10816 0x8fe8779e31d20e99
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP10) (slot (80 * 1260) 19 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `10`, even sector. -/
def evenOutLitP10N9 : ℕ := precomputed% 6400 0x97e464cd76e42021
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP10) (slot (80 * 1257) 19 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N9 : oddOut 10 9 = oddOutLitP10N9 ∧
    evenOut 10 9 = evenOutLitP10N9 := by
  have h0 := oddGramNodesP10_spec 18
  have h1 := oddGramNodesP10_spec 19
  have h2 := evenGramNodesP10_spec 18
  have h3 := evenGramNodesP10_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N9 : slot 128 (25 * (25 + 1)) (oddOut 10 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 9) = 1 := by
  rw [gramOutP10N9.1, gramOutP10N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `10`, odd sector. -/
def oddOutLitP10N10 : ℕ := precomputed% 10816 0xa3fc17dc0a699a05
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP10) (slot (80 * 1260) 21 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `10`, even sector. -/
def evenOutLitP10N10 : ℕ := precomputed% 6400 0x70b2f25ea8313152
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP10) (slot (80 * 1257) 21 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N10 : oddOut 10 10 = oddOutLitP10N10 ∧
    evenOut 10 10 = evenOutLitP10N10 := by
  have h0 := oddGramNodesP10_spec 20
  have h1 := oddGramNodesP10_spec 21
  have h2 := evenGramNodesP10_spec 20
  have h3 := evenGramNodesP10_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N10 : slot 128 (25 * (25 + 1)) (oddOut 10 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 10) = 1 := by
  rw [gramOutP10N10.1, gramOutP10N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `10`, odd sector. -/
def oddOutLitP10N11 : ℕ := precomputed% 10816 0x6a661e652dcf1342
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP10) (slot (80 * 1260) 23 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `10`, even sector. -/
def evenOutLitP10N11 : ℕ := precomputed% 6400 0x6aadfae33fb99fcd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP10) (slot (80 * 1257) 23 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N11 : oddOut 10 11 = oddOutLitP10N11 ∧
    evenOut 10 11 = evenOutLitP10N11 := by
  have h0 := oddGramNodesP10_spec 22
  have h1 := oddGramNodesP10_spec 23
  have h2 := evenGramNodesP10_spec 22
  have h3 := evenGramNodesP10_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N11 : slot 128 (25 * (25 + 1)) (oddOut 10 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 11) = 1 := by
  rw [gramOutP10N11.1, gramOutP10N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B2 : ℕ := precomputed% 20800 0xc5d5bf6c8dc85442
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 8 : ℤ) * pairsWide 650 oddOutLitP10N8)
      ((gramNodeWeight 10 9 : ℤ) * pairsWide 650 oddOutLitP10N9))
      ((gramNodeWeight 10 10 : ℤ) * pairsWide 650 oddOutLitP10N10))
      ((gramNodeWeight 10 11 : ℤ) * pairsWide 650 oddOutLitP10N11))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B2 : (oddSumLitP10B2 : ℤ) =
    (gramNodeWeight 10 8 : ℤ) * pairsWide 650 (oddOut 10 8) +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 650 (oddOut 10 9) +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 650 (oddOut 10 10) +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 650 (oddOut 10 11) + zBias 256 650 := by
  rw [gramOutP10N8.1, gramOutP10N9.1, gramOutP10N10.1, gramOutP10N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B2 : ℕ := precomputed% 12160 0x0af2f5627e75ee48
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 8 : ℤ) * pairsWide 380 evenOutLitP10N8)
      ((gramNodeWeight 10 9 : ℤ) * pairsWide 380 evenOutLitP10N9))
      ((gramNodeWeight 10 10 : ℤ) * pairsWide 380 evenOutLitP10N10))
      ((gramNodeWeight 10 11 : ℤ) * pairsWide 380 evenOutLitP10N11))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B2 : (evenSumLitP10B2 : ℤ) =
    (gramNodeWeight 10 8 : ℤ) * pairsWide 380 (evenOut 10 8) +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 380 (evenOut 10 9) +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 380 (evenOut 10 10) +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 380 (evenOut 10 11) + zBias 256 380 := by
  rw [gramOutP10N8.2, gramOutP10N9.2, gramOutP10N10.2, gramOutP10N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `10`, odd sector. -/
def oddOutLitP10N12 : ℕ := precomputed% 10816 0xe95b6d4d20ca2451
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP10) (slot (80 * 1260) 25 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `10`, even sector. -/
def evenOutLitP10N12 : ℕ := precomputed% 6400 0xa057fcdc77af63c3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP10) (slot (80 * 1257) 25 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N12 : oddOut 10 12 = oddOutLitP10N12 ∧
    evenOut 10 12 = evenOutLitP10N12 := by
  have h0 := oddGramNodesP10_spec 24
  have h1 := oddGramNodesP10_spec 25
  have h2 := evenGramNodesP10_spec 24
  have h3 := evenGramNodesP10_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N12 : slot 128 (25 * (25 + 1)) (oddOut 10 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 12) = 1 := by
  rw [gramOutP10N12.1, gramOutP10N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `10`, odd sector. -/
def oddOutLitP10N13 : ℕ := precomputed% 10816 0xabfa36b23f80ba08
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP10) (slot (80 * 1260) 27 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `10`, even sector. -/
def evenOutLitP10N13 : ℕ := precomputed% 6400 0x1bdc1ad71fa018bb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP10) (slot (80 * 1257) 27 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N13 : oddOut 10 13 = oddOutLitP10N13 ∧
    evenOut 10 13 = evenOutLitP10N13 := by
  have h0 := oddGramNodesP10_spec 26
  have h1 := oddGramNodesP10_spec 27
  have h2 := evenGramNodesP10_spec 26
  have h3 := evenGramNodesP10_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N13 : slot 128 (25 * (25 + 1)) (oddOut 10 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 13) = 1 := by
  rw [gramOutP10N13.1, gramOutP10N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `10`, odd sector. -/
def oddOutLitP10N14 : ℕ := precomputed% 10816 0xe4eae0583f201fbc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP10) (slot (80 * 1260) 29 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `10`, even sector. -/
def evenOutLitP10N14 : ℕ := precomputed% 6400 0x81a059c070209330
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP10) (slot (80 * 1257) 29 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N14 : oddOut 10 14 = oddOutLitP10N14 ∧
    evenOut 10 14 = evenOutLitP10N14 := by
  have h0 := oddGramNodesP10_spec 28
  have h1 := oddGramNodesP10_spec 29
  have h2 := evenGramNodesP10_spec 28
  have h3 := evenGramNodesP10_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N14 : slot 128 (25 * (25 + 1)) (oddOut 10 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 14) = 1 := by
  rw [gramOutP10N14.1, gramOutP10N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `10`, odd sector. -/
def oddOutLitP10N15 : ℕ := precomputed% 10816 0xb704e2d544ef1b24
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP10) (slot (80 * 1260) 31 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `10`, even sector. -/
def evenOutLitP10N15 : ℕ := precomputed% 6400 0x76112c0c2b968f59
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP10) (slot (80 * 1257) 31 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N15 : oddOut 10 15 = oddOutLitP10N15 ∧
    evenOut 10 15 = evenOutLitP10N15 := by
  have h0 := oddGramNodesP10_spec 30
  have h1 := oddGramNodesP10_spec 31
  have h2 := evenGramNodesP10_spec 30
  have h3 := evenGramNodesP10_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N15 : slot 128 (25 * (25 + 1)) (oddOut 10 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 15) = 1 := by
  rw [gramOutP10N15.1, gramOutP10N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B3 : ℕ := precomputed% 20800 0x2924c6b008a2ec29
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 12 : ℤ) * pairsWide 650 oddOutLitP10N12)
      ((gramNodeWeight 10 13 : ℤ) * pairsWide 650 oddOutLitP10N13))
      ((gramNodeWeight 10 14 : ℤ) * pairsWide 650 oddOutLitP10N14))
      ((gramNodeWeight 10 15 : ℤ) * pairsWide 650 oddOutLitP10N15))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B3 : (oddSumLitP10B3 : ℤ) =
    (gramNodeWeight 10 12 : ℤ) * pairsWide 650 (oddOut 10 12) +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 650 (oddOut 10 13) +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 650 (oddOut 10 14) +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 650 (oddOut 10 15) + zBias 256 650 := by
  rw [gramOutP10N12.1, gramOutP10N13.1, gramOutP10N14.1, gramOutP10N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B3 : ℕ := precomputed% 12160 0x56ea89b8d7e83491
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 12 : ℤ) * pairsWide 380 evenOutLitP10N12)
      ((gramNodeWeight 10 13 : ℤ) * pairsWide 380 evenOutLitP10N13))
      ((gramNodeWeight 10 14 : ℤ) * pairsWide 380 evenOutLitP10N14))
      ((gramNodeWeight 10 15 : ℤ) * pairsWide 380 evenOutLitP10N15))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B3 : (evenSumLitP10B3 : ℤ) =
    (gramNodeWeight 10 12 : ℤ) * pairsWide 380 (evenOut 10 12) +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 380 (evenOut 10 13) +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 380 (evenOut 10 14) +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 380 (evenOut 10 15) + zBias 256 380 := by
  rw [gramOutP10N12.2, gramOutP10N13.2, gramOutP10N14.2, gramOutP10N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
