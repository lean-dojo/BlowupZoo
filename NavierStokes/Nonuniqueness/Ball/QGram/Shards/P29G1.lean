/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `29`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `29`, odd sector. -/
def oddOutLitP29N8 : ℕ := precomputed% 10816 0x1ea8ae2a104d2bbc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP29) (slot (80 * 1260) 17 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `29`, even sector. -/
def evenOutLitP29N8 : ℕ := precomputed% 6400 0xc650185711e3744e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP29) (slot (80 * 1257) 17 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N8 : oddOut 29 8 = oddOutLitP29N8 ∧
    evenOut 29 8 = evenOutLitP29N8 := by
  have h0 := oddGramNodesP29_spec 16
  have h1 := oddGramNodesP29_spec 17
  have h2 := evenGramNodesP29_spec 16
  have h3 := evenGramNodesP29_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N8 : slot 128 (25 * (25 + 1)) (oddOut 29 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 8) = 1 := by
  rw [gramOutP29N8.1, gramOutP29N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `29`, odd sector. -/
def oddOutLitP29N9 : ℕ := precomputed% 10816 0x35af4880a075ad20
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP29) (slot (80 * 1260) 19 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `29`, even sector. -/
def evenOutLitP29N9 : ℕ := precomputed% 6400 0xfe0322757c36ddb5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP29) (slot (80 * 1257) 19 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N9 : oddOut 29 9 = oddOutLitP29N9 ∧
    evenOut 29 9 = evenOutLitP29N9 := by
  have h0 := oddGramNodesP29_spec 18
  have h1 := oddGramNodesP29_spec 19
  have h2 := evenGramNodesP29_spec 18
  have h3 := evenGramNodesP29_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N9 : slot 128 (25 * (25 + 1)) (oddOut 29 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 9) = 1 := by
  rw [gramOutP29N9.1, gramOutP29N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `29`, odd sector. -/
def oddOutLitP29N10 : ℕ := precomputed% 10816 0x40df697146c1e501
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP29) (slot (80 * 1260) 21 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `29`, even sector. -/
def evenOutLitP29N10 : ℕ := precomputed% 6400 0xe562891691564954
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP29) (slot (80 * 1257) 21 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N10 : oddOut 29 10 = oddOutLitP29N10 ∧
    evenOut 29 10 = evenOutLitP29N10 := by
  have h0 := oddGramNodesP29_spec 20
  have h1 := oddGramNodesP29_spec 21
  have h2 := evenGramNodesP29_spec 20
  have h3 := evenGramNodesP29_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N10 : slot 128 (25 * (25 + 1)) (oddOut 29 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 10) = 1 := by
  rw [gramOutP29N10.1, gramOutP29N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `29`, odd sector. -/
def oddOutLitP29N11 : ℕ := precomputed% 10816 0x19062e6727278fa7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP29) (slot (80 * 1260) 23 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `29`, even sector. -/
def evenOutLitP29N11 : ℕ := precomputed% 6400 0x1d9df02c73e5b554
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP29) (slot (80 * 1257) 23 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N11 : oddOut 29 11 = oddOutLitP29N11 ∧
    evenOut 29 11 = evenOutLitP29N11 := by
  have h0 := oddGramNodesP29_spec 22
  have h1 := oddGramNodesP29_spec 23
  have h2 := evenGramNodesP29_spec 22
  have h3 := evenGramNodesP29_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N11 : slot 128 (25 * (25 + 1)) (oddOut 29 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 11) = 1 := by
  rw [gramOutP29N11.1, gramOutP29N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B2 : ℕ := precomputed% 20800 0xd811c14be441957c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 8 : ℤ) * pairsWide 650 oddOutLitP29N8)
      ((gramNodeWeight 29 9 : ℤ) * pairsWide 650 oddOutLitP29N9))
      ((gramNodeWeight 29 10 : ℤ) * pairsWide 650 oddOutLitP29N10))
      ((gramNodeWeight 29 11 : ℤ) * pairsWide 650 oddOutLitP29N11))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B2 : (oddSumLitP29B2 : ℤ) =
    (gramNodeWeight 29 8 : ℤ) * pairsWide 650 (oddOut 29 8) +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 650 (oddOut 29 9) +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 650 (oddOut 29 10) +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 650 (oddOut 29 11) + zBias 256 650 := by
  rw [gramOutP29N8.1, gramOutP29N9.1, gramOutP29N10.1, gramOutP29N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B2 : ℕ := precomputed% 12160 0x3ed8f0707a1f694f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 8 : ℤ) * pairsWide 380 evenOutLitP29N8)
      ((gramNodeWeight 29 9 : ℤ) * pairsWide 380 evenOutLitP29N9))
      ((gramNodeWeight 29 10 : ℤ) * pairsWide 380 evenOutLitP29N10))
      ((gramNodeWeight 29 11 : ℤ) * pairsWide 380 evenOutLitP29N11))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B2 : (evenSumLitP29B2 : ℤ) =
    (gramNodeWeight 29 8 : ℤ) * pairsWide 380 (evenOut 29 8) +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 380 (evenOut 29 9) +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 380 (evenOut 29 10) +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 380 (evenOut 29 11) + zBias 256 380 := by
  rw [gramOutP29N8.2, gramOutP29N9.2, gramOutP29N10.2, gramOutP29N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `29`, odd sector. -/
def oddOutLitP29N12 : ℕ := precomputed% 10816 0xd2b6c74991a40812
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP29) (slot (80 * 1260) 25 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `29`, even sector. -/
def evenOutLitP29N12 : ℕ := precomputed% 6400 0xd86264b383cbb56a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP29) (slot (80 * 1257) 25 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N12 : oddOut 29 12 = oddOutLitP29N12 ∧
    evenOut 29 12 = evenOutLitP29N12 := by
  have h0 := oddGramNodesP29_spec 24
  have h1 := oddGramNodesP29_spec 25
  have h2 := evenGramNodesP29_spec 24
  have h3 := evenGramNodesP29_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N12 : slot 128 (25 * (25 + 1)) (oddOut 29 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 12) = 1 := by
  rw [gramOutP29N12.1, gramOutP29N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `29`, odd sector. -/
def oddOutLitP29N13 : ℕ := precomputed% 10816 0xffb31c14b4be35f3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP29) (slot (80 * 1260) 27 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `29`, even sector. -/
def evenOutLitP29N13 : ℕ := precomputed% 6400 0xf62b817aa0184c8e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP29) (slot (80 * 1257) 27 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N13 : oddOut 29 13 = oddOutLitP29N13 ∧
    evenOut 29 13 = evenOutLitP29N13 := by
  have h0 := oddGramNodesP29_spec 26
  have h1 := oddGramNodesP29_spec 27
  have h2 := evenGramNodesP29_spec 26
  have h3 := evenGramNodesP29_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N13 : slot 128 (25 * (25 + 1)) (oddOut 29 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 13) = 1 := by
  rw [gramOutP29N13.1, gramOutP29N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `29`, odd sector. -/
def oddOutLitP29N14 : ℕ := precomputed% 10816 0x7a13a93485e44d03
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP29) (slot (80 * 1260) 29 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `29`, even sector. -/
def evenOutLitP29N14 : ℕ := precomputed% 6400 0x2954fee76cdc4813
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP29) (slot (80 * 1257) 29 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N14 : oddOut 29 14 = oddOutLitP29N14 ∧
    evenOut 29 14 = evenOutLitP29N14 := by
  have h0 := oddGramNodesP29_spec 28
  have h1 := oddGramNodesP29_spec 29
  have h2 := evenGramNodesP29_spec 28
  have h3 := evenGramNodesP29_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N14 : slot 128 (25 * (25 + 1)) (oddOut 29 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 14) = 1 := by
  rw [gramOutP29N14.1, gramOutP29N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `29`, odd sector. -/
def oddOutLitP29N15 : ℕ := precomputed% 10816 0x9d49e05a9a35a5ce
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP29) (slot (80 * 1260) 31 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `29`, even sector. -/
def evenOutLitP29N15 : ℕ := precomputed% 6400 0x096f5f2fbd1d7eaf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP29) (slot (80 * 1257) 31 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N15 : oddOut 29 15 = oddOutLitP29N15 ∧
    evenOut 29 15 = evenOutLitP29N15 := by
  have h0 := oddGramNodesP29_spec 30
  have h1 := oddGramNodesP29_spec 31
  have h2 := evenGramNodesP29_spec 30
  have h3 := evenGramNodesP29_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N15 : slot 128 (25 * (25 + 1)) (oddOut 29 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 15) = 1 := by
  rw [gramOutP29N15.1, gramOutP29N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B3 : ℕ := precomputed% 20800 0x84c03fd58a7c9113
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 12 : ℤ) * pairsWide 650 oddOutLitP29N12)
      ((gramNodeWeight 29 13 : ℤ) * pairsWide 650 oddOutLitP29N13))
      ((gramNodeWeight 29 14 : ℤ) * pairsWide 650 oddOutLitP29N14))
      ((gramNodeWeight 29 15 : ℤ) * pairsWide 650 oddOutLitP29N15))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B3 : (oddSumLitP29B3 : ℤ) =
    (gramNodeWeight 29 12 : ℤ) * pairsWide 650 (oddOut 29 12) +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 650 (oddOut 29 13) +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 650 (oddOut 29 14) +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 650 (oddOut 29 15) + zBias 256 650 := by
  rw [gramOutP29N12.1, gramOutP29N13.1, gramOutP29N14.1, gramOutP29N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B3 : ℕ := precomputed% 12160 0xbceca6b9396fb4d6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 12 : ℤ) * pairsWide 380 evenOutLitP29N12)
      ((gramNodeWeight 29 13 : ℤ) * pairsWide 380 evenOutLitP29N13))
      ((gramNodeWeight 29 14 : ℤ) * pairsWide 380 evenOutLitP29N14))
      ((gramNodeWeight 29 15 : ℤ) * pairsWide 380 evenOutLitP29N15))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B3 : (evenSumLitP29B3 : ℤ) =
    (gramNodeWeight 29 12 : ℤ) * pairsWide 380 (evenOut 29 12) +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 380 (evenOut 29 13) +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 380 (evenOut 29 14) +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 380 (evenOut 29 15) + zBias 256 380 := by
  rw [gramOutP29N12.2, gramOutP29N13.2, gramOutP29N14.2, gramOutP29N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
