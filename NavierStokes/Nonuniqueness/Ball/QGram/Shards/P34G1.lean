/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `34`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `34`, odd sector. -/
def oddOutLitP34N8 : ℕ := precomputed% 10816 0x2c15a4c860869e7e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP34) (slot (80 * 1260) 17 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `34`, even sector. -/
def evenOutLitP34N8 : ℕ := precomputed% 6400 0xd9efd2d5310ed17f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP34) (slot (80 * 1257) 17 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N8 : oddOut 34 8 = oddOutLitP34N8 ∧
    evenOut 34 8 = evenOutLitP34N8 := by
  have h0 := oddGramNodesP34_spec 16
  have h1 := oddGramNodesP34_spec 17
  have h2 := evenGramNodesP34_spec 16
  have h3 := evenGramNodesP34_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N8 : slot 128 (25 * (25 + 1)) (oddOut 34 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 8) = 1 := by
  rw [gramOutP34N8.1, gramOutP34N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `34`, odd sector. -/
def oddOutLitP34N9 : ℕ := precomputed% 10816 0xb792d6ebbb498a3f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP34) (slot (80 * 1260) 19 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `34`, even sector. -/
def evenOutLitP34N9 : ℕ := precomputed% 6400 0x30f7f58f9c530f09
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP34) (slot (80 * 1257) 19 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N9 : oddOut 34 9 = oddOutLitP34N9 ∧
    evenOut 34 9 = evenOutLitP34N9 := by
  have h0 := oddGramNodesP34_spec 18
  have h1 := oddGramNodesP34_spec 19
  have h2 := evenGramNodesP34_spec 18
  have h3 := evenGramNodesP34_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N9 : slot 128 (25 * (25 + 1)) (oddOut 34 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 9) = 1 := by
  rw [gramOutP34N9.1, gramOutP34N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `34`, odd sector. -/
def oddOutLitP34N10 : ℕ := precomputed% 10816 0x35fa9c3d7a5e87c8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP34) (slot (80 * 1260) 21 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `34`, even sector. -/
def evenOutLitP34N10 : ℕ := precomputed% 6400 0x7dea15afac4ba3a1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP34) (slot (80 * 1257) 21 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N10 : oddOut 34 10 = oddOutLitP34N10 ∧
    evenOut 34 10 = evenOutLitP34N10 := by
  have h0 := oddGramNodesP34_spec 20
  have h1 := oddGramNodesP34_spec 21
  have h2 := evenGramNodesP34_spec 20
  have h3 := evenGramNodesP34_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N10 : slot 128 (25 * (25 + 1)) (oddOut 34 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 10) = 1 := by
  rw [gramOutP34N10.1, gramOutP34N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `34`, odd sector. -/
def oddOutLitP34N11 : ℕ := precomputed% 10816 0x04171122b4b220ef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP34) (slot (80 * 1260) 23 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `34`, even sector. -/
def evenOutLitP34N11 : ℕ := precomputed% 6400 0x7b6f629d84cb3f73
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP34) (slot (80 * 1257) 23 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N11 : oddOut 34 11 = oddOutLitP34N11 ∧
    evenOut 34 11 = evenOutLitP34N11 := by
  have h0 := oddGramNodesP34_spec 22
  have h1 := oddGramNodesP34_spec 23
  have h2 := evenGramNodesP34_spec 22
  have h3 := evenGramNodesP34_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N11 : slot 128 (25 * (25 + 1)) (oddOut 34 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 11) = 1 := by
  rw [gramOutP34N11.1, gramOutP34N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B2 : ℕ := precomputed% 20800 0xe45ac5394403e235
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 8 : ℤ) * pairsWide 650 oddOutLitP34N8)
      ((gramNodeWeight 34 9 : ℤ) * pairsWide 650 oddOutLitP34N9))
      ((gramNodeWeight 34 10 : ℤ) * pairsWide 650 oddOutLitP34N10))
      ((gramNodeWeight 34 11 : ℤ) * pairsWide 650 oddOutLitP34N11))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B2 : (oddSumLitP34B2 : ℤ) =
    (gramNodeWeight 34 8 : ℤ) * pairsWide 650 (oddOut 34 8) +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 650 (oddOut 34 9) +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 650 (oddOut 34 10) +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 650 (oddOut 34 11) + zBias 256 650 := by
  rw [gramOutP34N8.1, gramOutP34N9.1, gramOutP34N10.1, gramOutP34N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B2 : ℕ := precomputed% 12160 0x01a6d8784fd04845
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 8 : ℤ) * pairsWide 380 evenOutLitP34N8)
      ((gramNodeWeight 34 9 : ℤ) * pairsWide 380 evenOutLitP34N9))
      ((gramNodeWeight 34 10 : ℤ) * pairsWide 380 evenOutLitP34N10))
      ((gramNodeWeight 34 11 : ℤ) * pairsWide 380 evenOutLitP34N11))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B2 : (evenSumLitP34B2 : ℤ) =
    (gramNodeWeight 34 8 : ℤ) * pairsWide 380 (evenOut 34 8) +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 380 (evenOut 34 9) +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 380 (evenOut 34 10) +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 380 (evenOut 34 11) + zBias 256 380 := by
  rw [gramOutP34N8.2, gramOutP34N9.2, gramOutP34N10.2, gramOutP34N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `34`, odd sector. -/
def oddOutLitP34N12 : ℕ := precomputed% 10816 0x55c8f93b491b8076
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP34) (slot (80 * 1260) 25 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `34`, even sector. -/
def evenOutLitP34N12 : ℕ := precomputed% 6400 0xeb5305048d66126f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP34) (slot (80 * 1257) 25 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N12 : oddOut 34 12 = oddOutLitP34N12 ∧
    evenOut 34 12 = evenOutLitP34N12 := by
  have h0 := oddGramNodesP34_spec 24
  have h1 := oddGramNodesP34_spec 25
  have h2 := evenGramNodesP34_spec 24
  have h3 := evenGramNodesP34_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N12 : slot 128 (25 * (25 + 1)) (oddOut 34 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 12) = 1 := by
  rw [gramOutP34N12.1, gramOutP34N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `34`, odd sector. -/
def oddOutLitP34N13 : ℕ := precomputed% 10816 0x78dc2a01a6082d2e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP34) (slot (80 * 1260) 27 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `34`, even sector. -/
def evenOutLitP34N13 : ℕ := precomputed% 6400 0x2a23aec4f486b170
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP34) (slot (80 * 1257) 27 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N13 : oddOut 34 13 = oddOutLitP34N13 ∧
    evenOut 34 13 = evenOutLitP34N13 := by
  have h0 := oddGramNodesP34_spec 26
  have h1 := oddGramNodesP34_spec 27
  have h2 := evenGramNodesP34_spec 26
  have h3 := evenGramNodesP34_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N13 : slot 128 (25 * (25 + 1)) (oddOut 34 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 13) = 1 := by
  rw [gramOutP34N13.1, gramOutP34N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `34`, odd sector. -/
def oddOutLitP34N14 : ℕ := precomputed% 10816 0x672c46077e090feb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP34) (slot (80 * 1260) 29 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `34`, even sector. -/
def evenOutLitP34N14 : ℕ := precomputed% 6400 0x76483f3f8450d9a2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP34) (slot (80 * 1257) 29 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N14 : oddOut 34 14 = oddOutLitP34N14 ∧
    evenOut 34 14 = evenOutLitP34N14 := by
  have h0 := oddGramNodesP34_spec 28
  have h1 := oddGramNodesP34_spec 29
  have h2 := evenGramNodesP34_spec 28
  have h3 := evenGramNodesP34_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N14 : slot 128 (25 * (25 + 1)) (oddOut 34 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 14) = 1 := by
  rw [gramOutP34N14.1, gramOutP34N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `34`, odd sector. -/
def oddOutLitP34N15 : ℕ := precomputed% 10816 0x20a3ba17381e6f05
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP34) (slot (80 * 1260) 31 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `34`, even sector. -/
def evenOutLitP34N15 : ℕ := precomputed% 6400 0x0f2dc7932a439980
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP34) (slot (80 * 1257) 31 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N15 : oddOut 34 15 = oddOutLitP34N15 ∧
    evenOut 34 15 = evenOutLitP34N15 := by
  have h0 := oddGramNodesP34_spec 30
  have h1 := oddGramNodesP34_spec 31
  have h2 := evenGramNodesP34_spec 30
  have h3 := evenGramNodesP34_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N15 : slot 128 (25 * (25 + 1)) (oddOut 34 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 15) = 1 := by
  rw [gramOutP34N15.1, gramOutP34N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B3 : ℕ := precomputed% 20800 0x991bcdf115e058ab
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 12 : ℤ) * pairsWide 650 oddOutLitP34N12)
      ((gramNodeWeight 34 13 : ℤ) * pairsWide 650 oddOutLitP34N13))
      ((gramNodeWeight 34 14 : ℤ) * pairsWide 650 oddOutLitP34N14))
      ((gramNodeWeight 34 15 : ℤ) * pairsWide 650 oddOutLitP34N15))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B3 : (oddSumLitP34B3 : ℤ) =
    (gramNodeWeight 34 12 : ℤ) * pairsWide 650 (oddOut 34 12) +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 650 (oddOut 34 13) +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 650 (oddOut 34 14) +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 650 (oddOut 34 15) + zBias 256 650 := by
  rw [gramOutP34N12.1, gramOutP34N13.1, gramOutP34N14.1, gramOutP34N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B3 : ℕ := precomputed% 12160 0xfa753106e07ed19d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 12 : ℤ) * pairsWide 380 evenOutLitP34N12)
      ((gramNodeWeight 34 13 : ℤ) * pairsWide 380 evenOutLitP34N13))
      ((gramNodeWeight 34 14 : ℤ) * pairsWide 380 evenOutLitP34N14))
      ((gramNodeWeight 34 15 : ℤ) * pairsWide 380 evenOutLitP34N15))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B3 : (evenSumLitP34B3 : ℤ) =
    (gramNodeWeight 34 12 : ℤ) * pairsWide 380 (evenOut 34 12) +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 380 (evenOut 34 13) +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 380 (evenOut 34 14) +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 380 (evenOut 34 15) + zBias 256 380 := by
  rw [gramOutP34N12.2, gramOutP34N13.2, gramOutP34N14.2, gramOutP34N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
