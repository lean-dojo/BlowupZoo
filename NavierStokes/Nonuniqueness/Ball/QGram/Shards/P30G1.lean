/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `30`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `30`, odd sector. -/
def oddOutLitP30N8 : ℕ := precomputed% 10816 0x1ade97108651dbc1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP30) (slot (80 * 1260) 17 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `30`, even sector. -/
def evenOutLitP30N8 : ℕ := precomputed% 6400 0xa5d442cc39fcd5fe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP30) (slot (80 * 1257) 17 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N8 : oddOut 30 8 = oddOutLitP30N8 ∧
    evenOut 30 8 = evenOutLitP30N8 := by
  have h0 := oddGramNodesP30_spec 16
  have h1 := oddGramNodesP30_spec 17
  have h2 := evenGramNodesP30_spec 16
  have h3 := evenGramNodesP30_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N8 : slot 128 (25 * (25 + 1)) (oddOut 30 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 8) = 1 := by
  rw [gramOutP30N8.1, gramOutP30N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `30`, odd sector. -/
def oddOutLitP30N9 : ℕ := precomputed% 10816 0xe637004c087666f8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP30) (slot (80 * 1260) 19 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `30`, even sector. -/
def evenOutLitP30N9 : ℕ := precomputed% 6400 0xa17920575ba16168
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP30) (slot (80 * 1257) 19 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N9 : oddOut 30 9 = oddOutLitP30N9 ∧
    evenOut 30 9 = evenOutLitP30N9 := by
  have h0 := oddGramNodesP30_spec 18
  have h1 := oddGramNodesP30_spec 19
  have h2 := evenGramNodesP30_spec 18
  have h3 := evenGramNodesP30_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N9 : slot 128 (25 * (25 + 1)) (oddOut 30 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 9) = 1 := by
  rw [gramOutP30N9.1, gramOutP30N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `30`, odd sector. -/
def oddOutLitP30N10 : ℕ := precomputed% 10816 0xc219460835778189
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP30) (slot (80 * 1260) 21 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `30`, even sector. -/
def evenOutLitP30N10 : ℕ := precomputed% 6400 0x71a1f749970f3b9d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP30) (slot (80 * 1257) 21 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N10 : oddOut 30 10 = oddOutLitP30N10 ∧
    evenOut 30 10 = evenOutLitP30N10 := by
  have h0 := oddGramNodesP30_spec 20
  have h1 := oddGramNodesP30_spec 21
  have h2 := evenGramNodesP30_spec 20
  have h3 := evenGramNodesP30_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N10 : slot 128 (25 * (25 + 1)) (oddOut 30 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 10) = 1 := by
  rw [gramOutP30N10.1, gramOutP30N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `30`, odd sector. -/
def oddOutLitP30N11 : ℕ := precomputed% 10816 0x7547acdaa40a2e8b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP30) (slot (80 * 1260) 23 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `30`, even sector. -/
def evenOutLitP30N11 : ℕ := precomputed% 6400 0xf76db405531db2ca
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP30) (slot (80 * 1257) 23 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N11 : oddOut 30 11 = oddOutLitP30N11 ∧
    evenOut 30 11 = evenOutLitP30N11 := by
  have h0 := oddGramNodesP30_spec 22
  have h1 := oddGramNodesP30_spec 23
  have h2 := evenGramNodesP30_spec 22
  have h3 := evenGramNodesP30_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N11 : slot 128 (25 * (25 + 1)) (oddOut 30 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 11) = 1 := by
  rw [gramOutP30N11.1, gramOutP30N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B2 : ℕ := precomputed% 20800 0xdcdc7a51650fbf66
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 8 : ℤ) * pairsWide 650 oddOutLitP30N8)
      ((gramNodeWeight 30 9 : ℤ) * pairsWide 650 oddOutLitP30N9))
      ((gramNodeWeight 30 10 : ℤ) * pairsWide 650 oddOutLitP30N10))
      ((gramNodeWeight 30 11 : ℤ) * pairsWide 650 oddOutLitP30N11))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B2 : (oddSumLitP30B2 : ℤ) =
    (gramNodeWeight 30 8 : ℤ) * pairsWide 650 (oddOut 30 8) +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 650 (oddOut 30 9) +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 650 (oddOut 30 10) +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 650 (oddOut 30 11) + zBias 256 650 := by
  rw [gramOutP30N8.1, gramOutP30N9.1, gramOutP30N10.1, gramOutP30N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B2 : ℕ := precomputed% 12160 0x536d78817969078f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 8 : ℤ) * pairsWide 380 evenOutLitP30N8)
      ((gramNodeWeight 30 9 : ℤ) * pairsWide 380 evenOutLitP30N9))
      ((gramNodeWeight 30 10 : ℤ) * pairsWide 380 evenOutLitP30N10))
      ((gramNodeWeight 30 11 : ℤ) * pairsWide 380 evenOutLitP30N11))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B2 : (evenSumLitP30B2 : ℤ) =
    (gramNodeWeight 30 8 : ℤ) * pairsWide 380 (evenOut 30 8) +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 380 (evenOut 30 9) +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 380 (evenOut 30 10) +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 380 (evenOut 30 11) + zBias 256 380 := by
  rw [gramOutP30N8.2, gramOutP30N9.2, gramOutP30N10.2, gramOutP30N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `30`, odd sector. -/
def oddOutLitP30N12 : ℕ := precomputed% 10816 0x7e6c94075dd8703a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP30) (slot (80 * 1260) 25 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `30`, even sector. -/
def evenOutLitP30N12 : ℕ := precomputed% 6400 0x4078991bf9983ed8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP30) (slot (80 * 1257) 25 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N12 : oddOut 30 12 = oddOutLitP30N12 ∧
    evenOut 30 12 = evenOutLitP30N12 := by
  have h0 := oddGramNodesP30_spec 24
  have h1 := oddGramNodesP30_spec 25
  have h2 := evenGramNodesP30_spec 24
  have h3 := evenGramNodesP30_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N12 : slot 128 (25 * (25 + 1)) (oddOut 30 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 12) = 1 := by
  rw [gramOutP30N12.1, gramOutP30N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `30`, odd sector. -/
def oddOutLitP30N13 : ℕ := precomputed% 10816 0x1b1e82c2a7b5c542
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP30) (slot (80 * 1260) 27 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `30`, even sector. -/
def evenOutLitP30N13 : ℕ := precomputed% 6400 0xf69acd5658a07f70
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP30) (slot (80 * 1257) 27 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N13 : oddOut 30 13 = oddOutLitP30N13 ∧
    evenOut 30 13 = evenOutLitP30N13 := by
  have h0 := oddGramNodesP30_spec 26
  have h1 := oddGramNodesP30_spec 27
  have h2 := evenGramNodesP30_spec 26
  have h3 := evenGramNodesP30_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N13 : slot 128 (25 * (25 + 1)) (oddOut 30 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 13) = 1 := by
  rw [gramOutP30N13.1, gramOutP30N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `30`, odd sector. -/
def oddOutLitP30N14 : ℕ := precomputed% 10816 0x55d8538985426033
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP30) (slot (80 * 1260) 29 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `30`, even sector. -/
def evenOutLitP30N14 : ℕ := precomputed% 6400 0x77c1fd56a49ddd1a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP30) (slot (80 * 1257) 29 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N14 : oddOut 30 14 = oddOutLitP30N14 ∧
    evenOut 30 14 = evenOutLitP30N14 := by
  have h0 := oddGramNodesP30_spec 28
  have h1 := oddGramNodesP30_spec 29
  have h2 := evenGramNodesP30_spec 28
  have h3 := evenGramNodesP30_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N14 : slot 128 (25 * (25 + 1)) (oddOut 30 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 14) = 1 := by
  rw [gramOutP30N14.1, gramOutP30N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `30`, odd sector. -/
def oddOutLitP30N15 : ℕ := precomputed% 10816 0x64ec899ee86f090f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP30) (slot (80 * 1260) 31 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `30`, even sector. -/
def evenOutLitP30N15 : ℕ := precomputed% 6400 0x657b46ae90f6c2e8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP30) (slot (80 * 1257) 31 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N15 : oddOut 30 15 = oddOutLitP30N15 ∧
    evenOut 30 15 = evenOutLitP30N15 := by
  have h0 := oddGramNodesP30_spec 30
  have h1 := oddGramNodesP30_spec 31
  have h2 := evenGramNodesP30_spec 30
  have h3 := evenGramNodesP30_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N15 : slot 128 (25 * (25 + 1)) (oddOut 30 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 15) = 1 := by
  rw [gramOutP30N15.1, gramOutP30N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B3 : ℕ := precomputed% 20800 0xdc501c1b759c8f03
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 12 : ℤ) * pairsWide 650 oddOutLitP30N12)
      ((gramNodeWeight 30 13 : ℤ) * pairsWide 650 oddOutLitP30N13))
      ((gramNodeWeight 30 14 : ℤ) * pairsWide 650 oddOutLitP30N14))
      ((gramNodeWeight 30 15 : ℤ) * pairsWide 650 oddOutLitP30N15))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B3 : (oddSumLitP30B3 : ℤ) =
    (gramNodeWeight 30 12 : ℤ) * pairsWide 650 (oddOut 30 12) +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 650 (oddOut 30 13) +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 650 (oddOut 30 14) +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 650 (oddOut 30 15) + zBias 256 650 := by
  rw [gramOutP30N12.1, gramOutP30N13.1, gramOutP30N14.1, gramOutP30N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B3 : ℕ := precomputed% 12160 0x9c48f9e602393bb1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 12 : ℤ) * pairsWide 380 evenOutLitP30N12)
      ((gramNodeWeight 30 13 : ℤ) * pairsWide 380 evenOutLitP30N13))
      ((gramNodeWeight 30 14 : ℤ) * pairsWide 380 evenOutLitP30N14))
      ((gramNodeWeight 30 15 : ℤ) * pairsWide 380 evenOutLitP30N15))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B3 : (evenSumLitP30B3 : ℤ) =
    (gramNodeWeight 30 12 : ℤ) * pairsWide 380 (evenOut 30 12) +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 380 (evenOut 30 13) +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 380 (evenOut 30 14) +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 380 (evenOut 30 15) + zBias 256 380 := by
  rw [gramOutP30N12.2, gramOutP30N13.2, gramOutP30N14.2, gramOutP30N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
