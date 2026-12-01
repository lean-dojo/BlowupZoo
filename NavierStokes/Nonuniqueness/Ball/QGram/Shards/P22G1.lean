/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `22`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `22`, odd sector. -/
def oddOutLitP22N8 : ℕ := precomputed% 10816 0x1ccbc7ae03473d24
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP22) (slot (80 * 1260) 17 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `22`, even sector. -/
def evenOutLitP22N8 : ℕ := precomputed% 6400 0xd6dda6e5d415ef40
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP22) (slot (80 * 1257) 17 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N8 : oddOut 22 8 = oddOutLitP22N8 ∧
    evenOut 22 8 = evenOutLitP22N8 := by
  have h0 := oddGramNodesP22_spec 16
  have h1 := oddGramNodesP22_spec 17
  have h2 := evenGramNodesP22_spec 16
  have h3 := evenGramNodesP22_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N8 : slot 128 (25 * (25 + 1)) (oddOut 22 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 8) = 1 := by
  rw [gramOutP22N8.1, gramOutP22N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `22`, odd sector. -/
def oddOutLitP22N9 : ℕ := precomputed% 10816 0x070b22f55a6318ce
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP22) (slot (80 * 1260) 19 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `22`, even sector. -/
def evenOutLitP22N9 : ℕ := precomputed% 6400 0x40e018e7e5856a7f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP22) (slot (80 * 1257) 19 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N9 : oddOut 22 9 = oddOutLitP22N9 ∧
    evenOut 22 9 = evenOutLitP22N9 := by
  have h0 := oddGramNodesP22_spec 18
  have h1 := oddGramNodesP22_spec 19
  have h2 := evenGramNodesP22_spec 18
  have h3 := evenGramNodesP22_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N9 : slot 128 (25 * (25 + 1)) (oddOut 22 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 9) = 1 := by
  rw [gramOutP22N9.1, gramOutP22N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `22`, odd sector. -/
def oddOutLitP22N10 : ℕ := precomputed% 10816 0xdf939f5429540c2f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP22) (slot (80 * 1260) 21 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `22`, even sector. -/
def evenOutLitP22N10 : ℕ := precomputed% 6400 0xf0d8194406dd1519
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP22) (slot (80 * 1257) 21 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N10 : oddOut 22 10 = oddOutLitP22N10 ∧
    evenOut 22 10 = evenOutLitP22N10 := by
  have h0 := oddGramNodesP22_spec 20
  have h1 := oddGramNodesP22_spec 21
  have h2 := evenGramNodesP22_spec 20
  have h3 := evenGramNodesP22_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N10 : slot 128 (25 * (25 + 1)) (oddOut 22 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 10) = 1 := by
  rw [gramOutP22N10.1, gramOutP22N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `22`, odd sector. -/
def oddOutLitP22N11 : ℕ := precomputed% 10816 0x02e366267ec64072
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP22) (slot (80 * 1260) 23 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `22`, even sector. -/
def evenOutLitP22N11 : ℕ := precomputed% 6400 0x13e924f53e5287b3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP22) (slot (80 * 1257) 23 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N11 : oddOut 22 11 = oddOutLitP22N11 ∧
    evenOut 22 11 = evenOutLitP22N11 := by
  have h0 := oddGramNodesP22_spec 22
  have h1 := oddGramNodesP22_spec 23
  have h2 := evenGramNodesP22_spec 22
  have h3 := evenGramNodesP22_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N11 : slot 128 (25 * (25 + 1)) (oddOut 22 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 11) = 1 := by
  rw [gramOutP22N11.1, gramOutP22N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `22`, odd sector, plus the
bias. -/
def oddSumLitP22B2 : ℕ := precomputed% 20800 0x9d140583e2141f18
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 8 : ℤ) * pairsWide 650 oddOutLitP22N8)
      ((gramNodeWeight 22 9 : ℤ) * pairsWide 650 oddOutLitP22N9))
      ((gramNodeWeight 22 10 : ℤ) * pairsWide 650 oddOutLitP22N10))
      ((gramNodeWeight 22 11 : ℤ) * pairsWide 650 oddOutLitP22N11))
    (zBias 256 650)))

/-- On panel `22`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP22B2 : (oddSumLitP22B2 : ℤ) =
    (gramNodeWeight 22 8 : ℤ) * pairsWide 650 (oddOut 22 8) +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 650 (oddOut 22 9) +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 650 (oddOut 22 10) +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 650 (oddOut 22 11) + zBias 256 650 := by
  rw [gramOutP22N8.1, gramOutP22N9.1, gramOutP22N10.1, gramOutP22N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `22`, even sector, plus the
bias. -/
def evenSumLitP22B2 : ℕ := precomputed% 12160 0xdfe8b19c9e203f9b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 8 : ℤ) * pairsWide 380 evenOutLitP22N8)
      ((gramNodeWeight 22 9 : ℤ) * pairsWide 380 evenOutLitP22N9))
      ((gramNodeWeight 22 10 : ℤ) * pairsWide 380 evenOutLitP22N10))
      ((gramNodeWeight 22 11 : ℤ) * pairsWide 380 evenOutLitP22N11))
    (zBias 256 380)))

/-- On panel `22`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP22B2 : (evenSumLitP22B2 : ℤ) =
    (gramNodeWeight 22 8 : ℤ) * pairsWide 380 (evenOut 22 8) +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 380 (evenOut 22 9) +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 380 (evenOut 22 10) +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 380 (evenOut 22 11) + zBias 256 380 := by
  rw [gramOutP22N8.2, gramOutP22N9.2, gramOutP22N10.2, gramOutP22N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `22`, odd sector. -/
def oddOutLitP22N12 : ℕ := precomputed% 10816 0x7fc655ce153708e6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP22) (slot (80 * 1260) 25 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `22`, even sector. -/
def evenOutLitP22N12 : ℕ := precomputed% 6400 0x256c123d044d777a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP22) (slot (80 * 1257) 25 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N12 : oddOut 22 12 = oddOutLitP22N12 ∧
    evenOut 22 12 = evenOutLitP22N12 := by
  have h0 := oddGramNodesP22_spec 24
  have h1 := oddGramNodesP22_spec 25
  have h2 := evenGramNodesP22_spec 24
  have h3 := evenGramNodesP22_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N12 : slot 128 (25 * (25 + 1)) (oddOut 22 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 12) = 1 := by
  rw [gramOutP22N12.1, gramOutP22N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `22`, odd sector. -/
def oddOutLitP22N13 : ℕ := precomputed% 10816 0x123ca60e89957cfa
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP22) (slot (80 * 1260) 27 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `22`, even sector. -/
def evenOutLitP22N13 : ℕ := precomputed% 6400 0x6b34d6be28d07075
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP22) (slot (80 * 1257) 27 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N13 : oddOut 22 13 = oddOutLitP22N13 ∧
    evenOut 22 13 = evenOutLitP22N13 := by
  have h0 := oddGramNodesP22_spec 26
  have h1 := oddGramNodesP22_spec 27
  have h2 := evenGramNodesP22_spec 26
  have h3 := evenGramNodesP22_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N13 : slot 128 (25 * (25 + 1)) (oddOut 22 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 13) = 1 := by
  rw [gramOutP22N13.1, gramOutP22N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `22`, odd sector. -/
def oddOutLitP22N14 : ℕ := precomputed% 10816 0xf3eefccf476caa16
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP22) (slot (80 * 1260) 29 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `22`, even sector. -/
def evenOutLitP22N14 : ℕ := precomputed% 6400 0x0541f12a8118d582
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP22) (slot (80 * 1257) 29 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N14 : oddOut 22 14 = oddOutLitP22N14 ∧
    evenOut 22 14 = evenOutLitP22N14 := by
  have h0 := oddGramNodesP22_spec 28
  have h1 := oddGramNodesP22_spec 29
  have h2 := evenGramNodesP22_spec 28
  have h3 := evenGramNodesP22_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N14 : slot 128 (25 * (25 + 1)) (oddOut 22 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 14) = 1 := by
  rw [gramOutP22N14.1, gramOutP22N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `22`, odd sector. -/
def oddOutLitP22N15 : ℕ := precomputed% 10816 0xd0ac80433789b192
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP22) (slot (80 * 1260) 31 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `22`, even sector. -/
def evenOutLitP22N15 : ℕ := precomputed% 6400 0xbbcc022a182a7334
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP22) (slot (80 * 1257) 31 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N15 : oddOut 22 15 = oddOutLitP22N15 ∧
    evenOut 22 15 = evenOutLitP22N15 := by
  have h0 := oddGramNodesP22_spec 30
  have h1 := oddGramNodesP22_spec 31
  have h2 := evenGramNodesP22_spec 30
  have h3 := evenGramNodesP22_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N15 : slot 128 (25 * (25 + 1)) (oddOut 22 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 15) = 1 := by
  rw [gramOutP22N15.1, gramOutP22N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `22`, odd sector, plus the
bias. -/
def oddSumLitP22B3 : ℕ := precomputed% 20800 0xbe79171df3785230
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 12 : ℤ) * pairsWide 650 oddOutLitP22N12)
      ((gramNodeWeight 22 13 : ℤ) * pairsWide 650 oddOutLitP22N13))
      ((gramNodeWeight 22 14 : ℤ) * pairsWide 650 oddOutLitP22N14))
      ((gramNodeWeight 22 15 : ℤ) * pairsWide 650 oddOutLitP22N15))
    (zBias 256 650)))

/-- On panel `22`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP22B3 : (oddSumLitP22B3 : ℤ) =
    (gramNodeWeight 22 12 : ℤ) * pairsWide 650 (oddOut 22 12) +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 650 (oddOut 22 13) +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 650 (oddOut 22 14) +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 650 (oddOut 22 15) + zBias 256 650 := by
  rw [gramOutP22N12.1, gramOutP22N13.1, gramOutP22N14.1, gramOutP22N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `22`, even sector, plus the
bias. -/
def evenSumLitP22B3 : ℕ := precomputed% 12160 0x843351d661f3fdc6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 12 : ℤ) * pairsWide 380 evenOutLitP22N12)
      ((gramNodeWeight 22 13 : ℤ) * pairsWide 380 evenOutLitP22N13))
      ((gramNodeWeight 22 14 : ℤ) * pairsWide 380 evenOutLitP22N14))
      ((gramNodeWeight 22 15 : ℤ) * pairsWide 380 evenOutLitP22N15))
    (zBias 256 380)))

/-- On panel `22`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP22B3 : (evenSumLitP22B3 : ℤ) =
    (gramNodeWeight 22 12 : ℤ) * pairsWide 380 (evenOut 22 12) +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 380 (evenOut 22 13) +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 380 (evenOut 22 14) +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 380 (evenOut 22 15) + zBias 256 380 := by
  rw [gramOutP22N12.2, gramOutP22N13.2, gramOutP22N14.2, gramOutP22N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
