/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `14`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `14`, odd sector. -/
def oddOutLitP14N0 : ℕ := precomputed% 10816 0xf20a3982a37fa5f7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP14) (slot (80 * 1260) 1 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `14`, even sector. -/
def evenOutLitP14N0 : ℕ := precomputed% 6400 0x2ae1d5233af5a6f7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP14) (slot (80 * 1257) 1 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N0 : oddOut 14 0 = oddOutLitP14N0 ∧
    evenOut 14 0 = evenOutLitP14N0 := by
  have h0 := oddGramNodesP14_spec 0
  have h1 := oddGramNodesP14_spec 1
  have h2 := evenGramNodesP14_spec 0
  have h3 := evenGramNodesP14_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N0 : slot 128 (25 * (25 + 1)) (oddOut 14 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 0) = 1 := by
  rw [gramOutP14N0.1, gramOutP14N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `14`, odd sector. -/
def oddOutLitP14N1 : ℕ := precomputed% 10816 0xbf2682f430e33834
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP14) (slot (80 * 1260) 3 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `14`, even sector. -/
def evenOutLitP14N1 : ℕ := precomputed% 6400 0x296973f50d64e76d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP14) (slot (80 * 1257) 3 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N1 : oddOut 14 1 = oddOutLitP14N1 ∧
    evenOut 14 1 = evenOutLitP14N1 := by
  have h0 := oddGramNodesP14_spec 2
  have h1 := oddGramNodesP14_spec 3
  have h2 := evenGramNodesP14_spec 2
  have h3 := evenGramNodesP14_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N1 : slot 128 (25 * (25 + 1)) (oddOut 14 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 1) = 1 := by
  rw [gramOutP14N1.1, gramOutP14N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `14`, odd sector. -/
def oddOutLitP14N2 : ℕ := precomputed% 10816 0x3321ca23d56956ab
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP14) (slot (80 * 1260) 5 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `14`, even sector. -/
def evenOutLitP14N2 : ℕ := precomputed% 6400 0xa67103c1caa2273b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP14) (slot (80 * 1257) 5 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N2 : oddOut 14 2 = oddOutLitP14N2 ∧
    evenOut 14 2 = evenOutLitP14N2 := by
  have h0 := oddGramNodesP14_spec 4
  have h1 := oddGramNodesP14_spec 5
  have h2 := evenGramNodesP14_spec 4
  have h3 := evenGramNodesP14_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N2 : slot 128 (25 * (25 + 1)) (oddOut 14 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 2) = 1 := by
  rw [gramOutP14N2.1, gramOutP14N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `14`, odd sector. -/
def oddOutLitP14N3 : ℕ := precomputed% 10816 0x5cbf8424ca0b60ec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP14) (slot (80 * 1260) 7 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `14`, even sector. -/
def evenOutLitP14N3 : ℕ := precomputed% 6400 0x5c4d47f57cbe845e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP14) (slot (80 * 1257) 7 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N3 : oddOut 14 3 = oddOutLitP14N3 ∧
    evenOut 14 3 = evenOutLitP14N3 := by
  have h0 := oddGramNodesP14_spec 6
  have h1 := oddGramNodesP14_spec 7
  have h2 := evenGramNodesP14_spec 6
  have h3 := evenGramNodesP14_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N3 : slot 128 (25 * (25 + 1)) (oddOut 14 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 3) = 1 := by
  rw [gramOutP14N3.1, gramOutP14N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `14`, odd sector, plus the
bias. -/
def oddSumLitP14B0 : ℕ := precomputed% 20800 0x1bca9af51922a32f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 0 : ℤ) * pairsWide 650 oddOutLitP14N0)
      ((gramNodeWeight 14 1 : ℤ) * pairsWide 650 oddOutLitP14N1))
      ((gramNodeWeight 14 2 : ℤ) * pairsWide 650 oddOutLitP14N2))
      ((gramNodeWeight 14 3 : ℤ) * pairsWide 650 oddOutLitP14N3))
    (zBias 256 650)))

/-- On panel `14`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP14B0 : (oddSumLitP14B0 : ℤ) =
    (gramNodeWeight 14 0 : ℤ) * pairsWide 650 (oddOut 14 0) +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 650 (oddOut 14 1) +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 650 (oddOut 14 2) +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 650 (oddOut 14 3) + zBias 256 650 := by
  rw [gramOutP14N0.1, gramOutP14N1.1, gramOutP14N2.1, gramOutP14N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `14`, even sector, plus the
bias. -/
def evenSumLitP14B0 : ℕ := precomputed% 12160 0x885b2326594a2e01
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 0 : ℤ) * pairsWide 380 evenOutLitP14N0)
      ((gramNodeWeight 14 1 : ℤ) * pairsWide 380 evenOutLitP14N1))
      ((gramNodeWeight 14 2 : ℤ) * pairsWide 380 evenOutLitP14N2))
      ((gramNodeWeight 14 3 : ℤ) * pairsWide 380 evenOutLitP14N3))
    (zBias 256 380)))

/-- On panel `14`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP14B0 : (evenSumLitP14B0 : ℤ) =
    (gramNodeWeight 14 0 : ℤ) * pairsWide 380 (evenOut 14 0) +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 380 (evenOut 14 1) +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 380 (evenOut 14 2) +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 380 (evenOut 14 3) + zBias 256 380 := by
  rw [gramOutP14N0.2, gramOutP14N1.2, gramOutP14N2.2, gramOutP14N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `14`, odd sector. -/
def oddOutLitP14N4 : ℕ := precomputed% 10816 0xa0f19622839ed50f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP14) (slot (80 * 1260) 9 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `14`, even sector. -/
def evenOutLitP14N4 : ℕ := precomputed% 6400 0x64ceade9983a9ff0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP14) (slot (80 * 1257) 9 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N4 : oddOut 14 4 = oddOutLitP14N4 ∧
    evenOut 14 4 = evenOutLitP14N4 := by
  have h0 := oddGramNodesP14_spec 8
  have h1 := oddGramNodesP14_spec 9
  have h2 := evenGramNodesP14_spec 8
  have h3 := evenGramNodesP14_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N4 : slot 128 (25 * (25 + 1)) (oddOut 14 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 4) = 1 := by
  rw [gramOutP14N4.1, gramOutP14N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `14`, odd sector. -/
def oddOutLitP14N5 : ℕ := precomputed% 10816 0x28d08ff2479c0411
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP14) (slot (80 * 1260) 11 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `14`, even sector. -/
def evenOutLitP14N5 : ℕ := precomputed% 6400 0xc458dd5ad18d4dbb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP14) (slot (80 * 1257) 11 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N5 : oddOut 14 5 = oddOutLitP14N5 ∧
    evenOut 14 5 = evenOutLitP14N5 := by
  have h0 := oddGramNodesP14_spec 10
  have h1 := oddGramNodesP14_spec 11
  have h2 := evenGramNodesP14_spec 10
  have h3 := evenGramNodesP14_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N5 : slot 128 (25 * (25 + 1)) (oddOut 14 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 5) = 1 := by
  rw [gramOutP14N5.1, gramOutP14N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `14`, odd sector. -/
def oddOutLitP14N6 : ℕ := precomputed% 10816 0x2f748c9d31497c61
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP14) (slot (80 * 1260) 13 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `14`, even sector. -/
def evenOutLitP14N6 : ℕ := precomputed% 6400 0xb50478b28989b1cf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP14) (slot (80 * 1257) 13 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N6 : oddOut 14 6 = oddOutLitP14N6 ∧
    evenOut 14 6 = evenOutLitP14N6 := by
  have h0 := oddGramNodesP14_spec 12
  have h1 := oddGramNodesP14_spec 13
  have h2 := evenGramNodesP14_spec 12
  have h3 := evenGramNodesP14_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N6 : slot 128 (25 * (25 + 1)) (oddOut 14 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 6) = 1 := by
  rw [gramOutP14N6.1, gramOutP14N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `14`, odd sector. -/
def oddOutLitP14N7 : ℕ := precomputed% 10816 0xb23b0a674c535de6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP14) (slot (80 * 1260) 15 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `14`, even sector. -/
def evenOutLitP14N7 : ℕ := precomputed% 6400 0x8ea1637c9a9739bd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP14) (slot (80 * 1257) 15 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N7 : oddOut 14 7 = oddOutLitP14N7 ∧
    evenOut 14 7 = evenOutLitP14N7 := by
  have h0 := oddGramNodesP14_spec 14
  have h1 := oddGramNodesP14_spec 15
  have h2 := evenGramNodesP14_spec 14
  have h3 := evenGramNodesP14_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N7 : slot 128 (25 * (25 + 1)) (oddOut 14 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 7) = 1 := by
  rw [gramOutP14N7.1, gramOutP14N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `14`, odd sector, plus the
bias. -/
def oddSumLitP14B1 : ℕ := precomputed% 20800 0xb3112025a7e0b4d7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 4 : ℤ) * pairsWide 650 oddOutLitP14N4)
      ((gramNodeWeight 14 5 : ℤ) * pairsWide 650 oddOutLitP14N5))
      ((gramNodeWeight 14 6 : ℤ) * pairsWide 650 oddOutLitP14N6))
      ((gramNodeWeight 14 7 : ℤ) * pairsWide 650 oddOutLitP14N7))
    (zBias 256 650)))

/-- On panel `14`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP14B1 : (oddSumLitP14B1 : ℤ) =
    (gramNodeWeight 14 4 : ℤ) * pairsWide 650 (oddOut 14 4) +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 650 (oddOut 14 5) +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 650 (oddOut 14 6) +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 650 (oddOut 14 7) + zBias 256 650 := by
  rw [gramOutP14N4.1, gramOutP14N5.1, gramOutP14N6.1, gramOutP14N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `14`, even sector, plus the
bias. -/
def evenSumLitP14B1 : ℕ := precomputed% 12160 0x118621d8aea04a96
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 4 : ℤ) * pairsWide 380 evenOutLitP14N4)
      ((gramNodeWeight 14 5 : ℤ) * pairsWide 380 evenOutLitP14N5))
      ((gramNodeWeight 14 6 : ℤ) * pairsWide 380 evenOutLitP14N6))
      ((gramNodeWeight 14 7 : ℤ) * pairsWide 380 evenOutLitP14N7))
    (zBias 256 380)))

/-- On panel `14`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP14B1 : (evenSumLitP14B1 : ℤ) =
    (gramNodeWeight 14 4 : ℤ) * pairsWide 380 (evenOut 14 4) +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 380 (evenOut 14 5) +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 380 (evenOut 14 6) +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 380 (evenOut 14 7) + zBias 256 380 := by
  rw [gramOutP14N4.2, gramOutP14N5.2, gramOutP14N6.2, gramOutP14N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
