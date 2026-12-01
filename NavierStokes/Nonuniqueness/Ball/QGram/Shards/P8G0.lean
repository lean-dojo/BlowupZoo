/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `8`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `8`, odd sector. -/
def oddOutLitP8N0 : ℕ := precomputed% 10816 0x7f0cb666573dd9f9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP8) (slot (80 * 1260) 1 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `8`, even sector. -/
def evenOutLitP8N0 : ℕ := precomputed% 6400 0x858d10d3b9a76212
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP8) (slot (80 * 1257) 1 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N0 : oddOut 8 0 = oddOutLitP8N0 ∧
    evenOut 8 0 = evenOutLitP8N0 := by
  have h0 := oddGramNodesP8_spec 0
  have h1 := oddGramNodesP8_spec 1
  have h2 := evenGramNodesP8_spec 0
  have h3 := evenGramNodesP8_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N0 : slot 128 (25 * (25 + 1)) (oddOut 8 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 0) = 1 := by
  rw [gramOutP8N0.1, gramOutP8N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `8`, odd sector. -/
def oddOutLitP8N1 : ℕ := precomputed% 10816 0xd86d022e0234545c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP8) (slot (80 * 1260) 3 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `8`, even sector. -/
def evenOutLitP8N1 : ℕ := precomputed% 6400 0x5b488485bfe99190
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP8) (slot (80 * 1257) 3 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N1 : oddOut 8 1 = oddOutLitP8N1 ∧
    evenOut 8 1 = evenOutLitP8N1 := by
  have h0 := oddGramNodesP8_spec 2
  have h1 := oddGramNodesP8_spec 3
  have h2 := evenGramNodesP8_spec 2
  have h3 := evenGramNodesP8_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N1 : slot 128 (25 * (25 + 1)) (oddOut 8 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 1) = 1 := by
  rw [gramOutP8N1.1, gramOutP8N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `8`, odd sector. -/
def oddOutLitP8N2 : ℕ := precomputed% 10816 0xa1add7b21b2fa43f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP8) (slot (80 * 1260) 5 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `8`, even sector. -/
def evenOutLitP8N2 : ℕ := precomputed% 6400 0xecce810aafd115fe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP8) (slot (80 * 1257) 5 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N2 : oddOut 8 2 = oddOutLitP8N2 ∧
    evenOut 8 2 = evenOutLitP8N2 := by
  have h0 := oddGramNodesP8_spec 4
  have h1 := oddGramNodesP8_spec 5
  have h2 := evenGramNodesP8_spec 4
  have h3 := evenGramNodesP8_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N2 : slot 128 (25 * (25 + 1)) (oddOut 8 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 2) = 1 := by
  rw [gramOutP8N2.1, gramOutP8N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `8`, odd sector. -/
def oddOutLitP8N3 : ℕ := precomputed% 10816 0xbf3a12e5baab29d5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP8) (slot (80 * 1260) 7 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `8`, even sector. -/
def evenOutLitP8N3 : ℕ := precomputed% 6400 0x63110351b7d168e7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP8) (slot (80 * 1257) 7 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N3 : oddOut 8 3 = oddOutLitP8N3 ∧
    evenOut 8 3 = evenOutLitP8N3 := by
  have h0 := oddGramNodesP8_spec 6
  have h1 := oddGramNodesP8_spec 7
  have h2 := evenGramNodesP8_spec 6
  have h3 := evenGramNodesP8_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N3 : slot 128 (25 * (25 + 1)) (oddOut 8 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 3) = 1 := by
  rw [gramOutP8N3.1, gramOutP8N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B0 : ℕ := precomputed% 20800 0x961fe8c741cf5e86
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 0 : ℤ) * pairsWide 650 oddOutLitP8N0)
      ((gramNodeWeight 8 1 : ℤ) * pairsWide 650 oddOutLitP8N1))
      ((gramNodeWeight 8 2 : ℤ) * pairsWide 650 oddOutLitP8N2))
      ((gramNodeWeight 8 3 : ℤ) * pairsWide 650 oddOutLitP8N3))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B0 : (oddSumLitP8B0 : ℤ) =
    (gramNodeWeight 8 0 : ℤ) * pairsWide 650 (oddOut 8 0) +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 650 (oddOut 8 1) +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 650 (oddOut 8 2) +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 650 (oddOut 8 3) + zBias 256 650 := by
  rw [gramOutP8N0.1, gramOutP8N1.1, gramOutP8N2.1, gramOutP8N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B0 : ℕ := precomputed% 12160 0xd49cfc714c368e8b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 0 : ℤ) * pairsWide 380 evenOutLitP8N0)
      ((gramNodeWeight 8 1 : ℤ) * pairsWide 380 evenOutLitP8N1))
      ((gramNodeWeight 8 2 : ℤ) * pairsWide 380 evenOutLitP8N2))
      ((gramNodeWeight 8 3 : ℤ) * pairsWide 380 evenOutLitP8N3))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B0 : (evenSumLitP8B0 : ℤ) =
    (gramNodeWeight 8 0 : ℤ) * pairsWide 380 (evenOut 8 0) +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 380 (evenOut 8 1) +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 380 (evenOut 8 2) +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 380 (evenOut 8 3) + zBias 256 380 := by
  rw [gramOutP8N0.2, gramOutP8N1.2, gramOutP8N2.2, gramOutP8N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `8`, odd sector. -/
def oddOutLitP8N4 : ℕ := precomputed% 10816 0x2286144913d9f07a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP8) (slot (80 * 1260) 9 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `8`, even sector. -/
def evenOutLitP8N4 : ℕ := precomputed% 6400 0x665c840bfee53cee
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP8) (slot (80 * 1257) 9 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N4 : oddOut 8 4 = oddOutLitP8N4 ∧
    evenOut 8 4 = evenOutLitP8N4 := by
  have h0 := oddGramNodesP8_spec 8
  have h1 := oddGramNodesP8_spec 9
  have h2 := evenGramNodesP8_spec 8
  have h3 := evenGramNodesP8_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N4 : slot 128 (25 * (25 + 1)) (oddOut 8 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 4) = 1 := by
  rw [gramOutP8N4.1, gramOutP8N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `8`, odd sector. -/
def oddOutLitP8N5 : ℕ := precomputed% 10816 0x0474dca141ba034b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP8) (slot (80 * 1260) 11 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `8`, even sector. -/
def evenOutLitP8N5 : ℕ := precomputed% 6400 0x3087b8e9213ae929
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP8) (slot (80 * 1257) 11 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N5 : oddOut 8 5 = oddOutLitP8N5 ∧
    evenOut 8 5 = evenOutLitP8N5 := by
  have h0 := oddGramNodesP8_spec 10
  have h1 := oddGramNodesP8_spec 11
  have h2 := evenGramNodesP8_spec 10
  have h3 := evenGramNodesP8_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N5 : slot 128 (25 * (25 + 1)) (oddOut 8 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 5) = 1 := by
  rw [gramOutP8N5.1, gramOutP8N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `8`, odd sector. -/
def oddOutLitP8N6 : ℕ := precomputed% 10816 0xc8d30bf1e3803be8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP8) (slot (80 * 1260) 13 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `8`, even sector. -/
def evenOutLitP8N6 : ℕ := precomputed% 6400 0x18dda5b7461f6b07
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP8) (slot (80 * 1257) 13 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N6 : oddOut 8 6 = oddOutLitP8N6 ∧
    evenOut 8 6 = evenOutLitP8N6 := by
  have h0 := oddGramNodesP8_spec 12
  have h1 := oddGramNodesP8_spec 13
  have h2 := evenGramNodesP8_spec 12
  have h3 := evenGramNodesP8_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N6 : slot 128 (25 * (25 + 1)) (oddOut 8 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 6) = 1 := by
  rw [gramOutP8N6.1, gramOutP8N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `8`, odd sector. -/
def oddOutLitP8N7 : ℕ := precomputed% 10816 0x0518034719d2df8b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP8) (slot (80 * 1260) 15 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `8`, even sector. -/
def evenOutLitP8N7 : ℕ := precomputed% 6400 0x5b9b1d7a7e60d28b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP8) (slot (80 * 1257) 15 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N7 : oddOut 8 7 = oddOutLitP8N7 ∧
    evenOut 8 7 = evenOutLitP8N7 := by
  have h0 := oddGramNodesP8_spec 14
  have h1 := oddGramNodesP8_spec 15
  have h2 := evenGramNodesP8_spec 14
  have h3 := evenGramNodesP8_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N7 : slot 128 (25 * (25 + 1)) (oddOut 8 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 7) = 1 := by
  rw [gramOutP8N7.1, gramOutP8N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B1 : ℕ := precomputed% 20800 0x451641b8d4163af2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 4 : ℤ) * pairsWide 650 oddOutLitP8N4)
      ((gramNodeWeight 8 5 : ℤ) * pairsWide 650 oddOutLitP8N5))
      ((gramNodeWeight 8 6 : ℤ) * pairsWide 650 oddOutLitP8N6))
      ((gramNodeWeight 8 7 : ℤ) * pairsWide 650 oddOutLitP8N7))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B1 : (oddSumLitP8B1 : ℤ) =
    (gramNodeWeight 8 4 : ℤ) * pairsWide 650 (oddOut 8 4) +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 650 (oddOut 8 5) +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 650 (oddOut 8 6) +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 650 (oddOut 8 7) + zBias 256 650 := by
  rw [gramOutP8N4.1, gramOutP8N5.1, gramOutP8N6.1, gramOutP8N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B1 : ℕ := precomputed% 12160 0x88ce51bf584942df
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 4 : ℤ) * pairsWide 380 evenOutLitP8N4)
      ((gramNodeWeight 8 5 : ℤ) * pairsWide 380 evenOutLitP8N5))
      ((gramNodeWeight 8 6 : ℤ) * pairsWide 380 evenOutLitP8N6))
      ((gramNodeWeight 8 7 : ℤ) * pairsWide 380 evenOutLitP8N7))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B1 : (evenSumLitP8B1 : ℤ) =
    (gramNodeWeight 8 4 : ℤ) * pairsWide 380 (evenOut 8 4) +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 380 (evenOut 8 5) +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 380 (evenOut 8 6) +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 380 (evenOut 8 7) + zBias 256 380 := by
  rw [gramOutP8N4.2, gramOutP8N5.2, gramOutP8N6.2, gramOutP8N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
