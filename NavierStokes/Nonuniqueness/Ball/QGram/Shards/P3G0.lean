/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `3`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `3`, odd sector. -/
def oddOutLitP3N0 : ℕ := precomputed% 10816 0x7bfb0d8abc380c17
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP3) (slot (80 * 1260) 1 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `3`, even sector. -/
def evenOutLitP3N0 : ℕ := precomputed% 6400 0x154c09da49c38485
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP3) (slot (80 * 1257) 1 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N0 : oddOut 3 0 = oddOutLitP3N0 ∧
    evenOut 3 0 = evenOutLitP3N0 := by
  have h0 := oddGramNodesP3_spec 0
  have h1 := oddGramNodesP3_spec 1
  have h2 := evenGramNodesP3_spec 0
  have h3 := evenGramNodesP3_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N0 : slot 128 (25 * (25 + 1)) (oddOut 3 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 0) = 1 := by
  rw [gramOutP3N0.1, gramOutP3N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `3`, odd sector. -/
def oddOutLitP3N1 : ℕ := precomputed% 10816 0x47b8f5c00137c7f9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP3) (slot (80 * 1260) 3 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `3`, even sector. -/
def evenOutLitP3N1 : ℕ := precomputed% 6400 0x45a39381958ac81a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP3) (slot (80 * 1257) 3 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N1 : oddOut 3 1 = oddOutLitP3N1 ∧
    evenOut 3 1 = evenOutLitP3N1 := by
  have h0 := oddGramNodesP3_spec 2
  have h1 := oddGramNodesP3_spec 3
  have h2 := evenGramNodesP3_spec 2
  have h3 := evenGramNodesP3_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N1 : slot 128 (25 * (25 + 1)) (oddOut 3 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 1) = 1 := by
  rw [gramOutP3N1.1, gramOutP3N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `3`, odd sector. -/
def oddOutLitP3N2 : ℕ := precomputed% 10816 0x9f62e9cd603aea9a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP3) (slot (80 * 1260) 5 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `3`, even sector. -/
def evenOutLitP3N2 : ℕ := precomputed% 6400 0xfabbac8e4697fc60
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP3) (slot (80 * 1257) 5 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N2 : oddOut 3 2 = oddOutLitP3N2 ∧
    evenOut 3 2 = evenOutLitP3N2 := by
  have h0 := oddGramNodesP3_spec 4
  have h1 := oddGramNodesP3_spec 5
  have h2 := evenGramNodesP3_spec 4
  have h3 := evenGramNodesP3_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N2 : slot 128 (25 * (25 + 1)) (oddOut 3 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 2) = 1 := by
  rw [gramOutP3N2.1, gramOutP3N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `3`, odd sector. -/
def oddOutLitP3N3 : ℕ := precomputed% 10816 0x2a1de580fbdacd85
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP3) (slot (80 * 1260) 7 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `3`, even sector. -/
def evenOutLitP3N3 : ℕ := precomputed% 6400 0x4358d2212c10174f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP3) (slot (80 * 1257) 7 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N3 : oddOut 3 3 = oddOutLitP3N3 ∧
    evenOut 3 3 = evenOutLitP3N3 := by
  have h0 := oddGramNodesP3_spec 6
  have h1 := oddGramNodesP3_spec 7
  have h2 := evenGramNodesP3_spec 6
  have h3 := evenGramNodesP3_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N3 : slot 128 (25 * (25 + 1)) (oddOut 3 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 3) = 1 := by
  rw [gramOutP3N3.1, gramOutP3N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `3`, odd sector, plus the
bias. -/
def oddSumLitP3B0 : ℕ := precomputed% 20800 0xa5bf4d445177f6f2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 0 : ℤ) * pairsWide 650 oddOutLitP3N0)
      ((gramNodeWeight 3 1 : ℤ) * pairsWide 650 oddOutLitP3N1))
      ((gramNodeWeight 3 2 : ℤ) * pairsWide 650 oddOutLitP3N2))
      ((gramNodeWeight 3 3 : ℤ) * pairsWide 650 oddOutLitP3N3))
    (zBias 256 650)))

/-- On panel `3`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP3B0 : (oddSumLitP3B0 : ℤ) =
    (gramNodeWeight 3 0 : ℤ) * pairsWide 650 (oddOut 3 0) +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 650 (oddOut 3 1) +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 650 (oddOut 3 2) +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 650 (oddOut 3 3) + zBias 256 650 := by
  rw [gramOutP3N0.1, gramOutP3N1.1, gramOutP3N2.1, gramOutP3N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `3`, even sector, plus the
bias. -/
def evenSumLitP3B0 : ℕ := precomputed% 12160 0x2dc9a42a428fde42
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 0 : ℤ) * pairsWide 380 evenOutLitP3N0)
      ((gramNodeWeight 3 1 : ℤ) * pairsWide 380 evenOutLitP3N1))
      ((gramNodeWeight 3 2 : ℤ) * pairsWide 380 evenOutLitP3N2))
      ((gramNodeWeight 3 3 : ℤ) * pairsWide 380 evenOutLitP3N3))
    (zBias 256 380)))

/-- On panel `3`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP3B0 : (evenSumLitP3B0 : ℤ) =
    (gramNodeWeight 3 0 : ℤ) * pairsWide 380 (evenOut 3 0) +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 380 (evenOut 3 1) +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 380 (evenOut 3 2) +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 380 (evenOut 3 3) + zBias 256 380 := by
  rw [gramOutP3N0.2, gramOutP3N1.2, gramOutP3N2.2, gramOutP3N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `3`, odd sector. -/
def oddOutLitP3N4 : ℕ := precomputed% 10816 0x95191af4d1e5ddbb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP3) (slot (80 * 1260) 9 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `3`, even sector. -/
def evenOutLitP3N4 : ℕ := precomputed% 6400 0x931dc4917e62187c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP3) (slot (80 * 1257) 9 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N4 : oddOut 3 4 = oddOutLitP3N4 ∧
    evenOut 3 4 = evenOutLitP3N4 := by
  have h0 := oddGramNodesP3_spec 8
  have h1 := oddGramNodesP3_spec 9
  have h2 := evenGramNodesP3_spec 8
  have h3 := evenGramNodesP3_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N4 : slot 128 (25 * (25 + 1)) (oddOut 3 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 4) = 1 := by
  rw [gramOutP3N4.1, gramOutP3N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `3`, odd sector. -/
def oddOutLitP3N5 : ℕ := precomputed% 10816 0xb419f0f101f85c5d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP3) (slot (80 * 1260) 11 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `3`, even sector. -/
def evenOutLitP3N5 : ℕ := precomputed% 6400 0x19201c0d1749beb9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP3) (slot (80 * 1257) 11 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N5 : oddOut 3 5 = oddOutLitP3N5 ∧
    evenOut 3 5 = evenOutLitP3N5 := by
  have h0 := oddGramNodesP3_spec 10
  have h1 := oddGramNodesP3_spec 11
  have h2 := evenGramNodesP3_spec 10
  have h3 := evenGramNodesP3_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N5 : slot 128 (25 * (25 + 1)) (oddOut 3 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 5) = 1 := by
  rw [gramOutP3N5.1, gramOutP3N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `3`, odd sector. -/
def oddOutLitP3N6 : ℕ := precomputed% 10816 0x79dc3b30cacbd0ed
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP3) (slot (80 * 1260) 13 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `3`, even sector. -/
def evenOutLitP3N6 : ℕ := precomputed% 6400 0x599701801180f884
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP3) (slot (80 * 1257) 13 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N6 : oddOut 3 6 = oddOutLitP3N6 ∧
    evenOut 3 6 = evenOutLitP3N6 := by
  have h0 := oddGramNodesP3_spec 12
  have h1 := oddGramNodesP3_spec 13
  have h2 := evenGramNodesP3_spec 12
  have h3 := evenGramNodesP3_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N6 : slot 128 (25 * (25 + 1)) (oddOut 3 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 6) = 1 := by
  rw [gramOutP3N6.1, gramOutP3N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `3`, odd sector. -/
def oddOutLitP3N7 : ℕ := precomputed% 10816 0x3796450752e7b91b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP3) (slot (80 * 1260) 15 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `3`, even sector. -/
def evenOutLitP3N7 : ℕ := precomputed% 6400 0x287a647fbb1bb17f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP3) (slot (80 * 1257) 15 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N7 : oddOut 3 7 = oddOutLitP3N7 ∧
    evenOut 3 7 = evenOutLitP3N7 := by
  have h0 := oddGramNodesP3_spec 14
  have h1 := oddGramNodesP3_spec 15
  have h2 := evenGramNodesP3_spec 14
  have h3 := evenGramNodesP3_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N7 : slot 128 (25 * (25 + 1)) (oddOut 3 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 7) = 1 := by
  rw [gramOutP3N7.1, gramOutP3N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `3`, odd sector, plus the
bias. -/
def oddSumLitP3B1 : ℕ := precomputed% 20800 0x3c48ca795da0eab8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 4 : ℤ) * pairsWide 650 oddOutLitP3N4)
      ((gramNodeWeight 3 5 : ℤ) * pairsWide 650 oddOutLitP3N5))
      ((gramNodeWeight 3 6 : ℤ) * pairsWide 650 oddOutLitP3N6))
      ((gramNodeWeight 3 7 : ℤ) * pairsWide 650 oddOutLitP3N7))
    (zBias 256 650)))

/-- On panel `3`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP3B1 : (oddSumLitP3B1 : ℤ) =
    (gramNodeWeight 3 4 : ℤ) * pairsWide 650 (oddOut 3 4) +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 650 (oddOut 3 5) +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 650 (oddOut 3 6) +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 650 (oddOut 3 7) + zBias 256 650 := by
  rw [gramOutP3N4.1, gramOutP3N5.1, gramOutP3N6.1, gramOutP3N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `3`, even sector, plus the
bias. -/
def evenSumLitP3B1 : ℕ := precomputed% 12160 0x8bac4c2db9be6bd3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 4 : ℤ) * pairsWide 380 evenOutLitP3N4)
      ((gramNodeWeight 3 5 : ℤ) * pairsWide 380 evenOutLitP3N5))
      ((gramNodeWeight 3 6 : ℤ) * pairsWide 380 evenOutLitP3N6))
      ((gramNodeWeight 3 7 : ℤ) * pairsWide 380 evenOutLitP3N7))
    (zBias 256 380)))

/-- On panel `3`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP3B1 : (evenSumLitP3B1 : ℤ) =
    (gramNodeWeight 3 4 : ℤ) * pairsWide 380 (evenOut 3 4) +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 380 (evenOut 3 5) +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 380 (evenOut 3 6) +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 380 (evenOut 3 7) + zBias 256 380 := by
  rw [gramOutP3N4.2, gramOutP3N5.2, gramOutP3N6.2, gramOutP3N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
