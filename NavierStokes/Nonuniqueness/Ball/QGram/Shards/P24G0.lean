/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `24`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `24`, odd sector. -/
def oddOutLitP24N0 : ℕ := precomputed% 10816 0x0ed4ec5dbe114f48
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP24) (slot (80 * 1260) 1 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `24`, even sector. -/
def evenOutLitP24N0 : ℕ := precomputed% 6400 0xb2ac4df6d7965acd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP24) (slot (80 * 1257) 1 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N0 : oddOut 24 0 = oddOutLitP24N0 ∧
    evenOut 24 0 = evenOutLitP24N0 := by
  have h0 := oddGramNodesP24_spec 0
  have h1 := oddGramNodesP24_spec 1
  have h2 := evenGramNodesP24_spec 0
  have h3 := evenGramNodesP24_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N0 : slot 128 (25 * (25 + 1)) (oddOut 24 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 0) = 1 := by
  rw [gramOutP24N0.1, gramOutP24N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `24`, odd sector. -/
def oddOutLitP24N1 : ℕ := precomputed% 10816 0xf2d9d72e9a2d960f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP24) (slot (80 * 1260) 3 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `24`, even sector. -/
def evenOutLitP24N1 : ℕ := precomputed% 6400 0x2e7ac63f389fa40f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP24) (slot (80 * 1257) 3 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N1 : oddOut 24 1 = oddOutLitP24N1 ∧
    evenOut 24 1 = evenOutLitP24N1 := by
  have h0 := oddGramNodesP24_spec 2
  have h1 := oddGramNodesP24_spec 3
  have h2 := evenGramNodesP24_spec 2
  have h3 := evenGramNodesP24_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N1 : slot 128 (25 * (25 + 1)) (oddOut 24 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 1) = 1 := by
  rw [gramOutP24N1.1, gramOutP24N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `24`, odd sector. -/
def oddOutLitP24N2 : ℕ := precomputed% 10816 0x670f2d79eff3828b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP24) (slot (80 * 1260) 5 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `24`, even sector. -/
def evenOutLitP24N2 : ℕ := precomputed% 6400 0x00dcebaff428e020
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP24) (slot (80 * 1257) 5 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N2 : oddOut 24 2 = oddOutLitP24N2 ∧
    evenOut 24 2 = evenOutLitP24N2 := by
  have h0 := oddGramNodesP24_spec 4
  have h1 := oddGramNodesP24_spec 5
  have h2 := evenGramNodesP24_spec 4
  have h3 := evenGramNodesP24_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N2 : slot 128 (25 * (25 + 1)) (oddOut 24 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 2) = 1 := by
  rw [gramOutP24N2.1, gramOutP24N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `24`, odd sector. -/
def oddOutLitP24N3 : ℕ := precomputed% 10816 0x061edc8f3d068a63
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP24) (slot (80 * 1260) 7 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `24`, even sector. -/
def evenOutLitP24N3 : ℕ := precomputed% 6400 0xb0fddcc2a17c95f8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP24) (slot (80 * 1257) 7 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N3 : oddOut 24 3 = oddOutLitP24N3 ∧
    evenOut 24 3 = evenOutLitP24N3 := by
  have h0 := oddGramNodesP24_spec 6
  have h1 := oddGramNodesP24_spec 7
  have h2 := evenGramNodesP24_spec 6
  have h3 := evenGramNodesP24_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N3 : slot 128 (25 * (25 + 1)) (oddOut 24 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 3) = 1 := by
  rw [gramOutP24N3.1, gramOutP24N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B0 : ℕ := precomputed% 20800 0x895793e72cd6d3b3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 0 : ℤ) * pairsWide 650 oddOutLitP24N0)
      ((gramNodeWeight 24 1 : ℤ) * pairsWide 650 oddOutLitP24N1))
      ((gramNodeWeight 24 2 : ℤ) * pairsWide 650 oddOutLitP24N2))
      ((gramNodeWeight 24 3 : ℤ) * pairsWide 650 oddOutLitP24N3))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B0 : (oddSumLitP24B0 : ℤ) =
    (gramNodeWeight 24 0 : ℤ) * pairsWide 650 (oddOut 24 0) +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 650 (oddOut 24 1) +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 650 (oddOut 24 2) +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 650 (oddOut 24 3) + zBias 256 650 := by
  rw [gramOutP24N0.1, gramOutP24N1.1, gramOutP24N2.1, gramOutP24N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B0 : ℕ := precomputed% 12160 0x095b052a899526be
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 0 : ℤ) * pairsWide 380 evenOutLitP24N0)
      ((gramNodeWeight 24 1 : ℤ) * pairsWide 380 evenOutLitP24N1))
      ((gramNodeWeight 24 2 : ℤ) * pairsWide 380 evenOutLitP24N2))
      ((gramNodeWeight 24 3 : ℤ) * pairsWide 380 evenOutLitP24N3))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B0 : (evenSumLitP24B0 : ℤ) =
    (gramNodeWeight 24 0 : ℤ) * pairsWide 380 (evenOut 24 0) +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 380 (evenOut 24 1) +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 380 (evenOut 24 2) +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 380 (evenOut 24 3) + zBias 256 380 := by
  rw [gramOutP24N0.2, gramOutP24N1.2, gramOutP24N2.2, gramOutP24N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `24`, odd sector. -/
def oddOutLitP24N4 : ℕ := precomputed% 10816 0xc186483df9ee0db8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP24) (slot (80 * 1260) 9 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `24`, even sector. -/
def evenOutLitP24N4 : ℕ := precomputed% 6400 0x0a764420c14ce914
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP24) (slot (80 * 1257) 9 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N4 : oddOut 24 4 = oddOutLitP24N4 ∧
    evenOut 24 4 = evenOutLitP24N4 := by
  have h0 := oddGramNodesP24_spec 8
  have h1 := oddGramNodesP24_spec 9
  have h2 := evenGramNodesP24_spec 8
  have h3 := evenGramNodesP24_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N4 : slot 128 (25 * (25 + 1)) (oddOut 24 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 4) = 1 := by
  rw [gramOutP24N4.1, gramOutP24N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `24`, odd sector. -/
def oddOutLitP24N5 : ℕ := precomputed% 10816 0x3db2b1ce1726961b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP24) (slot (80 * 1260) 11 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `24`, even sector. -/
def evenOutLitP24N5 : ℕ := precomputed% 6400 0xb00f9b981e2078b4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP24) (slot (80 * 1257) 11 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N5 : oddOut 24 5 = oddOutLitP24N5 ∧
    evenOut 24 5 = evenOutLitP24N5 := by
  have h0 := oddGramNodesP24_spec 10
  have h1 := oddGramNodesP24_spec 11
  have h2 := evenGramNodesP24_spec 10
  have h3 := evenGramNodesP24_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N5 : slot 128 (25 * (25 + 1)) (oddOut 24 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 5) = 1 := by
  rw [gramOutP24N5.1, gramOutP24N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `24`, odd sector. -/
def oddOutLitP24N6 : ℕ := precomputed% 10816 0x7523457f6097c71e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP24) (slot (80 * 1260) 13 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `24`, even sector. -/
def evenOutLitP24N6 : ℕ := precomputed% 6400 0xe5edeb7659dd13b6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP24) (slot (80 * 1257) 13 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N6 : oddOut 24 6 = oddOutLitP24N6 ∧
    evenOut 24 6 = evenOutLitP24N6 := by
  have h0 := oddGramNodesP24_spec 12
  have h1 := oddGramNodesP24_spec 13
  have h2 := evenGramNodesP24_spec 12
  have h3 := evenGramNodesP24_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N6 : slot 128 (25 * (25 + 1)) (oddOut 24 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 6) = 1 := by
  rw [gramOutP24N6.1, gramOutP24N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `24`, odd sector. -/
def oddOutLitP24N7 : ℕ := precomputed% 10816 0xffec2176bd4cc50d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP24) (slot (80 * 1260) 15 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `24`, even sector. -/
def evenOutLitP24N7 : ℕ := precomputed% 6400 0x650b9d63e8e72483
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP24) (slot (80 * 1257) 15 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N7 : oddOut 24 7 = oddOutLitP24N7 ∧
    evenOut 24 7 = evenOutLitP24N7 := by
  have h0 := oddGramNodesP24_spec 14
  have h1 := oddGramNodesP24_spec 15
  have h2 := evenGramNodesP24_spec 14
  have h3 := evenGramNodesP24_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N7 : slot 128 (25 * (25 + 1)) (oddOut 24 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 7) = 1 := by
  rw [gramOutP24N7.1, gramOutP24N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B1 : ℕ := precomputed% 20800 0x6e245acb43bd455f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 4 : ℤ) * pairsWide 650 oddOutLitP24N4)
      ((gramNodeWeight 24 5 : ℤ) * pairsWide 650 oddOutLitP24N5))
      ((gramNodeWeight 24 6 : ℤ) * pairsWide 650 oddOutLitP24N6))
      ((gramNodeWeight 24 7 : ℤ) * pairsWide 650 oddOutLitP24N7))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B1 : (oddSumLitP24B1 : ℤ) =
    (gramNodeWeight 24 4 : ℤ) * pairsWide 650 (oddOut 24 4) +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 650 (oddOut 24 5) +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 650 (oddOut 24 6) +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 650 (oddOut 24 7) + zBias 256 650 := by
  rw [gramOutP24N4.1, gramOutP24N5.1, gramOutP24N6.1, gramOutP24N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B1 : ℕ := precomputed% 12160 0x37631fb49228de26
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 4 : ℤ) * pairsWide 380 evenOutLitP24N4)
      ((gramNodeWeight 24 5 : ℤ) * pairsWide 380 evenOutLitP24N5))
      ((gramNodeWeight 24 6 : ℤ) * pairsWide 380 evenOutLitP24N6))
      ((gramNodeWeight 24 7 : ℤ) * pairsWide 380 evenOutLitP24N7))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B1 : (evenSumLitP24B1 : ℤ) =
    (gramNodeWeight 24 4 : ℤ) * pairsWide 380 (evenOut 24 4) +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 380 (evenOut 24 5) +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 380 (evenOut 24 6) +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 380 (evenOut 24 7) + zBias 256 380 := by
  rw [gramOutP24N4.2, gramOutP24N5.2, gramOutP24N6.2, gramOutP24N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
