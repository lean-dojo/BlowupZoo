/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `1`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `1`, odd sector. -/
def oddOutLitP1N0 : ℕ := precomputed% 10816 0xe4c9f69f8410f6b1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP1) (slot (80 * 1260) 1 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `1`, even sector. -/
def evenOutLitP1N0 : ℕ := precomputed% 6400 0xf5ba5ea73277f41f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP1) (slot (80 * 1257) 1 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N0 : oddOut 1 0 = oddOutLitP1N0 ∧
    evenOut 1 0 = evenOutLitP1N0 := by
  have h0 := oddGramNodesP1_spec 0
  have h1 := oddGramNodesP1_spec 1
  have h2 := evenGramNodesP1_spec 0
  have h3 := evenGramNodesP1_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N0 : slot 128 (25 * (25 + 1)) (oddOut 1 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 0) = 1 := by
  rw [gramOutP1N0.1, gramOutP1N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `1`, odd sector. -/
def oddOutLitP1N1 : ℕ := precomputed% 10816 0xb8e29d8c1405468f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP1) (slot (80 * 1260) 3 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `1`, even sector. -/
def evenOutLitP1N1 : ℕ := precomputed% 6400 0x6b3ab408dc6a8c9c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP1) (slot (80 * 1257) 3 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N1 : oddOut 1 1 = oddOutLitP1N1 ∧
    evenOut 1 1 = evenOutLitP1N1 := by
  have h0 := oddGramNodesP1_spec 2
  have h1 := oddGramNodesP1_spec 3
  have h2 := evenGramNodesP1_spec 2
  have h3 := evenGramNodesP1_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N1 : slot 128 (25 * (25 + 1)) (oddOut 1 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 1) = 1 := by
  rw [gramOutP1N1.1, gramOutP1N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `1`, odd sector. -/
def oddOutLitP1N2 : ℕ := precomputed% 10816 0x1d33327aacad27d8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP1) (slot (80 * 1260) 5 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `1`, even sector. -/
def evenOutLitP1N2 : ℕ := precomputed% 6400 0xa8ee4a342ba28cae
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP1) (slot (80 * 1257) 5 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N2 : oddOut 1 2 = oddOutLitP1N2 ∧
    evenOut 1 2 = evenOutLitP1N2 := by
  have h0 := oddGramNodesP1_spec 4
  have h1 := oddGramNodesP1_spec 5
  have h2 := evenGramNodesP1_spec 4
  have h3 := evenGramNodesP1_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N2 : slot 128 (25 * (25 + 1)) (oddOut 1 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 2) = 1 := by
  rw [gramOutP1N2.1, gramOutP1N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `1`, odd sector. -/
def oddOutLitP1N3 : ℕ := precomputed% 10816 0x2ff23d1dc0e03486
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP1) (slot (80 * 1260) 7 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `1`, even sector. -/
def evenOutLitP1N3 : ℕ := precomputed% 6400 0x0d0931c6284624ce
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP1) (slot (80 * 1257) 7 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N3 : oddOut 1 3 = oddOutLitP1N3 ∧
    evenOut 1 3 = evenOutLitP1N3 := by
  have h0 := oddGramNodesP1_spec 6
  have h1 := oddGramNodesP1_spec 7
  have h2 := evenGramNodesP1_spec 6
  have h3 := evenGramNodesP1_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N3 : slot 128 (25 * (25 + 1)) (oddOut 1 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 3) = 1 := by
  rw [gramOutP1N3.1, gramOutP1N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `1`, odd sector, plus the
bias. -/
def oddSumLitP1B0 : ℕ := precomputed% 20800 0x5aa874c96d295286
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 0 : ℤ) * pairsWide 650 oddOutLitP1N0)
      ((gramNodeWeight 1 1 : ℤ) * pairsWide 650 oddOutLitP1N1))
      ((gramNodeWeight 1 2 : ℤ) * pairsWide 650 oddOutLitP1N2))
      ((gramNodeWeight 1 3 : ℤ) * pairsWide 650 oddOutLitP1N3))
    (zBias 256 650)))

/-- On panel `1`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP1B0 : (oddSumLitP1B0 : ℤ) =
    (gramNodeWeight 1 0 : ℤ) * pairsWide 650 (oddOut 1 0) +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 650 (oddOut 1 1) +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 650 (oddOut 1 2) +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 650 (oddOut 1 3) + zBias 256 650 := by
  rw [gramOutP1N0.1, gramOutP1N1.1, gramOutP1N2.1, gramOutP1N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `1`, even sector, plus the
bias. -/
def evenSumLitP1B0 : ℕ := precomputed% 12160 0x20997de8873b6472
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 0 : ℤ) * pairsWide 380 evenOutLitP1N0)
      ((gramNodeWeight 1 1 : ℤ) * pairsWide 380 evenOutLitP1N1))
      ((gramNodeWeight 1 2 : ℤ) * pairsWide 380 evenOutLitP1N2))
      ((gramNodeWeight 1 3 : ℤ) * pairsWide 380 evenOutLitP1N3))
    (zBias 256 380)))

/-- On panel `1`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP1B0 : (evenSumLitP1B0 : ℤ) =
    (gramNodeWeight 1 0 : ℤ) * pairsWide 380 (evenOut 1 0) +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 380 (evenOut 1 1) +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 380 (evenOut 1 2) +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 380 (evenOut 1 3) + zBias 256 380 := by
  rw [gramOutP1N0.2, gramOutP1N1.2, gramOutP1N2.2, gramOutP1N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `1`, odd sector. -/
def oddOutLitP1N4 : ℕ := precomputed% 10816 0xbaedb8490da5621d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP1) (slot (80 * 1260) 9 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `1`, even sector. -/
def evenOutLitP1N4 : ℕ := precomputed% 6400 0xad5f7399a3b11c4b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP1) (slot (80 * 1257) 9 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N4 : oddOut 1 4 = oddOutLitP1N4 ∧
    evenOut 1 4 = evenOutLitP1N4 := by
  have h0 := oddGramNodesP1_spec 8
  have h1 := oddGramNodesP1_spec 9
  have h2 := evenGramNodesP1_spec 8
  have h3 := evenGramNodesP1_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N4 : slot 128 (25 * (25 + 1)) (oddOut 1 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 4) = 1 := by
  rw [gramOutP1N4.1, gramOutP1N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `1`, odd sector. -/
def oddOutLitP1N5 : ℕ := precomputed% 10816 0x1cb110c151b1d318
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP1) (slot (80 * 1260) 11 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `1`, even sector. -/
def evenOutLitP1N5 : ℕ := precomputed% 6400 0xab383062d525dc33
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP1) (slot (80 * 1257) 11 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N5 : oddOut 1 5 = oddOutLitP1N5 ∧
    evenOut 1 5 = evenOutLitP1N5 := by
  have h0 := oddGramNodesP1_spec 10
  have h1 := oddGramNodesP1_spec 11
  have h2 := evenGramNodesP1_spec 10
  have h3 := evenGramNodesP1_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N5 : slot 128 (25 * (25 + 1)) (oddOut 1 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 5) = 1 := by
  rw [gramOutP1N5.1, gramOutP1N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `1`, odd sector. -/
def oddOutLitP1N6 : ℕ := precomputed% 10816 0xd08db50314568260
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP1) (slot (80 * 1260) 13 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `1`, even sector. -/
def evenOutLitP1N6 : ℕ := precomputed% 6400 0xd30a59354b809c09
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP1) (slot (80 * 1257) 13 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N6 : oddOut 1 6 = oddOutLitP1N6 ∧
    evenOut 1 6 = evenOutLitP1N6 := by
  have h0 := oddGramNodesP1_spec 12
  have h1 := oddGramNodesP1_spec 13
  have h2 := evenGramNodesP1_spec 12
  have h3 := evenGramNodesP1_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N6 : slot 128 (25 * (25 + 1)) (oddOut 1 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 6) = 1 := by
  rw [gramOutP1N6.1, gramOutP1N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `1`, odd sector. -/
def oddOutLitP1N7 : ℕ := precomputed% 10816 0x5e4c0022e8781da6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP1) (slot (80 * 1260) 15 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `1`, even sector. -/
def evenOutLitP1N7 : ℕ := precomputed% 6400 0x0aa6c60d98088313
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP1) (slot (80 * 1257) 15 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N7 : oddOut 1 7 = oddOutLitP1N7 ∧
    evenOut 1 7 = evenOutLitP1N7 := by
  have h0 := oddGramNodesP1_spec 14
  have h1 := oddGramNodesP1_spec 15
  have h2 := evenGramNodesP1_spec 14
  have h3 := evenGramNodesP1_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N7 : slot 128 (25 * (25 + 1)) (oddOut 1 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 7) = 1 := by
  rw [gramOutP1N7.1, gramOutP1N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `1`, odd sector, plus the
bias. -/
def oddSumLitP1B1 : ℕ := precomputed% 20800 0x1f7c4c6d2880a12a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 4 : ℤ) * pairsWide 650 oddOutLitP1N4)
      ((gramNodeWeight 1 5 : ℤ) * pairsWide 650 oddOutLitP1N5))
      ((gramNodeWeight 1 6 : ℤ) * pairsWide 650 oddOutLitP1N6))
      ((gramNodeWeight 1 7 : ℤ) * pairsWide 650 oddOutLitP1N7))
    (zBias 256 650)))

/-- On panel `1`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP1B1 : (oddSumLitP1B1 : ℤ) =
    (gramNodeWeight 1 4 : ℤ) * pairsWide 650 (oddOut 1 4) +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 650 (oddOut 1 5) +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 650 (oddOut 1 6) +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 650 (oddOut 1 7) + zBias 256 650 := by
  rw [gramOutP1N4.1, gramOutP1N5.1, gramOutP1N6.1, gramOutP1N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `1`, even sector, plus the
bias. -/
def evenSumLitP1B1 : ℕ := precomputed% 12160 0x12e2aa3caf6e4b1c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 4 : ℤ) * pairsWide 380 evenOutLitP1N4)
      ((gramNodeWeight 1 5 : ℤ) * pairsWide 380 evenOutLitP1N5))
      ((gramNodeWeight 1 6 : ℤ) * pairsWide 380 evenOutLitP1N6))
      ((gramNodeWeight 1 7 : ℤ) * pairsWide 380 evenOutLitP1N7))
    (zBias 256 380)))

/-- On panel `1`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP1B1 : (evenSumLitP1B1 : ℤ) =
    (gramNodeWeight 1 4 : ℤ) * pairsWide 380 (evenOut 1 4) +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 380 (evenOut 1 5) +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 380 (evenOut 1 6) +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 380 (evenOut 1 7) + zBias 256 380 := by
  rw [gramOutP1N4.2, gramOutP1N5.2, gramOutP1N6.2, gramOutP1N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
