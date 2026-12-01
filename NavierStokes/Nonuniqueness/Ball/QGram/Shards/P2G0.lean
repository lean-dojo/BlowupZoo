/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `2`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `2`, odd sector. -/
def oddOutLitP2N0 : ℕ := precomputed% 10816 0x98b5a6bb93009da1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP2) (slot (80 * 1260) 1 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `2`, even sector. -/
def evenOutLitP2N0 : ℕ := precomputed% 6400 0x097333634e4cf8ff
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP2) (slot (80 * 1257) 1 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N0 : oddOut 2 0 = oddOutLitP2N0 ∧
    evenOut 2 0 = evenOutLitP2N0 := by
  have h0 := oddGramNodesP2_spec 0
  have h1 := oddGramNodesP2_spec 1
  have h2 := evenGramNodesP2_spec 0
  have h3 := evenGramNodesP2_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N0 : slot 128 (25 * (25 + 1)) (oddOut 2 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 0) = 1 := by
  rw [gramOutP2N0.1, gramOutP2N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `2`, odd sector. -/
def oddOutLitP2N1 : ℕ := precomputed% 10816 0xea39a50d7847cbb3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP2) (slot (80 * 1260) 3 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `2`, even sector. -/
def evenOutLitP2N1 : ℕ := precomputed% 6400 0xfcbc34fd9367e0ec
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP2) (slot (80 * 1257) 3 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N1 : oddOut 2 1 = oddOutLitP2N1 ∧
    evenOut 2 1 = evenOutLitP2N1 := by
  have h0 := oddGramNodesP2_spec 2
  have h1 := oddGramNodesP2_spec 3
  have h2 := evenGramNodesP2_spec 2
  have h3 := evenGramNodesP2_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N1 : slot 128 (25 * (25 + 1)) (oddOut 2 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 1) = 1 := by
  rw [gramOutP2N1.1, gramOutP2N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `2`, odd sector. -/
def oddOutLitP2N2 : ℕ := precomputed% 10816 0xb66f840ed396d0cc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP2) (slot (80 * 1260) 5 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `2`, even sector. -/
def evenOutLitP2N2 : ℕ := precomputed% 6400 0x946e0c6e19b6cb58
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP2) (slot (80 * 1257) 5 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N2 : oddOut 2 2 = oddOutLitP2N2 ∧
    evenOut 2 2 = evenOutLitP2N2 := by
  have h0 := oddGramNodesP2_spec 4
  have h1 := oddGramNodesP2_spec 5
  have h2 := evenGramNodesP2_spec 4
  have h3 := evenGramNodesP2_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N2 : slot 128 (25 * (25 + 1)) (oddOut 2 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 2) = 1 := by
  rw [gramOutP2N2.1, gramOutP2N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `2`, odd sector. -/
def oddOutLitP2N3 : ℕ := precomputed% 10816 0x70e0116685c7403b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP2) (slot (80 * 1260) 7 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `2`, even sector. -/
def evenOutLitP2N3 : ℕ := precomputed% 6400 0xe0c60563a4c912b5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP2) (slot (80 * 1257) 7 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N3 : oddOut 2 3 = oddOutLitP2N3 ∧
    evenOut 2 3 = evenOutLitP2N3 := by
  have h0 := oddGramNodesP2_spec 6
  have h1 := oddGramNodesP2_spec 7
  have h2 := evenGramNodesP2_spec 6
  have h3 := evenGramNodesP2_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N3 : slot 128 (25 * (25 + 1)) (oddOut 2 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 3) = 1 := by
  rw [gramOutP2N3.1, gramOutP2N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `2`, odd sector, plus the
bias. -/
def oddSumLitP2B0 : ℕ := precomputed% 20800 0xb1b683124227ef72
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 0 : ℤ) * pairsWide 650 oddOutLitP2N0)
      ((gramNodeWeight 2 1 : ℤ) * pairsWide 650 oddOutLitP2N1))
      ((gramNodeWeight 2 2 : ℤ) * pairsWide 650 oddOutLitP2N2))
      ((gramNodeWeight 2 3 : ℤ) * pairsWide 650 oddOutLitP2N3))
    (zBias 256 650)))

/-- On panel `2`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP2B0 : (oddSumLitP2B0 : ℤ) =
    (gramNodeWeight 2 0 : ℤ) * pairsWide 650 (oddOut 2 0) +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 650 (oddOut 2 1) +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 650 (oddOut 2 2) +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 650 (oddOut 2 3) + zBias 256 650 := by
  rw [gramOutP2N0.1, gramOutP2N1.1, gramOutP2N2.1, gramOutP2N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `2`, even sector, plus the
bias. -/
def evenSumLitP2B0 : ℕ := precomputed% 12160 0x08677bf173e209e4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 0 : ℤ) * pairsWide 380 evenOutLitP2N0)
      ((gramNodeWeight 2 1 : ℤ) * pairsWide 380 evenOutLitP2N1))
      ((gramNodeWeight 2 2 : ℤ) * pairsWide 380 evenOutLitP2N2))
      ((gramNodeWeight 2 3 : ℤ) * pairsWide 380 evenOutLitP2N3))
    (zBias 256 380)))

/-- On panel `2`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP2B0 : (evenSumLitP2B0 : ℤ) =
    (gramNodeWeight 2 0 : ℤ) * pairsWide 380 (evenOut 2 0) +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 380 (evenOut 2 1) +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 380 (evenOut 2 2) +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 380 (evenOut 2 3) + zBias 256 380 := by
  rw [gramOutP2N0.2, gramOutP2N1.2, gramOutP2N2.2, gramOutP2N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `2`, odd sector. -/
def oddOutLitP2N4 : ℕ := precomputed% 10816 0x3e3b5bcc66f8a14e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP2) (slot (80 * 1260) 9 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `2`, even sector. -/
def evenOutLitP2N4 : ℕ := precomputed% 6400 0x92bfaf7a8604d53d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP2) (slot (80 * 1257) 9 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N4 : oddOut 2 4 = oddOutLitP2N4 ∧
    evenOut 2 4 = evenOutLitP2N4 := by
  have h0 := oddGramNodesP2_spec 8
  have h1 := oddGramNodesP2_spec 9
  have h2 := evenGramNodesP2_spec 8
  have h3 := evenGramNodesP2_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N4 : slot 128 (25 * (25 + 1)) (oddOut 2 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 4) = 1 := by
  rw [gramOutP2N4.1, gramOutP2N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `2`, odd sector. -/
def oddOutLitP2N5 : ℕ := precomputed% 10816 0xa1322289ce5523a7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP2) (slot (80 * 1260) 11 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `2`, even sector. -/
def evenOutLitP2N5 : ℕ := precomputed% 6400 0x9269764fbbd39e6d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP2) (slot (80 * 1257) 11 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N5 : oddOut 2 5 = oddOutLitP2N5 ∧
    evenOut 2 5 = evenOutLitP2N5 := by
  have h0 := oddGramNodesP2_spec 10
  have h1 := oddGramNodesP2_spec 11
  have h2 := evenGramNodesP2_spec 10
  have h3 := evenGramNodesP2_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N5 : slot 128 (25 * (25 + 1)) (oddOut 2 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 5) = 1 := by
  rw [gramOutP2N5.1, gramOutP2N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `2`, odd sector. -/
def oddOutLitP2N6 : ℕ := precomputed% 10816 0xb5e2f5998cca9f24
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP2) (slot (80 * 1260) 13 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `2`, even sector. -/
def evenOutLitP2N6 : ℕ := precomputed% 6400 0x51f53121cd0c4ada
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP2) (slot (80 * 1257) 13 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N6 : oddOut 2 6 = oddOutLitP2N6 ∧
    evenOut 2 6 = evenOutLitP2N6 := by
  have h0 := oddGramNodesP2_spec 12
  have h1 := oddGramNodesP2_spec 13
  have h2 := evenGramNodesP2_spec 12
  have h3 := evenGramNodesP2_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N6 : slot 128 (25 * (25 + 1)) (oddOut 2 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 6) = 1 := by
  rw [gramOutP2N6.1, gramOutP2N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `2`, odd sector. -/
def oddOutLitP2N7 : ℕ := precomputed% 10816 0xa743e06b54d6beb8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP2) (slot (80 * 1260) 15 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `2`, even sector. -/
def evenOutLitP2N7 : ℕ := precomputed% 6400 0x785219f68c8638ce
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP2) (slot (80 * 1257) 15 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N7 : oddOut 2 7 = oddOutLitP2N7 ∧
    evenOut 2 7 = evenOutLitP2N7 := by
  have h0 := oddGramNodesP2_spec 14
  have h1 := oddGramNodesP2_spec 15
  have h2 := evenGramNodesP2_spec 14
  have h3 := evenGramNodesP2_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N7 : slot 128 (25 * (25 + 1)) (oddOut 2 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 7) = 1 := by
  rw [gramOutP2N7.1, gramOutP2N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `2`, odd sector, plus the
bias. -/
def oddSumLitP2B1 : ℕ := precomputed% 20800 0xb1236839a48a9070
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 4 : ℤ) * pairsWide 650 oddOutLitP2N4)
      ((gramNodeWeight 2 5 : ℤ) * pairsWide 650 oddOutLitP2N5))
      ((gramNodeWeight 2 6 : ℤ) * pairsWide 650 oddOutLitP2N6))
      ((gramNodeWeight 2 7 : ℤ) * pairsWide 650 oddOutLitP2N7))
    (zBias 256 650)))

/-- On panel `2`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP2B1 : (oddSumLitP2B1 : ℤ) =
    (gramNodeWeight 2 4 : ℤ) * pairsWide 650 (oddOut 2 4) +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 650 (oddOut 2 5) +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 650 (oddOut 2 6) +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 650 (oddOut 2 7) + zBias 256 650 := by
  rw [gramOutP2N4.1, gramOutP2N5.1, gramOutP2N6.1, gramOutP2N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `2`, even sector, plus the
bias. -/
def evenSumLitP2B1 : ℕ := precomputed% 12160 0x882d8ac728e5ad4d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 4 : ℤ) * pairsWide 380 evenOutLitP2N4)
      ((gramNodeWeight 2 5 : ℤ) * pairsWide 380 evenOutLitP2N5))
      ((gramNodeWeight 2 6 : ℤ) * pairsWide 380 evenOutLitP2N6))
      ((gramNodeWeight 2 7 : ℤ) * pairsWide 380 evenOutLitP2N7))
    (zBias 256 380)))

/-- On panel `2`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP2B1 : (evenSumLitP2B1 : ℤ) =
    (gramNodeWeight 2 4 : ℤ) * pairsWide 380 (evenOut 2 4) +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 380 (evenOut 2 5) +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 380 (evenOut 2 6) +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 380 (evenOut 2 7) + zBias 256 380 := by
  rw [gramOutP2N4.2, gramOutP2N5.2, gramOutP2N6.2, gramOutP2N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
