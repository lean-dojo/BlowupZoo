/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `18`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `18`, odd sector. -/
def oddOutLitP18N0 : ℕ := precomputed% 10816 0xe70ab0225864a54e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP18) (slot (80 * 1260) 1 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `18`, even sector. -/
def evenOutLitP18N0 : ℕ := precomputed% 6400 0x051889fea83073cc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP18) (slot (80 * 1257) 1 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N0 : oddOut 18 0 = oddOutLitP18N0 ∧
    evenOut 18 0 = evenOutLitP18N0 := by
  have h0 := oddGramNodesP18_spec 0
  have h1 := oddGramNodesP18_spec 1
  have h2 := evenGramNodesP18_spec 0
  have h3 := evenGramNodesP18_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N0 : slot 128 (25 * (25 + 1)) (oddOut 18 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 0) = 1 := by
  rw [gramOutP18N0.1, gramOutP18N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `18`, odd sector. -/
def oddOutLitP18N1 : ℕ := precomputed% 10816 0xd38ab83f0c4ef272
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP18) (slot (80 * 1260) 3 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `18`, even sector. -/
def evenOutLitP18N1 : ℕ := precomputed% 6400 0x988a4c9f59d93bfc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP18) (slot (80 * 1257) 3 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N1 : oddOut 18 1 = oddOutLitP18N1 ∧
    evenOut 18 1 = evenOutLitP18N1 := by
  have h0 := oddGramNodesP18_spec 2
  have h1 := oddGramNodesP18_spec 3
  have h2 := evenGramNodesP18_spec 2
  have h3 := evenGramNodesP18_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N1 : slot 128 (25 * (25 + 1)) (oddOut 18 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 1) = 1 := by
  rw [gramOutP18N1.1, gramOutP18N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `18`, odd sector. -/
def oddOutLitP18N2 : ℕ := precomputed% 10816 0x3b8bb167e892f209
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP18) (slot (80 * 1260) 5 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `18`, even sector. -/
def evenOutLitP18N2 : ℕ := precomputed% 6400 0x6f0c0dabd64dc625
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP18) (slot (80 * 1257) 5 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N2 : oddOut 18 2 = oddOutLitP18N2 ∧
    evenOut 18 2 = evenOutLitP18N2 := by
  have h0 := oddGramNodesP18_spec 4
  have h1 := oddGramNodesP18_spec 5
  have h2 := evenGramNodesP18_spec 4
  have h3 := evenGramNodesP18_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N2 : slot 128 (25 * (25 + 1)) (oddOut 18 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 2) = 1 := by
  rw [gramOutP18N2.1, gramOutP18N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `18`, odd sector. -/
def oddOutLitP18N3 : ℕ := precomputed% 10816 0x4bf2d6f6e3751960
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP18) (slot (80 * 1260) 7 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `18`, even sector. -/
def evenOutLitP18N3 : ℕ := precomputed% 6400 0x716b58154af0d95e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP18) (slot (80 * 1257) 7 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N3 : oddOut 18 3 = oddOutLitP18N3 ∧
    evenOut 18 3 = evenOutLitP18N3 := by
  have h0 := oddGramNodesP18_spec 6
  have h1 := oddGramNodesP18_spec 7
  have h2 := evenGramNodesP18_spec 6
  have h3 := evenGramNodesP18_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N3 : slot 128 (25 * (25 + 1)) (oddOut 18 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 3) = 1 := by
  rw [gramOutP18N3.1, gramOutP18N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B0 : ℕ := precomputed% 20800 0xdc91c7ef5b55dc5e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 0 : ℤ) * pairsWide 650 oddOutLitP18N0)
      ((gramNodeWeight 18 1 : ℤ) * pairsWide 650 oddOutLitP18N1))
      ((gramNodeWeight 18 2 : ℤ) * pairsWide 650 oddOutLitP18N2))
      ((gramNodeWeight 18 3 : ℤ) * pairsWide 650 oddOutLitP18N3))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B0 : (oddSumLitP18B0 : ℤ) =
    (gramNodeWeight 18 0 : ℤ) * pairsWide 650 (oddOut 18 0) +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 650 (oddOut 18 1) +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 650 (oddOut 18 2) +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 650 (oddOut 18 3) + zBias 256 650 := by
  rw [gramOutP18N0.1, gramOutP18N1.1, gramOutP18N2.1, gramOutP18N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B0 : ℕ := precomputed% 12160 0xb12666579492777a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 0 : ℤ) * pairsWide 380 evenOutLitP18N0)
      ((gramNodeWeight 18 1 : ℤ) * pairsWide 380 evenOutLitP18N1))
      ((gramNodeWeight 18 2 : ℤ) * pairsWide 380 evenOutLitP18N2))
      ((gramNodeWeight 18 3 : ℤ) * pairsWide 380 evenOutLitP18N3))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B0 : (evenSumLitP18B0 : ℤ) =
    (gramNodeWeight 18 0 : ℤ) * pairsWide 380 (evenOut 18 0) +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 380 (evenOut 18 1) +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 380 (evenOut 18 2) +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 380 (evenOut 18 3) + zBias 256 380 := by
  rw [gramOutP18N0.2, gramOutP18N1.2, gramOutP18N2.2, gramOutP18N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `18`, odd sector. -/
def oddOutLitP18N4 : ℕ := precomputed% 10816 0x7df017c7b2044b79
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP18) (slot (80 * 1260) 9 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `18`, even sector. -/
def evenOutLitP18N4 : ℕ := precomputed% 6400 0xdc981b2e7a378a08
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP18) (slot (80 * 1257) 9 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N4 : oddOut 18 4 = oddOutLitP18N4 ∧
    evenOut 18 4 = evenOutLitP18N4 := by
  have h0 := oddGramNodesP18_spec 8
  have h1 := oddGramNodesP18_spec 9
  have h2 := evenGramNodesP18_spec 8
  have h3 := evenGramNodesP18_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N4 : slot 128 (25 * (25 + 1)) (oddOut 18 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 4) = 1 := by
  rw [gramOutP18N4.1, gramOutP18N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `18`, odd sector. -/
def oddOutLitP18N5 : ℕ := precomputed% 10816 0xd51393295bf63024
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP18) (slot (80 * 1260) 11 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `18`, even sector. -/
def evenOutLitP18N5 : ℕ := precomputed% 6400 0x6e2e1699d3d242dc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP18) (slot (80 * 1257) 11 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N5 : oddOut 18 5 = oddOutLitP18N5 ∧
    evenOut 18 5 = evenOutLitP18N5 := by
  have h0 := oddGramNodesP18_spec 10
  have h1 := oddGramNodesP18_spec 11
  have h2 := evenGramNodesP18_spec 10
  have h3 := evenGramNodesP18_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N5 : slot 128 (25 * (25 + 1)) (oddOut 18 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 5) = 1 := by
  rw [gramOutP18N5.1, gramOutP18N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `18`, odd sector. -/
def oddOutLitP18N6 : ℕ := precomputed% 10816 0x0400424c1c68da94
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP18) (slot (80 * 1260) 13 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `18`, even sector. -/
def evenOutLitP18N6 : ℕ := precomputed% 6400 0x7c3301c381a96bc7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP18) (slot (80 * 1257) 13 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N6 : oddOut 18 6 = oddOutLitP18N6 ∧
    evenOut 18 6 = evenOutLitP18N6 := by
  have h0 := oddGramNodesP18_spec 12
  have h1 := oddGramNodesP18_spec 13
  have h2 := evenGramNodesP18_spec 12
  have h3 := evenGramNodesP18_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N6 : slot 128 (25 * (25 + 1)) (oddOut 18 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 6) = 1 := by
  rw [gramOutP18N6.1, gramOutP18N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `18`, odd sector. -/
def oddOutLitP18N7 : ℕ := precomputed% 10816 0x4f8e70a0c9ec7fd9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP18) (slot (80 * 1260) 15 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `18`, even sector. -/
def evenOutLitP18N7 : ℕ := precomputed% 6400 0x78fe20476c7dd4f5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP18) (slot (80 * 1257) 15 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N7 : oddOut 18 7 = oddOutLitP18N7 ∧
    evenOut 18 7 = evenOutLitP18N7 := by
  have h0 := oddGramNodesP18_spec 14
  have h1 := oddGramNodesP18_spec 15
  have h2 := evenGramNodesP18_spec 14
  have h3 := evenGramNodesP18_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N7 : slot 128 (25 * (25 + 1)) (oddOut 18 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 7) = 1 := by
  rw [gramOutP18N7.1, gramOutP18N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B1 : ℕ := precomputed% 20800 0x2d36889dceb721a9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 4 : ℤ) * pairsWide 650 oddOutLitP18N4)
      ((gramNodeWeight 18 5 : ℤ) * pairsWide 650 oddOutLitP18N5))
      ((gramNodeWeight 18 6 : ℤ) * pairsWide 650 oddOutLitP18N6))
      ((gramNodeWeight 18 7 : ℤ) * pairsWide 650 oddOutLitP18N7))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B1 : (oddSumLitP18B1 : ℤ) =
    (gramNodeWeight 18 4 : ℤ) * pairsWide 650 (oddOut 18 4) +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 650 (oddOut 18 5) +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 650 (oddOut 18 6) +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 650 (oddOut 18 7) + zBias 256 650 := by
  rw [gramOutP18N4.1, gramOutP18N5.1, gramOutP18N6.1, gramOutP18N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B1 : ℕ := precomputed% 12160 0x39a14caaa5a57d6d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 4 : ℤ) * pairsWide 380 evenOutLitP18N4)
      ((gramNodeWeight 18 5 : ℤ) * pairsWide 380 evenOutLitP18N5))
      ((gramNodeWeight 18 6 : ℤ) * pairsWide 380 evenOutLitP18N6))
      ((gramNodeWeight 18 7 : ℤ) * pairsWide 380 evenOutLitP18N7))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B1 : (evenSumLitP18B1 : ℤ) =
    (gramNodeWeight 18 4 : ℤ) * pairsWide 380 (evenOut 18 4) +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 380 (evenOut 18 5) +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 380 (evenOut 18 6) +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 380 (evenOut 18 7) + zBias 256 380 := by
  rw [gramOutP18N4.2, gramOutP18N5.2, gramOutP18N6.2, gramOutP18N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
