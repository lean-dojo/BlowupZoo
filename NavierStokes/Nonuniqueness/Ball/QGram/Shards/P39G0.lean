/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `39`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `39`, odd sector. -/
def oddOutLitP39N0 : ℕ := precomputed% 10816 0x33753b4cdcbb1fb0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP39) (slot (80 * 1260) 1 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `39`, even sector. -/
def evenOutLitP39N0 : ℕ := precomputed% 6400 0x235ff59dec11b450
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP39) (slot (80 * 1257) 1 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N0 : oddOut 39 0 = oddOutLitP39N0 ∧
    evenOut 39 0 = evenOutLitP39N0 := by
  have h0 := oddGramNodesP39_spec 0
  have h1 := oddGramNodesP39_spec 1
  have h2 := evenGramNodesP39_spec 0
  have h3 := evenGramNodesP39_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N0 : slot 128 (25 * (25 + 1)) (oddOut 39 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 0) = 1 := by
  rw [gramOutP39N0.1, gramOutP39N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `39`, odd sector. -/
def oddOutLitP39N1 : ℕ := precomputed% 10816 0x068448ceb82be029
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP39) (slot (80 * 1260) 3 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `39`, even sector. -/
def evenOutLitP39N1 : ℕ := precomputed% 6400 0xd300a00157cf1d39
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP39) (slot (80 * 1257) 3 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N1 : oddOut 39 1 = oddOutLitP39N1 ∧
    evenOut 39 1 = evenOutLitP39N1 := by
  have h0 := oddGramNodesP39_spec 2
  have h1 := oddGramNodesP39_spec 3
  have h2 := evenGramNodesP39_spec 2
  have h3 := evenGramNodesP39_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N1 : slot 128 (25 * (25 + 1)) (oddOut 39 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 1) = 1 := by
  rw [gramOutP39N1.1, gramOutP39N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `39`, odd sector. -/
def oddOutLitP39N2 : ℕ := precomputed% 10816 0xc78d74fdb9fbff06
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP39) (slot (80 * 1260) 5 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `39`, even sector. -/
def evenOutLitP39N2 : ℕ := precomputed% 6400 0xde19aa872ff03e6b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP39) (slot (80 * 1257) 5 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N2 : oddOut 39 2 = oddOutLitP39N2 ∧
    evenOut 39 2 = evenOutLitP39N2 := by
  have h0 := oddGramNodesP39_spec 4
  have h1 := oddGramNodesP39_spec 5
  have h2 := evenGramNodesP39_spec 4
  have h3 := evenGramNodesP39_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N2 : slot 128 (25 * (25 + 1)) (oddOut 39 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 2) = 1 := by
  rw [gramOutP39N2.1, gramOutP39N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `39`, odd sector. -/
def oddOutLitP39N3 : ℕ := precomputed% 10816 0x206f94df54d64bf6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP39) (slot (80 * 1260) 7 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `39`, even sector. -/
def evenOutLitP39N3 : ℕ := precomputed% 6400 0xa2a5de6840fc30ca
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP39) (slot (80 * 1257) 7 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N3 : oddOut 39 3 = oddOutLitP39N3 ∧
    evenOut 39 3 = evenOutLitP39N3 := by
  have h0 := oddGramNodesP39_spec 6
  have h1 := oddGramNodesP39_spec 7
  have h2 := evenGramNodesP39_spec 6
  have h3 := evenGramNodesP39_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N3 : slot 128 (25 * (25 + 1)) (oddOut 39 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 3) = 1 := by
  rw [gramOutP39N3.1, gramOutP39N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B0 : ℕ := precomputed% 20800 0xe913fe0c3299d3bc
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 0 : ℤ) * pairsWide 650 oddOutLitP39N0)
      ((gramNodeWeight 39 1 : ℤ) * pairsWide 650 oddOutLitP39N1))
      ((gramNodeWeight 39 2 : ℤ) * pairsWide 650 oddOutLitP39N2))
      ((gramNodeWeight 39 3 : ℤ) * pairsWide 650 oddOutLitP39N3))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B0 : (oddSumLitP39B0 : ℤ) =
    (gramNodeWeight 39 0 : ℤ) * pairsWide 650 (oddOut 39 0) +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 650 (oddOut 39 1) +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 650 (oddOut 39 2) +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 650 (oddOut 39 3) + zBias 256 650 := by
  rw [gramOutP39N0.1, gramOutP39N1.1, gramOutP39N2.1, gramOutP39N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B0 : ℕ := precomputed% 12160 0x5d1207aabaa21f75
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 0 : ℤ) * pairsWide 380 evenOutLitP39N0)
      ((gramNodeWeight 39 1 : ℤ) * pairsWide 380 evenOutLitP39N1))
      ((gramNodeWeight 39 2 : ℤ) * pairsWide 380 evenOutLitP39N2))
      ((gramNodeWeight 39 3 : ℤ) * pairsWide 380 evenOutLitP39N3))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B0 : (evenSumLitP39B0 : ℤ) =
    (gramNodeWeight 39 0 : ℤ) * pairsWide 380 (evenOut 39 0) +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 380 (evenOut 39 1) +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 380 (evenOut 39 2) +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 380 (evenOut 39 3) + zBias 256 380 := by
  rw [gramOutP39N0.2, gramOutP39N1.2, gramOutP39N2.2, gramOutP39N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `39`, odd sector. -/
def oddOutLitP39N4 : ℕ := precomputed% 10816 0x68aa77d2bf3e672b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP39) (slot (80 * 1260) 9 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `39`, even sector. -/
def evenOutLitP39N4 : ℕ := precomputed% 6400 0x32c86f9544693589
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP39) (slot (80 * 1257) 9 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N4 : oddOut 39 4 = oddOutLitP39N4 ∧
    evenOut 39 4 = evenOutLitP39N4 := by
  have h0 := oddGramNodesP39_spec 8
  have h1 := oddGramNodesP39_spec 9
  have h2 := evenGramNodesP39_spec 8
  have h3 := evenGramNodesP39_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N4 : slot 128 (25 * (25 + 1)) (oddOut 39 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 4) = 1 := by
  rw [gramOutP39N4.1, gramOutP39N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `39`, odd sector. -/
def oddOutLitP39N5 : ℕ := precomputed% 10816 0xc7c80b3d1f81f28b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP39) (slot (80 * 1260) 11 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `39`, even sector. -/
def evenOutLitP39N5 : ℕ := precomputed% 6400 0x020cb5686571a9be
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP39) (slot (80 * 1257) 11 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N5 : oddOut 39 5 = oddOutLitP39N5 ∧
    evenOut 39 5 = evenOutLitP39N5 := by
  have h0 := oddGramNodesP39_spec 10
  have h1 := oddGramNodesP39_spec 11
  have h2 := evenGramNodesP39_spec 10
  have h3 := evenGramNodesP39_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N5 : slot 128 (25 * (25 + 1)) (oddOut 39 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 5) = 1 := by
  rw [gramOutP39N5.1, gramOutP39N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `39`, odd sector. -/
def oddOutLitP39N6 : ℕ := precomputed% 10816 0x8f8ec3de1b5d17df
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP39) (slot (80 * 1260) 13 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `39`, even sector. -/
def evenOutLitP39N6 : ℕ := precomputed% 6400 0xf7cc704983211c41
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP39) (slot (80 * 1257) 13 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N6 : oddOut 39 6 = oddOutLitP39N6 ∧
    evenOut 39 6 = evenOutLitP39N6 := by
  have h0 := oddGramNodesP39_spec 12
  have h1 := oddGramNodesP39_spec 13
  have h2 := evenGramNodesP39_spec 12
  have h3 := evenGramNodesP39_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N6 : slot 128 (25 * (25 + 1)) (oddOut 39 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 6) = 1 := by
  rw [gramOutP39N6.1, gramOutP39N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `39`, odd sector. -/
def oddOutLitP39N7 : ℕ := precomputed% 10816 0x056a46d29ac2cb96
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP39) (slot (80 * 1260) 15 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `39`, even sector. -/
def evenOutLitP39N7 : ℕ := precomputed% 6400 0x86d15aaa5b85b39d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP39) (slot (80 * 1257) 15 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N7 : oddOut 39 7 = oddOutLitP39N7 ∧
    evenOut 39 7 = evenOutLitP39N7 := by
  have h0 := oddGramNodesP39_spec 14
  have h1 := oddGramNodesP39_spec 15
  have h2 := evenGramNodesP39_spec 14
  have h3 := evenGramNodesP39_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N7 : slot 128 (25 * (25 + 1)) (oddOut 39 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 7) = 1 := by
  rw [gramOutP39N7.1, gramOutP39N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B1 : ℕ := precomputed% 20800 0xf18304a135b787ea
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 4 : ℤ) * pairsWide 650 oddOutLitP39N4)
      ((gramNodeWeight 39 5 : ℤ) * pairsWide 650 oddOutLitP39N5))
      ((gramNodeWeight 39 6 : ℤ) * pairsWide 650 oddOutLitP39N6))
      ((gramNodeWeight 39 7 : ℤ) * pairsWide 650 oddOutLitP39N7))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B1 : (oddSumLitP39B1 : ℤ) =
    (gramNodeWeight 39 4 : ℤ) * pairsWide 650 (oddOut 39 4) +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 650 (oddOut 39 5) +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 650 (oddOut 39 6) +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 650 (oddOut 39 7) + zBias 256 650 := by
  rw [gramOutP39N4.1, gramOutP39N5.1, gramOutP39N6.1, gramOutP39N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B1 : ℕ := precomputed% 12160 0x2d45979f303e3196
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 4 : ℤ) * pairsWide 380 evenOutLitP39N4)
      ((gramNodeWeight 39 5 : ℤ) * pairsWide 380 evenOutLitP39N5))
      ((gramNodeWeight 39 6 : ℤ) * pairsWide 380 evenOutLitP39N6))
      ((gramNodeWeight 39 7 : ℤ) * pairsWide 380 evenOutLitP39N7))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B1 : (evenSumLitP39B1 : ℤ) =
    (gramNodeWeight 39 4 : ℤ) * pairsWide 380 (evenOut 39 4) +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 380 (evenOut 39 5) +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 380 (evenOut 39 6) +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 380 (evenOut 39 7) + zBias 256 380 := by
  rw [gramOutP39N4.2, gramOutP39N5.2, gramOutP39N6.2, gramOutP39N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
