/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `37`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `37`, odd sector. -/
def oddOutLitP37N0 : ℕ := precomputed% 10816 0xccca32b036fef2e3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP37) (slot (80 * 1260) 1 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `37`, even sector. -/
def evenOutLitP37N0 : ℕ := precomputed% 6400 0xa496a42e2fa8ec1b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP37) (slot (80 * 1257) 1 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N0 : oddOut 37 0 = oddOutLitP37N0 ∧
    evenOut 37 0 = evenOutLitP37N0 := by
  have h0 := oddGramNodesP37_spec 0
  have h1 := oddGramNodesP37_spec 1
  have h2 := evenGramNodesP37_spec 0
  have h3 := evenGramNodesP37_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N0 : slot 128 (25 * (25 + 1)) (oddOut 37 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 0) = 1 := by
  rw [gramOutP37N0.1, gramOutP37N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `37`, odd sector. -/
def oddOutLitP37N1 : ℕ := precomputed% 10816 0x8455cf99ac23cc92
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP37) (slot (80 * 1260) 3 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `37`, even sector. -/
def evenOutLitP37N1 : ℕ := precomputed% 6400 0x18192fa00e7d7029
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP37) (slot (80 * 1257) 3 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N1 : oddOut 37 1 = oddOutLitP37N1 ∧
    evenOut 37 1 = evenOutLitP37N1 := by
  have h0 := oddGramNodesP37_spec 2
  have h1 := oddGramNodesP37_spec 3
  have h2 := evenGramNodesP37_spec 2
  have h3 := evenGramNodesP37_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N1 : slot 128 (25 * (25 + 1)) (oddOut 37 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 1) = 1 := by
  rw [gramOutP37N1.1, gramOutP37N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `37`, odd sector. -/
def oddOutLitP37N2 : ℕ := precomputed% 10816 0x20707f0c20bb9338
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP37) (slot (80 * 1260) 5 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `37`, even sector. -/
def evenOutLitP37N2 : ℕ := precomputed% 6400 0x9426e739900b768c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP37) (slot (80 * 1257) 5 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N2 : oddOut 37 2 = oddOutLitP37N2 ∧
    evenOut 37 2 = evenOutLitP37N2 := by
  have h0 := oddGramNodesP37_spec 4
  have h1 := oddGramNodesP37_spec 5
  have h2 := evenGramNodesP37_spec 4
  have h3 := evenGramNodesP37_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N2 : slot 128 (25 * (25 + 1)) (oddOut 37 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 2) = 1 := by
  rw [gramOutP37N2.1, gramOutP37N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `37`, odd sector. -/
def oddOutLitP37N3 : ℕ := precomputed% 10816 0x4c73c69845fdaa09
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP37) (slot (80 * 1260) 7 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `37`, even sector. -/
def evenOutLitP37N3 : ℕ := precomputed% 6400 0x2899aa19c71209e8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP37) (slot (80 * 1257) 7 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N3 : oddOut 37 3 = oddOutLitP37N3 ∧
    evenOut 37 3 = evenOutLitP37N3 := by
  have h0 := oddGramNodesP37_spec 6
  have h1 := oddGramNodesP37_spec 7
  have h2 := evenGramNodesP37_spec 6
  have h3 := evenGramNodesP37_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N3 : slot 128 (25 * (25 + 1)) (oddOut 37 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 3) = 1 := by
  rw [gramOutP37N3.1, gramOutP37N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B0 : ℕ := precomputed% 20800 0xdd9ceaa5ec83cdbf
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 0 : ℤ) * pairsWide 650 oddOutLitP37N0)
      ((gramNodeWeight 37 1 : ℤ) * pairsWide 650 oddOutLitP37N1))
      ((gramNodeWeight 37 2 : ℤ) * pairsWide 650 oddOutLitP37N2))
      ((gramNodeWeight 37 3 : ℤ) * pairsWide 650 oddOutLitP37N3))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B0 : (oddSumLitP37B0 : ℤ) =
    (gramNodeWeight 37 0 : ℤ) * pairsWide 650 (oddOut 37 0) +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 650 (oddOut 37 1) +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 650 (oddOut 37 2) +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 650 (oddOut 37 3) + zBias 256 650 := by
  rw [gramOutP37N0.1, gramOutP37N1.1, gramOutP37N2.1, gramOutP37N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B0 : ℕ := precomputed% 12160 0xf71a035834ad4094
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 0 : ℤ) * pairsWide 380 evenOutLitP37N0)
      ((gramNodeWeight 37 1 : ℤ) * pairsWide 380 evenOutLitP37N1))
      ((gramNodeWeight 37 2 : ℤ) * pairsWide 380 evenOutLitP37N2))
      ((gramNodeWeight 37 3 : ℤ) * pairsWide 380 evenOutLitP37N3))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B0 : (evenSumLitP37B0 : ℤ) =
    (gramNodeWeight 37 0 : ℤ) * pairsWide 380 (evenOut 37 0) +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 380 (evenOut 37 1) +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 380 (evenOut 37 2) +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 380 (evenOut 37 3) + zBias 256 380 := by
  rw [gramOutP37N0.2, gramOutP37N1.2, gramOutP37N2.2, gramOutP37N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `37`, odd sector. -/
def oddOutLitP37N4 : ℕ := precomputed% 10816 0xcf7f34108c7b94d8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP37) (slot (80 * 1260) 9 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `37`, even sector. -/
def evenOutLitP37N4 : ℕ := precomputed% 6400 0x31f51412d7606ab7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP37) (slot (80 * 1257) 9 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N4 : oddOut 37 4 = oddOutLitP37N4 ∧
    evenOut 37 4 = evenOutLitP37N4 := by
  have h0 := oddGramNodesP37_spec 8
  have h1 := oddGramNodesP37_spec 9
  have h2 := evenGramNodesP37_spec 8
  have h3 := evenGramNodesP37_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N4 : slot 128 (25 * (25 + 1)) (oddOut 37 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 4) = 1 := by
  rw [gramOutP37N4.1, gramOutP37N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `37`, odd sector. -/
def oddOutLitP37N5 : ℕ := precomputed% 10816 0xbf2a680f728c3450
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP37) (slot (80 * 1260) 11 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `37`, even sector. -/
def evenOutLitP37N5 : ℕ := precomputed% 6400 0x03d5f015d4e285db
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP37) (slot (80 * 1257) 11 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N5 : oddOut 37 5 = oddOutLitP37N5 ∧
    evenOut 37 5 = evenOutLitP37N5 := by
  have h0 := oddGramNodesP37_spec 10
  have h1 := oddGramNodesP37_spec 11
  have h2 := evenGramNodesP37_spec 10
  have h3 := evenGramNodesP37_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N5 : slot 128 (25 * (25 + 1)) (oddOut 37 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 5) = 1 := by
  rw [gramOutP37N5.1, gramOutP37N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `37`, odd sector. -/
def oddOutLitP37N6 : ℕ := precomputed% 10816 0xdb0a83b31733b120
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP37) (slot (80 * 1260) 13 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `37`, even sector. -/
def evenOutLitP37N6 : ℕ := precomputed% 6400 0x180eb701719e78ce
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP37) (slot (80 * 1257) 13 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N6 : oddOut 37 6 = oddOutLitP37N6 ∧
    evenOut 37 6 = evenOutLitP37N6 := by
  have h0 := oddGramNodesP37_spec 12
  have h1 := oddGramNodesP37_spec 13
  have h2 := evenGramNodesP37_spec 12
  have h3 := evenGramNodesP37_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N6 : slot 128 (25 * (25 + 1)) (oddOut 37 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 6) = 1 := by
  rw [gramOutP37N6.1, gramOutP37N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `37`, odd sector. -/
def oddOutLitP37N7 : ℕ := precomputed% 10816 0x3aff22537e7bc249
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP37) (slot (80 * 1260) 15 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `37`, even sector. -/
def evenOutLitP37N7 : ℕ := precomputed% 6400 0x10de89a98f8e3b3b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP37) (slot (80 * 1257) 15 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N7 : oddOut 37 7 = oddOutLitP37N7 ∧
    evenOut 37 7 = evenOutLitP37N7 := by
  have h0 := oddGramNodesP37_spec 14
  have h1 := oddGramNodesP37_spec 15
  have h2 := evenGramNodesP37_spec 14
  have h3 := evenGramNodesP37_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N7 : slot 128 (25 * (25 + 1)) (oddOut 37 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 7) = 1 := by
  rw [gramOutP37N7.1, gramOutP37N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B1 : ℕ := precomputed% 20800 0x278d1886e4bc11e8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 4 : ℤ) * pairsWide 650 oddOutLitP37N4)
      ((gramNodeWeight 37 5 : ℤ) * pairsWide 650 oddOutLitP37N5))
      ((gramNodeWeight 37 6 : ℤ) * pairsWide 650 oddOutLitP37N6))
      ((gramNodeWeight 37 7 : ℤ) * pairsWide 650 oddOutLitP37N7))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B1 : (oddSumLitP37B1 : ℤ) =
    (gramNodeWeight 37 4 : ℤ) * pairsWide 650 (oddOut 37 4) +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 650 (oddOut 37 5) +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 650 (oddOut 37 6) +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 650 (oddOut 37 7) + zBias 256 650 := by
  rw [gramOutP37N4.1, gramOutP37N5.1, gramOutP37N6.1, gramOutP37N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B1 : ℕ := precomputed% 12160 0x601404155d28a726
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 4 : ℤ) * pairsWide 380 evenOutLitP37N4)
      ((gramNodeWeight 37 5 : ℤ) * pairsWide 380 evenOutLitP37N5))
      ((gramNodeWeight 37 6 : ℤ) * pairsWide 380 evenOutLitP37N6))
      ((gramNodeWeight 37 7 : ℤ) * pairsWide 380 evenOutLitP37N7))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B1 : (evenSumLitP37B1 : ℤ) =
    (gramNodeWeight 37 4 : ℤ) * pairsWide 380 (evenOut 37 4) +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 380 (evenOut 37 5) +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 380 (evenOut 37 6) +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 380 (evenOut 37 7) + zBias 256 380 := by
  rw [gramOutP37N4.2, gramOutP37N5.2, gramOutP37N6.2, gramOutP37N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
