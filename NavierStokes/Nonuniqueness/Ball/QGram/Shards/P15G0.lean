/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `15`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `15`, odd sector. -/
def oddOutLitP15N0 : ℕ := precomputed% 10816 0x0799ac564aa19763
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP15) (slot (80 * 1260) 1 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `15`, even sector. -/
def evenOutLitP15N0 : ℕ := precomputed% 6400 0x1d30123e39e42b50
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP15) (slot (80 * 1257) 1 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N0 : oddOut 15 0 = oddOutLitP15N0 ∧
    evenOut 15 0 = evenOutLitP15N0 := by
  have h0 := oddGramNodesP15_spec 0
  have h1 := oddGramNodesP15_spec 1
  have h2 := evenGramNodesP15_spec 0
  have h3 := evenGramNodesP15_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N0 : slot 128 (25 * (25 + 1)) (oddOut 15 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 0) = 1 := by
  rw [gramOutP15N0.1, gramOutP15N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `15`, odd sector. -/
def oddOutLitP15N1 : ℕ := precomputed% 10816 0x4691ac85bfa89f87
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP15) (slot (80 * 1260) 3 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `15`, even sector. -/
def evenOutLitP15N1 : ℕ := precomputed% 6400 0x59869e13c572a27e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP15) (slot (80 * 1257) 3 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N1 : oddOut 15 1 = oddOutLitP15N1 ∧
    evenOut 15 1 = evenOutLitP15N1 := by
  have h0 := oddGramNodesP15_spec 2
  have h1 := oddGramNodesP15_spec 3
  have h2 := evenGramNodesP15_spec 2
  have h3 := evenGramNodesP15_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N1 : slot 128 (25 * (25 + 1)) (oddOut 15 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 1) = 1 := by
  rw [gramOutP15N1.1, gramOutP15N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `15`, odd sector. -/
def oddOutLitP15N2 : ℕ := precomputed% 10816 0xe24349a9f251b215
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP15) (slot (80 * 1260) 5 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `15`, even sector. -/
def evenOutLitP15N2 : ℕ := precomputed% 6400 0x34bb3399b73b0196
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP15) (slot (80 * 1257) 5 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N2 : oddOut 15 2 = oddOutLitP15N2 ∧
    evenOut 15 2 = evenOutLitP15N2 := by
  have h0 := oddGramNodesP15_spec 4
  have h1 := oddGramNodesP15_spec 5
  have h2 := evenGramNodesP15_spec 4
  have h3 := evenGramNodesP15_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N2 : slot 128 (25 * (25 + 1)) (oddOut 15 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 2) = 1 := by
  rw [gramOutP15N2.1, gramOutP15N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `15`, odd sector. -/
def oddOutLitP15N3 : ℕ := precomputed% 10816 0x02c0449b31162556
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP15) (slot (80 * 1260) 7 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `15`, even sector. -/
def evenOutLitP15N3 : ℕ := precomputed% 6400 0x7b7eb8170b9ba905
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP15) (slot (80 * 1257) 7 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N3 : oddOut 15 3 = oddOutLitP15N3 ∧
    evenOut 15 3 = evenOutLitP15N3 := by
  have h0 := oddGramNodesP15_spec 6
  have h1 := oddGramNodesP15_spec 7
  have h2 := evenGramNodesP15_spec 6
  have h3 := evenGramNodesP15_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N3 : slot 128 (25 * (25 + 1)) (oddOut 15 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 3) = 1 := by
  rw [gramOutP15N3.1, gramOutP15N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B0 : ℕ := precomputed% 20800 0xd1e3ae883e7829e3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 0 : ℤ) * pairsWide 650 oddOutLitP15N0)
      ((gramNodeWeight 15 1 : ℤ) * pairsWide 650 oddOutLitP15N1))
      ((gramNodeWeight 15 2 : ℤ) * pairsWide 650 oddOutLitP15N2))
      ((gramNodeWeight 15 3 : ℤ) * pairsWide 650 oddOutLitP15N3))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B0 : (oddSumLitP15B0 : ℤ) =
    (gramNodeWeight 15 0 : ℤ) * pairsWide 650 (oddOut 15 0) +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 650 (oddOut 15 1) +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 650 (oddOut 15 2) +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 650 (oddOut 15 3) + zBias 256 650 := by
  rw [gramOutP15N0.1, gramOutP15N1.1, gramOutP15N2.1, gramOutP15N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B0 : ℕ := precomputed% 12160 0xc21335387010d1e3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 0 : ℤ) * pairsWide 380 evenOutLitP15N0)
      ((gramNodeWeight 15 1 : ℤ) * pairsWide 380 evenOutLitP15N1))
      ((gramNodeWeight 15 2 : ℤ) * pairsWide 380 evenOutLitP15N2))
      ((gramNodeWeight 15 3 : ℤ) * pairsWide 380 evenOutLitP15N3))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B0 : (evenSumLitP15B0 : ℤ) =
    (gramNodeWeight 15 0 : ℤ) * pairsWide 380 (evenOut 15 0) +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 380 (evenOut 15 1) +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 380 (evenOut 15 2) +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 380 (evenOut 15 3) + zBias 256 380 := by
  rw [gramOutP15N0.2, gramOutP15N1.2, gramOutP15N2.2, gramOutP15N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `15`, odd sector. -/
def oddOutLitP15N4 : ℕ := precomputed% 10816 0xa32c81a68942d803
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP15) (slot (80 * 1260) 9 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `15`, even sector. -/
def evenOutLitP15N4 : ℕ := precomputed% 6400 0xd9c0d5ff3008cba5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP15) (slot (80 * 1257) 9 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N4 : oddOut 15 4 = oddOutLitP15N4 ∧
    evenOut 15 4 = evenOutLitP15N4 := by
  have h0 := oddGramNodesP15_spec 8
  have h1 := oddGramNodesP15_spec 9
  have h2 := evenGramNodesP15_spec 8
  have h3 := evenGramNodesP15_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N4 : slot 128 (25 * (25 + 1)) (oddOut 15 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 4) = 1 := by
  rw [gramOutP15N4.1, gramOutP15N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `15`, odd sector. -/
def oddOutLitP15N5 : ℕ := precomputed% 10816 0x542026c7ed14d998
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP15) (slot (80 * 1260) 11 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `15`, even sector. -/
def evenOutLitP15N5 : ℕ := precomputed% 6400 0xa586a295b4fa8f48
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP15) (slot (80 * 1257) 11 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N5 : oddOut 15 5 = oddOutLitP15N5 ∧
    evenOut 15 5 = evenOutLitP15N5 := by
  have h0 := oddGramNodesP15_spec 10
  have h1 := oddGramNodesP15_spec 11
  have h2 := evenGramNodesP15_spec 10
  have h3 := evenGramNodesP15_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N5 : slot 128 (25 * (25 + 1)) (oddOut 15 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 5) = 1 := by
  rw [gramOutP15N5.1, gramOutP15N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `15`, odd sector. -/
def oddOutLitP15N6 : ℕ := precomputed% 10816 0x52f8e370ddfa871c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP15) (slot (80 * 1260) 13 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `15`, even sector. -/
def evenOutLitP15N6 : ℕ := precomputed% 6400 0x764685715ee33136
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP15) (slot (80 * 1257) 13 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N6 : oddOut 15 6 = oddOutLitP15N6 ∧
    evenOut 15 6 = evenOutLitP15N6 := by
  have h0 := oddGramNodesP15_spec 12
  have h1 := oddGramNodesP15_spec 13
  have h2 := evenGramNodesP15_spec 12
  have h3 := evenGramNodesP15_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N6 : slot 128 (25 * (25 + 1)) (oddOut 15 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 6) = 1 := by
  rw [gramOutP15N6.1, gramOutP15N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `15`, odd sector. -/
def oddOutLitP15N7 : ℕ := precomputed% 10816 0xb8fd8f61a1be4090
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP15) (slot (80 * 1260) 15 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `15`, even sector. -/
def evenOutLitP15N7 : ℕ := precomputed% 6400 0x6891bda40c778771
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP15) (slot (80 * 1257) 15 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N7 : oddOut 15 7 = oddOutLitP15N7 ∧
    evenOut 15 7 = evenOutLitP15N7 := by
  have h0 := oddGramNodesP15_spec 14
  have h1 := oddGramNodesP15_spec 15
  have h2 := evenGramNodesP15_spec 14
  have h3 := evenGramNodesP15_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N7 : slot 128 (25 * (25 + 1)) (oddOut 15 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 7) = 1 := by
  rw [gramOutP15N7.1, gramOutP15N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B1 : ℕ := precomputed% 20800 0xde72a0291b9ea9d2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 4 : ℤ) * pairsWide 650 oddOutLitP15N4)
      ((gramNodeWeight 15 5 : ℤ) * pairsWide 650 oddOutLitP15N5))
      ((gramNodeWeight 15 6 : ℤ) * pairsWide 650 oddOutLitP15N6))
      ((gramNodeWeight 15 7 : ℤ) * pairsWide 650 oddOutLitP15N7))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B1 : (oddSumLitP15B1 : ℤ) =
    (gramNodeWeight 15 4 : ℤ) * pairsWide 650 (oddOut 15 4) +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 650 (oddOut 15 5) +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 650 (oddOut 15 6) +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 650 (oddOut 15 7) + zBias 256 650 := by
  rw [gramOutP15N4.1, gramOutP15N5.1, gramOutP15N6.1, gramOutP15N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B1 : ℕ := precomputed% 12160 0x6d6f9306c86f5762
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 4 : ℤ) * pairsWide 380 evenOutLitP15N4)
      ((gramNodeWeight 15 5 : ℤ) * pairsWide 380 evenOutLitP15N5))
      ((gramNodeWeight 15 6 : ℤ) * pairsWide 380 evenOutLitP15N6))
      ((gramNodeWeight 15 7 : ℤ) * pairsWide 380 evenOutLitP15N7))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B1 : (evenSumLitP15B1 : ℤ) =
    (gramNodeWeight 15 4 : ℤ) * pairsWide 380 (evenOut 15 4) +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 380 (evenOut 15 5) +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 380 (evenOut 15 6) +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 380 (evenOut 15 7) + zBias 256 380 := by
  rw [gramOutP15N4.2, gramOutP15N5.2, gramOutP15N6.2, gramOutP15N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
