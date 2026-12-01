/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `7`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `7`, odd sector. -/
def oddOutLitP7N0 : ℕ := precomputed% 10816 0x954a7a08792ae03c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP7) (slot (80 * 1260) 1 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `7`, even sector. -/
def evenOutLitP7N0 : ℕ := precomputed% 6400 0xc38c87834e6f15a3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP7) (slot (80 * 1257) 1 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N0 : oddOut 7 0 = oddOutLitP7N0 ∧
    evenOut 7 0 = evenOutLitP7N0 := by
  have h0 := oddGramNodesP7_spec 0
  have h1 := oddGramNodesP7_spec 1
  have h2 := evenGramNodesP7_spec 0
  have h3 := evenGramNodesP7_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N0 : slot 128 (25 * (25 + 1)) (oddOut 7 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 0) = 1 := by
  rw [gramOutP7N0.1, gramOutP7N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `7`, odd sector. -/
def oddOutLitP7N1 : ℕ := precomputed% 10816 0xfb703a325986af9e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP7) (slot (80 * 1260) 3 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `7`, even sector. -/
def evenOutLitP7N1 : ℕ := precomputed% 6400 0x804a07db7070567d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP7) (slot (80 * 1257) 3 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N1 : oddOut 7 1 = oddOutLitP7N1 ∧
    evenOut 7 1 = evenOutLitP7N1 := by
  have h0 := oddGramNodesP7_spec 2
  have h1 := oddGramNodesP7_spec 3
  have h2 := evenGramNodesP7_spec 2
  have h3 := evenGramNodesP7_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N1 : slot 128 (25 * (25 + 1)) (oddOut 7 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 1) = 1 := by
  rw [gramOutP7N1.1, gramOutP7N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `7`, odd sector. -/
def oddOutLitP7N2 : ℕ := precomputed% 10816 0x2e75abd5cfb49dee
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP7) (slot (80 * 1260) 5 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `7`, even sector. -/
def evenOutLitP7N2 : ℕ := precomputed% 6400 0x6106f601cbf42d12
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP7) (slot (80 * 1257) 5 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N2 : oddOut 7 2 = oddOutLitP7N2 ∧
    evenOut 7 2 = evenOutLitP7N2 := by
  have h0 := oddGramNodesP7_spec 4
  have h1 := oddGramNodesP7_spec 5
  have h2 := evenGramNodesP7_spec 4
  have h3 := evenGramNodesP7_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N2 : slot 128 (25 * (25 + 1)) (oddOut 7 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 2) = 1 := by
  rw [gramOutP7N2.1, gramOutP7N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `7`, odd sector. -/
def oddOutLitP7N3 : ℕ := precomputed% 10816 0x4eee43f8e6adcb61
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP7) (slot (80 * 1260) 7 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `7`, even sector. -/
def evenOutLitP7N3 : ℕ := precomputed% 6400 0x96a14c648e0d7246
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP7) (slot (80 * 1257) 7 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N3 : oddOut 7 3 = oddOutLitP7N3 ∧
    evenOut 7 3 = evenOutLitP7N3 := by
  have h0 := oddGramNodesP7_spec 6
  have h1 := oddGramNodesP7_spec 7
  have h2 := evenGramNodesP7_spec 6
  have h3 := evenGramNodesP7_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N3 : slot 128 (25 * (25 + 1)) (oddOut 7 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 3) = 1 := by
  rw [gramOutP7N3.1, gramOutP7N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `7`, odd sector, plus the
bias. -/
def oddSumLitP7B0 : ℕ := precomputed% 20800 0x09715c25d4d10876
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 0 : ℤ) * pairsWide 650 oddOutLitP7N0)
      ((gramNodeWeight 7 1 : ℤ) * pairsWide 650 oddOutLitP7N1))
      ((gramNodeWeight 7 2 : ℤ) * pairsWide 650 oddOutLitP7N2))
      ((gramNodeWeight 7 3 : ℤ) * pairsWide 650 oddOutLitP7N3))
    (zBias 256 650)))

/-- On panel `7`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP7B0 : (oddSumLitP7B0 : ℤ) =
    (gramNodeWeight 7 0 : ℤ) * pairsWide 650 (oddOut 7 0) +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 650 (oddOut 7 1) +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 650 (oddOut 7 2) +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 650 (oddOut 7 3) + zBias 256 650 := by
  rw [gramOutP7N0.1, gramOutP7N1.1, gramOutP7N2.1, gramOutP7N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `7`, even sector, plus the
bias. -/
def evenSumLitP7B0 : ℕ := precomputed% 12160 0x3402aea7e771aa39
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 0 : ℤ) * pairsWide 380 evenOutLitP7N0)
      ((gramNodeWeight 7 1 : ℤ) * pairsWide 380 evenOutLitP7N1))
      ((gramNodeWeight 7 2 : ℤ) * pairsWide 380 evenOutLitP7N2))
      ((gramNodeWeight 7 3 : ℤ) * pairsWide 380 evenOutLitP7N3))
    (zBias 256 380)))

/-- On panel `7`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP7B0 : (evenSumLitP7B0 : ℤ) =
    (gramNodeWeight 7 0 : ℤ) * pairsWide 380 (evenOut 7 0) +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 380 (evenOut 7 1) +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 380 (evenOut 7 2) +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 380 (evenOut 7 3) + zBias 256 380 := by
  rw [gramOutP7N0.2, gramOutP7N1.2, gramOutP7N2.2, gramOutP7N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `7`, odd sector. -/
def oddOutLitP7N4 : ℕ := precomputed% 10816 0x8e1e31801021027b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP7) (slot (80 * 1260) 9 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `7`, even sector. -/
def evenOutLitP7N4 : ℕ := precomputed% 6400 0x40fc16dbf1533d5b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP7) (slot (80 * 1257) 9 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N4 : oddOut 7 4 = oddOutLitP7N4 ∧
    evenOut 7 4 = evenOutLitP7N4 := by
  have h0 := oddGramNodesP7_spec 8
  have h1 := oddGramNodesP7_spec 9
  have h2 := evenGramNodesP7_spec 8
  have h3 := evenGramNodesP7_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N4 : slot 128 (25 * (25 + 1)) (oddOut 7 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 4) = 1 := by
  rw [gramOutP7N4.1, gramOutP7N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `7`, odd sector. -/
def oddOutLitP7N5 : ℕ := precomputed% 10816 0x90bd039ec822cc92
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP7) (slot (80 * 1260) 11 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `7`, even sector. -/
def evenOutLitP7N5 : ℕ := precomputed% 6400 0xaddf581ae21f673c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP7) (slot (80 * 1257) 11 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N5 : oddOut 7 5 = oddOutLitP7N5 ∧
    evenOut 7 5 = evenOutLitP7N5 := by
  have h0 := oddGramNodesP7_spec 10
  have h1 := oddGramNodesP7_spec 11
  have h2 := evenGramNodesP7_spec 10
  have h3 := evenGramNodesP7_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N5 : slot 128 (25 * (25 + 1)) (oddOut 7 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 5) = 1 := by
  rw [gramOutP7N5.1, gramOutP7N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `7`, odd sector. -/
def oddOutLitP7N6 : ℕ := precomputed% 10816 0x8a54791a47e34f66
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP7) (slot (80 * 1260) 13 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `7`, even sector. -/
def evenOutLitP7N6 : ℕ := precomputed% 6400 0x519eab62a572f349
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP7) (slot (80 * 1257) 13 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N6 : oddOut 7 6 = oddOutLitP7N6 ∧
    evenOut 7 6 = evenOutLitP7N6 := by
  have h0 := oddGramNodesP7_spec 12
  have h1 := oddGramNodesP7_spec 13
  have h2 := evenGramNodesP7_spec 12
  have h3 := evenGramNodesP7_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N6 : slot 128 (25 * (25 + 1)) (oddOut 7 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 6) = 1 := by
  rw [gramOutP7N6.1, gramOutP7N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `7`, odd sector. -/
def oddOutLitP7N7 : ℕ := precomputed% 10816 0x9a21b815570bbff1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP7) (slot (80 * 1260) 15 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `7`, even sector. -/
def evenOutLitP7N7 : ℕ := precomputed% 6400 0x21c7547e930fd92f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP7) (slot (80 * 1257) 15 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N7 : oddOut 7 7 = oddOutLitP7N7 ∧
    evenOut 7 7 = evenOutLitP7N7 := by
  have h0 := oddGramNodesP7_spec 14
  have h1 := oddGramNodesP7_spec 15
  have h2 := evenGramNodesP7_spec 14
  have h3 := evenGramNodesP7_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N7 : slot 128 (25 * (25 + 1)) (oddOut 7 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 7) = 1 := by
  rw [gramOutP7N7.1, gramOutP7N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `7`, odd sector, plus the
bias. -/
def oddSumLitP7B1 : ℕ := precomputed% 20800 0xc57f16bbf766d169
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 4 : ℤ) * pairsWide 650 oddOutLitP7N4)
      ((gramNodeWeight 7 5 : ℤ) * pairsWide 650 oddOutLitP7N5))
      ((gramNodeWeight 7 6 : ℤ) * pairsWide 650 oddOutLitP7N6))
      ((gramNodeWeight 7 7 : ℤ) * pairsWide 650 oddOutLitP7N7))
    (zBias 256 650)))

/-- On panel `7`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP7B1 : (oddSumLitP7B1 : ℤ) =
    (gramNodeWeight 7 4 : ℤ) * pairsWide 650 (oddOut 7 4) +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 650 (oddOut 7 5) +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 650 (oddOut 7 6) +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 650 (oddOut 7 7) + zBias 256 650 := by
  rw [gramOutP7N4.1, gramOutP7N5.1, gramOutP7N6.1, gramOutP7N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `7`, even sector, plus the
bias. -/
def evenSumLitP7B1 : ℕ := precomputed% 12160 0x0883fe339bc1b455
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 4 : ℤ) * pairsWide 380 evenOutLitP7N4)
      ((gramNodeWeight 7 5 : ℤ) * pairsWide 380 evenOutLitP7N5))
      ((gramNodeWeight 7 6 : ℤ) * pairsWide 380 evenOutLitP7N6))
      ((gramNodeWeight 7 7 : ℤ) * pairsWide 380 evenOutLitP7N7))
    (zBias 256 380)))

/-- On panel `7`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP7B1 : (evenSumLitP7B1 : ℤ) =
    (gramNodeWeight 7 4 : ℤ) * pairsWide 380 (evenOut 7 4) +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 380 (evenOut 7 5) +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 380 (evenOut 7 6) +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 380 (evenOut 7 7) + zBias 256 380 := by
  rw [gramOutP7N4.2, gramOutP7N5.2, gramOutP7N6.2, gramOutP7N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
