/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `31`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `31`, odd sector. -/
def oddOutLitP31N0 : ℕ := precomputed% 10816 0xa79369fe133bd824
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP31) (slot (80 * 1260) 1 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `31`, even sector. -/
def evenOutLitP31N0 : ℕ := precomputed% 6400 0x8f0880395122ea1a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP31) (slot (80 * 1257) 1 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N0 : oddOut 31 0 = oddOutLitP31N0 ∧
    evenOut 31 0 = evenOutLitP31N0 := by
  have h0 := oddGramNodesP31_spec 0
  have h1 := oddGramNodesP31_spec 1
  have h2 := evenGramNodesP31_spec 0
  have h3 := evenGramNodesP31_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N0 : slot 128 (25 * (25 + 1)) (oddOut 31 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 0) = 1 := by
  rw [gramOutP31N0.1, gramOutP31N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `31`, odd sector. -/
def oddOutLitP31N1 : ℕ := precomputed% 10816 0xcff54c242ad8b424
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP31) (slot (80 * 1260) 3 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `31`, even sector. -/
def evenOutLitP31N1 : ℕ := precomputed% 6400 0x01cbd259dc618f5a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP31) (slot (80 * 1257) 3 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N1 : oddOut 31 1 = oddOutLitP31N1 ∧
    evenOut 31 1 = evenOutLitP31N1 := by
  have h0 := oddGramNodesP31_spec 2
  have h1 := oddGramNodesP31_spec 3
  have h2 := evenGramNodesP31_spec 2
  have h3 := evenGramNodesP31_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N1 : slot 128 (25 * (25 + 1)) (oddOut 31 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 1) = 1 := by
  rw [gramOutP31N1.1, gramOutP31N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `31`, odd sector. -/
def oddOutLitP31N2 : ℕ := precomputed% 10816 0x491c7f8c3b4a74fd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP31) (slot (80 * 1260) 5 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `31`, even sector. -/
def evenOutLitP31N2 : ℕ := precomputed% 6400 0xc68cb5f633163775
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP31) (slot (80 * 1257) 5 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N2 : oddOut 31 2 = oddOutLitP31N2 ∧
    evenOut 31 2 = evenOutLitP31N2 := by
  have h0 := oddGramNodesP31_spec 4
  have h1 := oddGramNodesP31_spec 5
  have h2 := evenGramNodesP31_spec 4
  have h3 := evenGramNodesP31_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N2 : slot 128 (25 * (25 + 1)) (oddOut 31 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 2) = 1 := by
  rw [gramOutP31N2.1, gramOutP31N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `31`, odd sector. -/
def oddOutLitP31N3 : ℕ := precomputed% 10816 0x0492b241fec7ae3e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP31) (slot (80 * 1260) 7 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `31`, even sector. -/
def evenOutLitP31N3 : ℕ := precomputed% 6400 0x7153932d0cf11ce2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP31) (slot (80 * 1257) 7 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N3 : oddOut 31 3 = oddOutLitP31N3 ∧
    evenOut 31 3 = evenOutLitP31N3 := by
  have h0 := oddGramNodesP31_spec 6
  have h1 := oddGramNodesP31_spec 7
  have h2 := evenGramNodesP31_spec 6
  have h3 := evenGramNodesP31_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N3 : slot 128 (25 * (25 + 1)) (oddOut 31 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 3) = 1 := by
  rw [gramOutP31N3.1, gramOutP31N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B0 : ℕ := precomputed% 20800 0x9b5d21645063be59
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 0 : ℤ) * pairsWide 650 oddOutLitP31N0)
      ((gramNodeWeight 31 1 : ℤ) * pairsWide 650 oddOutLitP31N1))
      ((gramNodeWeight 31 2 : ℤ) * pairsWide 650 oddOutLitP31N2))
      ((gramNodeWeight 31 3 : ℤ) * pairsWide 650 oddOutLitP31N3))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B0 : (oddSumLitP31B0 : ℤ) =
    (gramNodeWeight 31 0 : ℤ) * pairsWide 650 (oddOut 31 0) +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 650 (oddOut 31 1) +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 650 (oddOut 31 2) +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 650 (oddOut 31 3) + zBias 256 650 := by
  rw [gramOutP31N0.1, gramOutP31N1.1, gramOutP31N2.1, gramOutP31N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B0 : ℕ := precomputed% 12160 0x1e42d1ad7d15498b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 0 : ℤ) * pairsWide 380 evenOutLitP31N0)
      ((gramNodeWeight 31 1 : ℤ) * pairsWide 380 evenOutLitP31N1))
      ((gramNodeWeight 31 2 : ℤ) * pairsWide 380 evenOutLitP31N2))
      ((gramNodeWeight 31 3 : ℤ) * pairsWide 380 evenOutLitP31N3))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B0 : (evenSumLitP31B0 : ℤ) =
    (gramNodeWeight 31 0 : ℤ) * pairsWide 380 (evenOut 31 0) +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 380 (evenOut 31 1) +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 380 (evenOut 31 2) +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 380 (evenOut 31 3) + zBias 256 380 := by
  rw [gramOutP31N0.2, gramOutP31N1.2, gramOutP31N2.2, gramOutP31N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `31`, odd sector. -/
def oddOutLitP31N4 : ℕ := precomputed% 10816 0x3d44b3d721be009a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP31) (slot (80 * 1260) 9 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `31`, even sector. -/
def evenOutLitP31N4 : ℕ := precomputed% 6400 0x875d788feda7f933
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP31) (slot (80 * 1257) 9 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N4 : oddOut 31 4 = oddOutLitP31N4 ∧
    evenOut 31 4 = evenOutLitP31N4 := by
  have h0 := oddGramNodesP31_spec 8
  have h1 := oddGramNodesP31_spec 9
  have h2 := evenGramNodesP31_spec 8
  have h3 := evenGramNodesP31_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N4 : slot 128 (25 * (25 + 1)) (oddOut 31 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 4) = 1 := by
  rw [gramOutP31N4.1, gramOutP31N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `31`, odd sector. -/
def oddOutLitP31N5 : ℕ := precomputed% 10816 0xc4fdd865528103ee
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP31) (slot (80 * 1260) 11 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `31`, even sector. -/
def evenOutLitP31N5 : ℕ := precomputed% 6400 0x1c2da1fa4e89ab36
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP31) (slot (80 * 1257) 11 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N5 : oddOut 31 5 = oddOutLitP31N5 ∧
    evenOut 31 5 = evenOutLitP31N5 := by
  have h0 := oddGramNodesP31_spec 10
  have h1 := oddGramNodesP31_spec 11
  have h2 := evenGramNodesP31_spec 10
  have h3 := evenGramNodesP31_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N5 : slot 128 (25 * (25 + 1)) (oddOut 31 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 5) = 1 := by
  rw [gramOutP31N5.1, gramOutP31N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `31`, odd sector. -/
def oddOutLitP31N6 : ℕ := precomputed% 10816 0x8cf8dfaa5230642e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP31) (slot (80 * 1260) 13 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `31`, even sector. -/
def evenOutLitP31N6 : ℕ := precomputed% 6400 0xc75d9a5a07c64bfd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP31) (slot (80 * 1257) 13 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N6 : oddOut 31 6 = oddOutLitP31N6 ∧
    evenOut 31 6 = evenOutLitP31N6 := by
  have h0 := oddGramNodesP31_spec 12
  have h1 := oddGramNodesP31_spec 13
  have h2 := evenGramNodesP31_spec 12
  have h3 := evenGramNodesP31_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N6 : slot 128 (25 * (25 + 1)) (oddOut 31 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 6) = 1 := by
  rw [gramOutP31N6.1, gramOutP31N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `31`, odd sector. -/
def oddOutLitP31N7 : ℕ := precomputed% 10816 0xedbf350575aa9b99
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP31) (slot (80 * 1260) 15 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `31`, even sector. -/
def evenOutLitP31N7 : ℕ := precomputed% 6400 0x1e137e374101105b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP31) (slot (80 * 1257) 15 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N7 : oddOut 31 7 = oddOutLitP31N7 ∧
    evenOut 31 7 = evenOutLitP31N7 := by
  have h0 := oddGramNodesP31_spec 14
  have h1 := oddGramNodesP31_spec 15
  have h2 := evenGramNodesP31_spec 14
  have h3 := evenGramNodesP31_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N7 : slot 128 (25 * (25 + 1)) (oddOut 31 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 7) = 1 := by
  rw [gramOutP31N7.1, gramOutP31N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B1 : ℕ := precomputed% 20800 0xb8d093272019ef0e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 4 : ℤ) * pairsWide 650 oddOutLitP31N4)
      ((gramNodeWeight 31 5 : ℤ) * pairsWide 650 oddOutLitP31N5))
      ((gramNodeWeight 31 6 : ℤ) * pairsWide 650 oddOutLitP31N6))
      ((gramNodeWeight 31 7 : ℤ) * pairsWide 650 oddOutLitP31N7))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B1 : (oddSumLitP31B1 : ℤ) =
    (gramNodeWeight 31 4 : ℤ) * pairsWide 650 (oddOut 31 4) +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 650 (oddOut 31 5) +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 650 (oddOut 31 6) +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 650 (oddOut 31 7) + zBias 256 650 := by
  rw [gramOutP31N4.1, gramOutP31N5.1, gramOutP31N6.1, gramOutP31N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B1 : ℕ := precomputed% 12160 0x97689417a467ca40
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 4 : ℤ) * pairsWide 380 evenOutLitP31N4)
      ((gramNodeWeight 31 5 : ℤ) * pairsWide 380 evenOutLitP31N5))
      ((gramNodeWeight 31 6 : ℤ) * pairsWide 380 evenOutLitP31N6))
      ((gramNodeWeight 31 7 : ℤ) * pairsWide 380 evenOutLitP31N7))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B1 : (evenSumLitP31B1 : ℤ) =
    (gramNodeWeight 31 4 : ℤ) * pairsWide 380 (evenOut 31 4) +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 380 (evenOut 31 5) +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 380 (evenOut 31 6) +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 380 (evenOut 31 7) + zBias 256 380 := by
  rw [gramOutP31N4.2, gramOutP31N5.2, gramOutP31N6.2, gramOutP31N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
