/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `35`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `35`, odd sector. -/
def oddOutLitP35N0 : ℕ := precomputed% 10816 0x1287da023f858399
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP35) (slot (80 * 1260) 1 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `35`, even sector. -/
def evenOutLitP35N0 : ℕ := precomputed% 6400 0x2a9373144ca6cd84
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP35) (slot (80 * 1257) 1 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N0 : oddOut 35 0 = oddOutLitP35N0 ∧
    evenOut 35 0 = evenOutLitP35N0 := by
  have h0 := oddGramNodesP35_spec 0
  have h1 := oddGramNodesP35_spec 1
  have h2 := evenGramNodesP35_spec 0
  have h3 := evenGramNodesP35_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N0 : slot 128 (25 * (25 + 1)) (oddOut 35 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 0) = 1 := by
  rw [gramOutP35N0.1, gramOutP35N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `35`, odd sector. -/
def oddOutLitP35N1 : ℕ := precomputed% 10816 0x418355a6b5a1b592
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP35) (slot (80 * 1260) 3 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `35`, even sector. -/
def evenOutLitP35N1 : ℕ := precomputed% 6400 0x0d73d13d50866ecf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP35) (slot (80 * 1257) 3 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N1 : oddOut 35 1 = oddOutLitP35N1 ∧
    evenOut 35 1 = evenOutLitP35N1 := by
  have h0 := oddGramNodesP35_spec 2
  have h1 := oddGramNodesP35_spec 3
  have h2 := evenGramNodesP35_spec 2
  have h3 := evenGramNodesP35_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N1 : slot 128 (25 * (25 + 1)) (oddOut 35 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 1) = 1 := by
  rw [gramOutP35N1.1, gramOutP35N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `35`, odd sector. -/
def oddOutLitP35N2 : ℕ := precomputed% 10816 0x71789061cd4e4178
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP35) (slot (80 * 1260) 5 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `35`, even sector. -/
def evenOutLitP35N2 : ℕ := precomputed% 6400 0x1fbe4f50b7b596cc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP35) (slot (80 * 1257) 5 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N2 : oddOut 35 2 = oddOutLitP35N2 ∧
    evenOut 35 2 = evenOutLitP35N2 := by
  have h0 := oddGramNodesP35_spec 4
  have h1 := oddGramNodesP35_spec 5
  have h2 := evenGramNodesP35_spec 4
  have h3 := evenGramNodesP35_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N2 : slot 128 (25 * (25 + 1)) (oddOut 35 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 2) = 1 := by
  rw [gramOutP35N2.1, gramOutP35N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `35`, odd sector. -/
def oddOutLitP35N3 : ℕ := precomputed% 10816 0x4e1b832961b1a482
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP35) (slot (80 * 1260) 7 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `35`, even sector. -/
def evenOutLitP35N3 : ℕ := precomputed% 6400 0x66f92c613e754d8b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP35) (slot (80 * 1257) 7 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N3 : oddOut 35 3 = oddOutLitP35N3 ∧
    evenOut 35 3 = evenOutLitP35N3 := by
  have h0 := oddGramNodesP35_spec 6
  have h1 := oddGramNodesP35_spec 7
  have h2 := evenGramNodesP35_spec 6
  have h3 := evenGramNodesP35_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N3 : slot 128 (25 * (25 + 1)) (oddOut 35 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 3) = 1 := by
  rw [gramOutP35N3.1, gramOutP35N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B0 : ℕ := precomputed% 20800 0x4a3920f271bc7d80
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 0 : ℤ) * pairsWide 650 oddOutLitP35N0)
      ((gramNodeWeight 35 1 : ℤ) * pairsWide 650 oddOutLitP35N1))
      ((gramNodeWeight 35 2 : ℤ) * pairsWide 650 oddOutLitP35N2))
      ((gramNodeWeight 35 3 : ℤ) * pairsWide 650 oddOutLitP35N3))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B0 : (oddSumLitP35B0 : ℤ) =
    (gramNodeWeight 35 0 : ℤ) * pairsWide 650 (oddOut 35 0) +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 650 (oddOut 35 1) +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 650 (oddOut 35 2) +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 650 (oddOut 35 3) + zBias 256 650 := by
  rw [gramOutP35N0.1, gramOutP35N1.1, gramOutP35N2.1, gramOutP35N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B0 : ℕ := precomputed% 12160 0x258245cf3fdbfb68
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 0 : ℤ) * pairsWide 380 evenOutLitP35N0)
      ((gramNodeWeight 35 1 : ℤ) * pairsWide 380 evenOutLitP35N1))
      ((gramNodeWeight 35 2 : ℤ) * pairsWide 380 evenOutLitP35N2))
      ((gramNodeWeight 35 3 : ℤ) * pairsWide 380 evenOutLitP35N3))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B0 : (evenSumLitP35B0 : ℤ) =
    (gramNodeWeight 35 0 : ℤ) * pairsWide 380 (evenOut 35 0) +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 380 (evenOut 35 1) +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 380 (evenOut 35 2) +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 380 (evenOut 35 3) + zBias 256 380 := by
  rw [gramOutP35N0.2, gramOutP35N1.2, gramOutP35N2.2, gramOutP35N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `35`, odd sector. -/
def oddOutLitP35N4 : ℕ := precomputed% 10816 0x1d4f55d3f9ce678d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP35) (slot (80 * 1260) 9 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `35`, even sector. -/
def evenOutLitP35N4 : ℕ := precomputed% 6400 0x7f463a2eba2ea281
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP35) (slot (80 * 1257) 9 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N4 : oddOut 35 4 = oddOutLitP35N4 ∧
    evenOut 35 4 = evenOutLitP35N4 := by
  have h0 := oddGramNodesP35_spec 8
  have h1 := oddGramNodesP35_spec 9
  have h2 := evenGramNodesP35_spec 8
  have h3 := evenGramNodesP35_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N4 : slot 128 (25 * (25 + 1)) (oddOut 35 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 4) = 1 := by
  rw [gramOutP35N4.1, gramOutP35N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `35`, odd sector. -/
def oddOutLitP35N5 : ℕ := precomputed% 10816 0x76c8bf784dffed68
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP35) (slot (80 * 1260) 11 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `35`, even sector. -/
def evenOutLitP35N5 : ℕ := precomputed% 6400 0x2cd1c7f4bf0eda23
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP35) (slot (80 * 1257) 11 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N5 : oddOut 35 5 = oddOutLitP35N5 ∧
    evenOut 35 5 = evenOutLitP35N5 := by
  have h0 := oddGramNodesP35_spec 10
  have h1 := oddGramNodesP35_spec 11
  have h2 := evenGramNodesP35_spec 10
  have h3 := evenGramNodesP35_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N5 : slot 128 (25 * (25 + 1)) (oddOut 35 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 5) = 1 := by
  rw [gramOutP35N5.1, gramOutP35N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `35`, odd sector. -/
def oddOutLitP35N6 : ℕ := precomputed% 10816 0xfc2cc850534beae9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP35) (slot (80 * 1260) 13 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `35`, even sector. -/
def evenOutLitP35N6 : ℕ := precomputed% 6400 0x34e1e1c1a4d2a2e7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP35) (slot (80 * 1257) 13 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N6 : oddOut 35 6 = oddOutLitP35N6 ∧
    evenOut 35 6 = evenOutLitP35N6 := by
  have h0 := oddGramNodesP35_spec 12
  have h1 := oddGramNodesP35_spec 13
  have h2 := evenGramNodesP35_spec 12
  have h3 := evenGramNodesP35_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N6 : slot 128 (25 * (25 + 1)) (oddOut 35 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 6) = 1 := by
  rw [gramOutP35N6.1, gramOutP35N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `35`, odd sector. -/
def oddOutLitP35N7 : ℕ := precomputed% 10816 0x973c918d70fed5cf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP35) (slot (80 * 1260) 15 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `35`, even sector. -/
def evenOutLitP35N7 : ℕ := precomputed% 6400 0x4446ebedc2a4147f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP35) (slot (80 * 1257) 15 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N7 : oddOut 35 7 = oddOutLitP35N7 ∧
    evenOut 35 7 = evenOutLitP35N7 := by
  have h0 := oddGramNodesP35_spec 14
  have h1 := oddGramNodesP35_spec 15
  have h2 := evenGramNodesP35_spec 14
  have h3 := evenGramNodesP35_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N7 : slot 128 (25 * (25 + 1)) (oddOut 35 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 7) = 1 := by
  rw [gramOutP35N7.1, gramOutP35N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B1 : ℕ := precomputed% 20800 0x37a61c1975df9250
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 4 : ℤ) * pairsWide 650 oddOutLitP35N4)
      ((gramNodeWeight 35 5 : ℤ) * pairsWide 650 oddOutLitP35N5))
      ((gramNodeWeight 35 6 : ℤ) * pairsWide 650 oddOutLitP35N6))
      ((gramNodeWeight 35 7 : ℤ) * pairsWide 650 oddOutLitP35N7))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B1 : (oddSumLitP35B1 : ℤ) =
    (gramNodeWeight 35 4 : ℤ) * pairsWide 650 (oddOut 35 4) +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 650 (oddOut 35 5) +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 650 (oddOut 35 6) +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 650 (oddOut 35 7) + zBias 256 650 := by
  rw [gramOutP35N4.1, gramOutP35N5.1, gramOutP35N6.1, gramOutP35N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B1 : ℕ := precomputed% 12160 0x0e397952e1577beb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 4 : ℤ) * pairsWide 380 evenOutLitP35N4)
      ((gramNodeWeight 35 5 : ℤ) * pairsWide 380 evenOutLitP35N5))
      ((gramNodeWeight 35 6 : ℤ) * pairsWide 380 evenOutLitP35N6))
      ((gramNodeWeight 35 7 : ℤ) * pairsWide 380 evenOutLitP35N7))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B1 : (evenSumLitP35B1 : ℤ) =
    (gramNodeWeight 35 4 : ℤ) * pairsWide 380 (evenOut 35 4) +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 380 (evenOut 35 5) +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 380 (evenOut 35 6) +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 380 (evenOut 35 7) + zBias 256 380 := by
  rw [gramOutP35N4.2, gramOutP35N5.2, gramOutP35N6.2, gramOutP35N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
