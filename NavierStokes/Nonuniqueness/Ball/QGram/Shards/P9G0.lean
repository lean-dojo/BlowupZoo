/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `9`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `9`, odd sector. -/
def oddOutLitP9N0 : ℕ := precomputed% 10816 0x0c86585fd3a211f0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP9) (slot (80 * 1260) 1 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `9`, even sector. -/
def evenOutLitP9N0 : ℕ := precomputed% 6400 0x1d1f6973af021627
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP9) (slot (80 * 1257) 1 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N0 : oddOut 9 0 = oddOutLitP9N0 ∧
    evenOut 9 0 = evenOutLitP9N0 := by
  have h0 := oddGramNodesP9_spec 0
  have h1 := oddGramNodesP9_spec 1
  have h2 := evenGramNodesP9_spec 0
  have h3 := evenGramNodesP9_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N0 : slot 128 (25 * (25 + 1)) (oddOut 9 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 0) = 1 := by
  rw [gramOutP9N0.1, gramOutP9N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `9`, odd sector. -/
def oddOutLitP9N1 : ℕ := precomputed% 10816 0xfdaf6164ef3b991f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP9) (slot (80 * 1260) 3 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `9`, even sector. -/
def evenOutLitP9N1 : ℕ := precomputed% 6400 0x9e8b16db19fc43f8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP9) (slot (80 * 1257) 3 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N1 : oddOut 9 1 = oddOutLitP9N1 ∧
    evenOut 9 1 = evenOutLitP9N1 := by
  have h0 := oddGramNodesP9_spec 2
  have h1 := oddGramNodesP9_spec 3
  have h2 := evenGramNodesP9_spec 2
  have h3 := evenGramNodesP9_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N1 : slot 128 (25 * (25 + 1)) (oddOut 9 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 1) = 1 := by
  rw [gramOutP9N1.1, gramOutP9N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `9`, odd sector. -/
def oddOutLitP9N2 : ℕ := precomputed% 10816 0x8bb1f24f4613eec6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP9) (slot (80 * 1260) 5 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `9`, even sector. -/
def evenOutLitP9N2 : ℕ := precomputed% 6400 0xf8cbfb8536eee2c1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP9) (slot (80 * 1257) 5 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N2 : oddOut 9 2 = oddOutLitP9N2 ∧
    evenOut 9 2 = evenOutLitP9N2 := by
  have h0 := oddGramNodesP9_spec 4
  have h1 := oddGramNodesP9_spec 5
  have h2 := evenGramNodesP9_spec 4
  have h3 := evenGramNodesP9_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N2 : slot 128 (25 * (25 + 1)) (oddOut 9 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 2) = 1 := by
  rw [gramOutP9N2.1, gramOutP9N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `9`, odd sector. -/
def oddOutLitP9N3 : ℕ := precomputed% 10816 0xb2feced6400ba2ac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP9) (slot (80 * 1260) 7 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `9`, even sector. -/
def evenOutLitP9N3 : ℕ := precomputed% 6400 0x2bee32a06b607905
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP9) (slot (80 * 1257) 7 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N3 : oddOut 9 3 = oddOutLitP9N3 ∧
    evenOut 9 3 = evenOutLitP9N3 := by
  have h0 := oddGramNodesP9_spec 6
  have h1 := oddGramNodesP9_spec 7
  have h2 := evenGramNodesP9_spec 6
  have h3 := evenGramNodesP9_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N3 : slot 128 (25 * (25 + 1)) (oddOut 9 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 3) = 1 := by
  rw [gramOutP9N3.1, gramOutP9N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `9`, odd sector, plus the
bias. -/
def oddSumLitP9B0 : ℕ := precomputed% 20800 0x3d0a58c1a2de1bff
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 0 : ℤ) * pairsWide 650 oddOutLitP9N0)
      ((gramNodeWeight 9 1 : ℤ) * pairsWide 650 oddOutLitP9N1))
      ((gramNodeWeight 9 2 : ℤ) * pairsWide 650 oddOutLitP9N2))
      ((gramNodeWeight 9 3 : ℤ) * pairsWide 650 oddOutLitP9N3))
    (zBias 256 650)))

/-- On panel `9`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP9B0 : (oddSumLitP9B0 : ℤ) =
    (gramNodeWeight 9 0 : ℤ) * pairsWide 650 (oddOut 9 0) +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 650 (oddOut 9 1) +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 650 (oddOut 9 2) +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 650 (oddOut 9 3) + zBias 256 650 := by
  rw [gramOutP9N0.1, gramOutP9N1.1, gramOutP9N2.1, gramOutP9N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `9`, even sector, plus the
bias. -/
def evenSumLitP9B0 : ℕ := precomputed% 12160 0x46f17e9777d2b891
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 0 : ℤ) * pairsWide 380 evenOutLitP9N0)
      ((gramNodeWeight 9 1 : ℤ) * pairsWide 380 evenOutLitP9N1))
      ((gramNodeWeight 9 2 : ℤ) * pairsWide 380 evenOutLitP9N2))
      ((gramNodeWeight 9 3 : ℤ) * pairsWide 380 evenOutLitP9N3))
    (zBias 256 380)))

/-- On panel `9`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP9B0 : (evenSumLitP9B0 : ℤ) =
    (gramNodeWeight 9 0 : ℤ) * pairsWide 380 (evenOut 9 0) +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 380 (evenOut 9 1) +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 380 (evenOut 9 2) +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 380 (evenOut 9 3) + zBias 256 380 := by
  rw [gramOutP9N0.2, gramOutP9N1.2, gramOutP9N2.2, gramOutP9N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `9`, odd sector. -/
def oddOutLitP9N4 : ℕ := precomputed% 10816 0xad6a2b70341d6257
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP9) (slot (80 * 1260) 9 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `9`, even sector. -/
def evenOutLitP9N4 : ℕ := precomputed% 6400 0xeea0a425958455ff
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP9) (slot (80 * 1257) 9 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N4 : oddOut 9 4 = oddOutLitP9N4 ∧
    evenOut 9 4 = evenOutLitP9N4 := by
  have h0 := oddGramNodesP9_spec 8
  have h1 := oddGramNodesP9_spec 9
  have h2 := evenGramNodesP9_spec 8
  have h3 := evenGramNodesP9_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N4 : slot 128 (25 * (25 + 1)) (oddOut 9 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 4) = 1 := by
  rw [gramOutP9N4.1, gramOutP9N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `9`, odd sector. -/
def oddOutLitP9N5 : ℕ := precomputed% 10816 0x49f6094b03d1ebba
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP9) (slot (80 * 1260) 11 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `9`, even sector. -/
def evenOutLitP9N5 : ℕ := precomputed% 6400 0x27d403f2f758ccfc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP9) (slot (80 * 1257) 11 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N5 : oddOut 9 5 = oddOutLitP9N5 ∧
    evenOut 9 5 = evenOutLitP9N5 := by
  have h0 := oddGramNodesP9_spec 10
  have h1 := oddGramNodesP9_spec 11
  have h2 := evenGramNodesP9_spec 10
  have h3 := evenGramNodesP9_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N5 : slot 128 (25 * (25 + 1)) (oddOut 9 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 5) = 1 := by
  rw [gramOutP9N5.1, gramOutP9N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `9`, odd sector. -/
def oddOutLitP9N6 : ℕ := precomputed% 10816 0xdbcb2ce9f57b1b31
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP9) (slot (80 * 1260) 13 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `9`, even sector. -/
def evenOutLitP9N6 : ℕ := precomputed% 6400 0x1137c814966881b9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP9) (slot (80 * 1257) 13 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N6 : oddOut 9 6 = oddOutLitP9N6 ∧
    evenOut 9 6 = evenOutLitP9N6 := by
  have h0 := oddGramNodesP9_spec 12
  have h1 := oddGramNodesP9_spec 13
  have h2 := evenGramNodesP9_spec 12
  have h3 := evenGramNodesP9_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N6 : slot 128 (25 * (25 + 1)) (oddOut 9 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 6) = 1 := by
  rw [gramOutP9N6.1, gramOutP9N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `9`, odd sector. -/
def oddOutLitP9N7 : ℕ := precomputed% 10816 0xadf726309fcc79f7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP9) (slot (80 * 1260) 15 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `9`, even sector. -/
def evenOutLitP9N7 : ℕ := precomputed% 6400 0x0985c1a79a6bb3ba
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP9) (slot (80 * 1257) 15 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N7 : oddOut 9 7 = oddOutLitP9N7 ∧
    evenOut 9 7 = evenOutLitP9N7 := by
  have h0 := oddGramNodesP9_spec 14
  have h1 := oddGramNodesP9_spec 15
  have h2 := evenGramNodesP9_spec 14
  have h3 := evenGramNodesP9_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N7 : slot 128 (25 * (25 + 1)) (oddOut 9 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 7) = 1 := by
  rw [gramOutP9N7.1, gramOutP9N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `9`, odd sector, plus the
bias. -/
def oddSumLitP9B1 : ℕ := precomputed% 20800 0xbdbe1e908d47d61c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 4 : ℤ) * pairsWide 650 oddOutLitP9N4)
      ((gramNodeWeight 9 5 : ℤ) * pairsWide 650 oddOutLitP9N5))
      ((gramNodeWeight 9 6 : ℤ) * pairsWide 650 oddOutLitP9N6))
      ((gramNodeWeight 9 7 : ℤ) * pairsWide 650 oddOutLitP9N7))
    (zBias 256 650)))

/-- On panel `9`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP9B1 : (oddSumLitP9B1 : ℤ) =
    (gramNodeWeight 9 4 : ℤ) * pairsWide 650 (oddOut 9 4) +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 650 (oddOut 9 5) +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 650 (oddOut 9 6) +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 650 (oddOut 9 7) + zBias 256 650 := by
  rw [gramOutP9N4.1, gramOutP9N5.1, gramOutP9N6.1, gramOutP9N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `9`, even sector, plus the
bias. -/
def evenSumLitP9B1 : ℕ := precomputed% 12160 0xfb8833841ec4e81e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 4 : ℤ) * pairsWide 380 evenOutLitP9N4)
      ((gramNodeWeight 9 5 : ℤ) * pairsWide 380 evenOutLitP9N5))
      ((gramNodeWeight 9 6 : ℤ) * pairsWide 380 evenOutLitP9N6))
      ((gramNodeWeight 9 7 : ℤ) * pairsWide 380 evenOutLitP9N7))
    (zBias 256 380)))

/-- On panel `9`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP9B1 : (evenSumLitP9B1 : ℤ) =
    (gramNodeWeight 9 4 : ℤ) * pairsWide 380 (evenOut 9 4) +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 380 (evenOut 9 5) +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 380 (evenOut 9 6) +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 380 (evenOut 9 7) + zBias 256 380 := by
  rw [gramOutP9N4.2, gramOutP9N5.2, gramOutP9N6.2, gramOutP9N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
