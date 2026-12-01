/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `5`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `5`, odd sector. -/
def oddOutLitP5N0 : ℕ := precomputed% 10816 0xc9bd7f23c398d214
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP5) (slot (80 * 1260) 1 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `5`, even sector. -/
def evenOutLitP5N0 : ℕ := precomputed% 6400 0xacae46ac79816744
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP5) (slot (80 * 1257) 1 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N0 : oddOut 5 0 = oddOutLitP5N0 ∧
    evenOut 5 0 = evenOutLitP5N0 := by
  have h0 := oddGramNodesP5_spec 0
  have h1 := oddGramNodesP5_spec 1
  have h2 := evenGramNodesP5_spec 0
  have h3 := evenGramNodesP5_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N0 : slot 128 (25 * (25 + 1)) (oddOut 5 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 0) = 1 := by
  rw [gramOutP5N0.1, gramOutP5N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `5`, odd sector. -/
def oddOutLitP5N1 : ℕ := precomputed% 10816 0x0fcaa5fac1f1e1bd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP5) (slot (80 * 1260) 3 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `5`, even sector. -/
def evenOutLitP5N1 : ℕ := precomputed% 6400 0x903a3be0210e36eb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP5) (slot (80 * 1257) 3 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N1 : oddOut 5 1 = oddOutLitP5N1 ∧
    evenOut 5 1 = evenOutLitP5N1 := by
  have h0 := oddGramNodesP5_spec 2
  have h1 := oddGramNodesP5_spec 3
  have h2 := evenGramNodesP5_spec 2
  have h3 := evenGramNodesP5_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N1 : slot 128 (25 * (25 + 1)) (oddOut 5 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 1) = 1 := by
  rw [gramOutP5N1.1, gramOutP5N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `5`, odd sector. -/
def oddOutLitP5N2 : ℕ := precomputed% 10816 0x1926db2fa8bf2c8c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP5) (slot (80 * 1260) 5 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `5`, even sector. -/
def evenOutLitP5N2 : ℕ := precomputed% 6400 0x21e65e65de420392
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP5) (slot (80 * 1257) 5 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N2 : oddOut 5 2 = oddOutLitP5N2 ∧
    evenOut 5 2 = evenOutLitP5N2 := by
  have h0 := oddGramNodesP5_spec 4
  have h1 := oddGramNodesP5_spec 5
  have h2 := evenGramNodesP5_spec 4
  have h3 := evenGramNodesP5_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N2 : slot 128 (25 * (25 + 1)) (oddOut 5 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 2) = 1 := by
  rw [gramOutP5N2.1, gramOutP5N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `5`, odd sector. -/
def oddOutLitP5N3 : ℕ := precomputed% 10816 0xfed2eddbcc47a620
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP5) (slot (80 * 1260) 7 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `5`, even sector. -/
def evenOutLitP5N3 : ℕ := precomputed% 6400 0x7d7175447c0e5c7a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP5) (slot (80 * 1257) 7 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N3 : oddOut 5 3 = oddOutLitP5N3 ∧
    evenOut 5 3 = evenOutLitP5N3 := by
  have h0 := oddGramNodesP5_spec 6
  have h1 := oddGramNodesP5_spec 7
  have h2 := evenGramNodesP5_spec 6
  have h3 := evenGramNodesP5_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N3 : slot 128 (25 * (25 + 1)) (oddOut 5 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 3) = 1 := by
  rw [gramOutP5N3.1, gramOutP5N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `5`, odd sector, plus the
bias. -/
def oddSumLitP5B0 : ℕ := precomputed% 20800 0xd4989e38cdbfa1cb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 0 : ℤ) * pairsWide 650 oddOutLitP5N0)
      ((gramNodeWeight 5 1 : ℤ) * pairsWide 650 oddOutLitP5N1))
      ((gramNodeWeight 5 2 : ℤ) * pairsWide 650 oddOutLitP5N2))
      ((gramNodeWeight 5 3 : ℤ) * pairsWide 650 oddOutLitP5N3))
    (zBias 256 650)))

/-- On panel `5`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP5B0 : (oddSumLitP5B0 : ℤ) =
    (gramNodeWeight 5 0 : ℤ) * pairsWide 650 (oddOut 5 0) +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 650 (oddOut 5 1) +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 650 (oddOut 5 2) +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 650 (oddOut 5 3) + zBias 256 650 := by
  rw [gramOutP5N0.1, gramOutP5N1.1, gramOutP5N2.1, gramOutP5N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `5`, even sector, plus the
bias. -/
def evenSumLitP5B0 : ℕ := precomputed% 12160 0x4919f963b5e72bba
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 0 : ℤ) * pairsWide 380 evenOutLitP5N0)
      ((gramNodeWeight 5 1 : ℤ) * pairsWide 380 evenOutLitP5N1))
      ((gramNodeWeight 5 2 : ℤ) * pairsWide 380 evenOutLitP5N2))
      ((gramNodeWeight 5 3 : ℤ) * pairsWide 380 evenOutLitP5N3))
    (zBias 256 380)))

/-- On panel `5`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP5B0 : (evenSumLitP5B0 : ℤ) =
    (gramNodeWeight 5 0 : ℤ) * pairsWide 380 (evenOut 5 0) +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 380 (evenOut 5 1) +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 380 (evenOut 5 2) +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 380 (evenOut 5 3) + zBias 256 380 := by
  rw [gramOutP5N0.2, gramOutP5N1.2, gramOutP5N2.2, gramOutP5N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `5`, odd sector. -/
def oddOutLitP5N4 : ℕ := precomputed% 10816 0xba0a33a243c086b8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP5) (slot (80 * 1260) 9 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `5`, even sector. -/
def evenOutLitP5N4 : ℕ := precomputed% 6400 0x4f0c3b94a897cacd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP5) (slot (80 * 1257) 9 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N4 : oddOut 5 4 = oddOutLitP5N4 ∧
    evenOut 5 4 = evenOutLitP5N4 := by
  have h0 := oddGramNodesP5_spec 8
  have h1 := oddGramNodesP5_spec 9
  have h2 := evenGramNodesP5_spec 8
  have h3 := evenGramNodesP5_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N4 : slot 128 (25 * (25 + 1)) (oddOut 5 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 4) = 1 := by
  rw [gramOutP5N4.1, gramOutP5N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `5`, odd sector. -/
def oddOutLitP5N5 : ℕ := precomputed% 10816 0xce19759bdfbf924e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP5) (slot (80 * 1260) 11 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `5`, even sector. -/
def evenOutLitP5N5 : ℕ := precomputed% 6400 0x33f57a17c1b1ee60
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP5) (slot (80 * 1257) 11 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N5 : oddOut 5 5 = oddOutLitP5N5 ∧
    evenOut 5 5 = evenOutLitP5N5 := by
  have h0 := oddGramNodesP5_spec 10
  have h1 := oddGramNodesP5_spec 11
  have h2 := evenGramNodesP5_spec 10
  have h3 := evenGramNodesP5_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N5 : slot 128 (25 * (25 + 1)) (oddOut 5 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 5) = 1 := by
  rw [gramOutP5N5.1, gramOutP5N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `5`, odd sector. -/
def oddOutLitP5N6 : ℕ := precomputed% 10816 0xcee223f32c44e0c7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP5) (slot (80 * 1260) 13 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `5`, even sector. -/
def evenOutLitP5N6 : ℕ := precomputed% 6400 0x482810687e47d686
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP5) (slot (80 * 1257) 13 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N6 : oddOut 5 6 = oddOutLitP5N6 ∧
    evenOut 5 6 = evenOutLitP5N6 := by
  have h0 := oddGramNodesP5_spec 12
  have h1 := oddGramNodesP5_spec 13
  have h2 := evenGramNodesP5_spec 12
  have h3 := evenGramNodesP5_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N6 : slot 128 (25 * (25 + 1)) (oddOut 5 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 6) = 1 := by
  rw [gramOutP5N6.1, gramOutP5N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `5`, odd sector. -/
def oddOutLitP5N7 : ℕ := precomputed% 10816 0xbbe8d2824a30f9b0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP5) (slot (80 * 1260) 15 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `5`, even sector. -/
def evenOutLitP5N7 : ℕ := precomputed% 6400 0x5b437f1b3a515097
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP5) (slot (80 * 1257) 15 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N7 : oddOut 5 7 = oddOutLitP5N7 ∧
    evenOut 5 7 = evenOutLitP5N7 := by
  have h0 := oddGramNodesP5_spec 14
  have h1 := oddGramNodesP5_spec 15
  have h2 := evenGramNodesP5_spec 14
  have h3 := evenGramNodesP5_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N7 : slot 128 (25 * (25 + 1)) (oddOut 5 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 7) = 1 := by
  rw [gramOutP5N7.1, gramOutP5N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `5`, odd sector, plus the
bias. -/
def oddSumLitP5B1 : ℕ := precomputed% 20800 0x0e2377181562ff4f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 4 : ℤ) * pairsWide 650 oddOutLitP5N4)
      ((gramNodeWeight 5 5 : ℤ) * pairsWide 650 oddOutLitP5N5))
      ((gramNodeWeight 5 6 : ℤ) * pairsWide 650 oddOutLitP5N6))
      ((gramNodeWeight 5 7 : ℤ) * pairsWide 650 oddOutLitP5N7))
    (zBias 256 650)))

/-- On panel `5`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP5B1 : (oddSumLitP5B1 : ℤ) =
    (gramNodeWeight 5 4 : ℤ) * pairsWide 650 (oddOut 5 4) +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 650 (oddOut 5 5) +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 650 (oddOut 5 6) +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 650 (oddOut 5 7) + zBias 256 650 := by
  rw [gramOutP5N4.1, gramOutP5N5.1, gramOutP5N6.1, gramOutP5N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `5`, even sector, plus the
bias. -/
def evenSumLitP5B1 : ℕ := precomputed% 12160 0x7409300706a70ef9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 4 : ℤ) * pairsWide 380 evenOutLitP5N4)
      ((gramNodeWeight 5 5 : ℤ) * pairsWide 380 evenOutLitP5N5))
      ((gramNodeWeight 5 6 : ℤ) * pairsWide 380 evenOutLitP5N6))
      ((gramNodeWeight 5 7 : ℤ) * pairsWide 380 evenOutLitP5N7))
    (zBias 256 380)))

/-- On panel `5`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP5B1 : (evenSumLitP5B1 : ℤ) =
    (gramNodeWeight 5 4 : ℤ) * pairsWide 380 (evenOut 5 4) +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 380 (evenOut 5 5) +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 380 (evenOut 5 6) +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 380 (evenOut 5 7) + zBias 256 380 := by
  rw [gramOutP5N4.2, gramOutP5N5.2, gramOutP5N6.2, gramOutP5N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
