/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `29`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `29`, odd sector. -/
def oddOutLitP29N0 : ℕ := precomputed% 10816 0x1445e62fc2eb260a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP29) (slot (80 * 1260) 1 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `29`, even sector. -/
def evenOutLitP29N0 : ℕ := precomputed% 6400 0x989a85469849ad52
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP29) (slot (80 * 1257) 1 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N0 : oddOut 29 0 = oddOutLitP29N0 ∧
    evenOut 29 0 = evenOutLitP29N0 := by
  have h0 := oddGramNodesP29_spec 0
  have h1 := oddGramNodesP29_spec 1
  have h2 := evenGramNodesP29_spec 0
  have h3 := evenGramNodesP29_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N0 : slot 128 (25 * (25 + 1)) (oddOut 29 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 0) = 1 := by
  rw [gramOutP29N0.1, gramOutP29N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `29`, odd sector. -/
def oddOutLitP29N1 : ℕ := precomputed% 10816 0xd665fd40082282f4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP29) (slot (80 * 1260) 3 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `29`, even sector. -/
def evenOutLitP29N1 : ℕ := precomputed% 6400 0x99ea65f7cecba2b0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP29) (slot (80 * 1257) 3 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N1 : oddOut 29 1 = oddOutLitP29N1 ∧
    evenOut 29 1 = evenOutLitP29N1 := by
  have h0 := oddGramNodesP29_spec 2
  have h1 := oddGramNodesP29_spec 3
  have h2 := evenGramNodesP29_spec 2
  have h3 := evenGramNodesP29_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N1 : slot 128 (25 * (25 + 1)) (oddOut 29 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 1) = 1 := by
  rw [gramOutP29N1.1, gramOutP29N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `29`, odd sector. -/
def oddOutLitP29N2 : ℕ := precomputed% 10816 0x74d1a21526363304
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP29) (slot (80 * 1260) 5 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `29`, even sector. -/
def evenOutLitP29N2 : ℕ := precomputed% 6400 0xc18abd18abff8092
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP29) (slot (80 * 1257) 5 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N2 : oddOut 29 2 = oddOutLitP29N2 ∧
    evenOut 29 2 = evenOutLitP29N2 := by
  have h0 := oddGramNodesP29_spec 4
  have h1 := oddGramNodesP29_spec 5
  have h2 := evenGramNodesP29_spec 4
  have h3 := evenGramNodesP29_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N2 : slot 128 (25 * (25 + 1)) (oddOut 29 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 2) = 1 := by
  rw [gramOutP29N2.1, gramOutP29N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `29`, odd sector. -/
def oddOutLitP29N3 : ℕ := precomputed% 10816 0x2d596ddf7ac0f468
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP29) (slot (80 * 1260) 7 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `29`, even sector. -/
def evenOutLitP29N3 : ℕ := precomputed% 6400 0x603b76f52bbc0e46
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP29) (slot (80 * 1257) 7 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N3 : oddOut 29 3 = oddOutLitP29N3 ∧
    evenOut 29 3 = evenOutLitP29N3 := by
  have h0 := oddGramNodesP29_spec 6
  have h1 := oddGramNodesP29_spec 7
  have h2 := evenGramNodesP29_spec 6
  have h3 := evenGramNodesP29_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N3 : slot 128 (25 * (25 + 1)) (oddOut 29 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 3) = 1 := by
  rw [gramOutP29N3.1, gramOutP29N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B0 : ℕ := precomputed% 20800 0x8b4425ba0aee0979
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 0 : ℤ) * pairsWide 650 oddOutLitP29N0)
      ((gramNodeWeight 29 1 : ℤ) * pairsWide 650 oddOutLitP29N1))
      ((gramNodeWeight 29 2 : ℤ) * pairsWide 650 oddOutLitP29N2))
      ((gramNodeWeight 29 3 : ℤ) * pairsWide 650 oddOutLitP29N3))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B0 : (oddSumLitP29B0 : ℤ) =
    (gramNodeWeight 29 0 : ℤ) * pairsWide 650 (oddOut 29 0) +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 650 (oddOut 29 1) +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 650 (oddOut 29 2) +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 650 (oddOut 29 3) + zBias 256 650 := by
  rw [gramOutP29N0.1, gramOutP29N1.1, gramOutP29N2.1, gramOutP29N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B0 : ℕ := precomputed% 12160 0x8731a80f816de28a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 0 : ℤ) * pairsWide 380 evenOutLitP29N0)
      ((gramNodeWeight 29 1 : ℤ) * pairsWide 380 evenOutLitP29N1))
      ((gramNodeWeight 29 2 : ℤ) * pairsWide 380 evenOutLitP29N2))
      ((gramNodeWeight 29 3 : ℤ) * pairsWide 380 evenOutLitP29N3))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B0 : (evenSumLitP29B0 : ℤ) =
    (gramNodeWeight 29 0 : ℤ) * pairsWide 380 (evenOut 29 0) +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 380 (evenOut 29 1) +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 380 (evenOut 29 2) +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 380 (evenOut 29 3) + zBias 256 380 := by
  rw [gramOutP29N0.2, gramOutP29N1.2, gramOutP29N2.2, gramOutP29N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `29`, odd sector. -/
def oddOutLitP29N4 : ℕ := precomputed% 10816 0xe268e3939da604fa
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP29) (slot (80 * 1260) 9 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `29`, even sector. -/
def evenOutLitP29N4 : ℕ := precomputed% 6400 0x01d270d8887b7e87
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP29) (slot (80 * 1257) 9 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N4 : oddOut 29 4 = oddOutLitP29N4 ∧
    evenOut 29 4 = evenOutLitP29N4 := by
  have h0 := oddGramNodesP29_spec 8
  have h1 := oddGramNodesP29_spec 9
  have h2 := evenGramNodesP29_spec 8
  have h3 := evenGramNodesP29_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N4 : slot 128 (25 * (25 + 1)) (oddOut 29 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 4) = 1 := by
  rw [gramOutP29N4.1, gramOutP29N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `29`, odd sector. -/
def oddOutLitP29N5 : ℕ := precomputed% 10816 0x675fa024e5419fca
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP29) (slot (80 * 1260) 11 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `29`, even sector. -/
def evenOutLitP29N5 : ℕ := precomputed% 6400 0x2a9aeda2c2030274
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP29) (slot (80 * 1257) 11 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N5 : oddOut 29 5 = oddOutLitP29N5 ∧
    evenOut 29 5 = evenOutLitP29N5 := by
  have h0 := oddGramNodesP29_spec 10
  have h1 := oddGramNodesP29_spec 11
  have h2 := evenGramNodesP29_spec 10
  have h3 := evenGramNodesP29_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N5 : slot 128 (25 * (25 + 1)) (oddOut 29 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 5) = 1 := by
  rw [gramOutP29N5.1, gramOutP29N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `29`, odd sector. -/
def oddOutLitP29N6 : ℕ := precomputed% 10816 0xe41e9a3d94193835
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP29) (slot (80 * 1260) 13 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `29`, even sector. -/
def evenOutLitP29N6 : ℕ := precomputed% 6400 0xe509608842c27dc4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP29) (slot (80 * 1257) 13 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N6 : oddOut 29 6 = oddOutLitP29N6 ∧
    evenOut 29 6 = evenOutLitP29N6 := by
  have h0 := oddGramNodesP29_spec 12
  have h1 := oddGramNodesP29_spec 13
  have h2 := evenGramNodesP29_spec 12
  have h3 := evenGramNodesP29_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N6 : slot 128 (25 * (25 + 1)) (oddOut 29 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 6) = 1 := by
  rw [gramOutP29N6.1, gramOutP29N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `29`, odd sector. -/
def oddOutLitP29N7 : ℕ := precomputed% 10816 0xb345cf1085358cec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP29) (slot (80 * 1260) 15 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `29`, even sector. -/
def evenOutLitP29N7 : ℕ := precomputed% 6400 0x298132ea7b02ad67
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP29) (slot (80 * 1257) 15 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N7 : oddOut 29 7 = oddOutLitP29N7 ∧
    evenOut 29 7 = evenOutLitP29N7 := by
  have h0 := oddGramNodesP29_spec 14
  have h1 := oddGramNodesP29_spec 15
  have h2 := evenGramNodesP29_spec 14
  have h3 := evenGramNodesP29_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N7 : slot 128 (25 * (25 + 1)) (oddOut 29 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 7) = 1 := by
  rw [gramOutP29N7.1, gramOutP29N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B1 : ℕ := precomputed% 20800 0xa71b26ea50f14ff1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 4 : ℤ) * pairsWide 650 oddOutLitP29N4)
      ((gramNodeWeight 29 5 : ℤ) * pairsWide 650 oddOutLitP29N5))
      ((gramNodeWeight 29 6 : ℤ) * pairsWide 650 oddOutLitP29N6))
      ((gramNodeWeight 29 7 : ℤ) * pairsWide 650 oddOutLitP29N7))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B1 : (oddSumLitP29B1 : ℤ) =
    (gramNodeWeight 29 4 : ℤ) * pairsWide 650 (oddOut 29 4) +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 650 (oddOut 29 5) +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 650 (oddOut 29 6) +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 650 (oddOut 29 7) + zBias 256 650 := by
  rw [gramOutP29N4.1, gramOutP29N5.1, gramOutP29N6.1, gramOutP29N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B1 : ℕ := precomputed% 12160 0xf8c8b8d56b10ff2d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 4 : ℤ) * pairsWide 380 evenOutLitP29N4)
      ((gramNodeWeight 29 5 : ℤ) * pairsWide 380 evenOutLitP29N5))
      ((gramNodeWeight 29 6 : ℤ) * pairsWide 380 evenOutLitP29N6))
      ((gramNodeWeight 29 7 : ℤ) * pairsWide 380 evenOutLitP29N7))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B1 : (evenSumLitP29B1 : ℤ) =
    (gramNodeWeight 29 4 : ℤ) * pairsWide 380 (evenOut 29 4) +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 380 (evenOut 29 5) +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 380 (evenOut 29 6) +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 380 (evenOut 29 7) + zBias 256 380 := by
  rw [gramOutP29N4.2, gramOutP29N5.2, gramOutP29N6.2, gramOutP29N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
