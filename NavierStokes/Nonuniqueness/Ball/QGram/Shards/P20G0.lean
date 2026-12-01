/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `20`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `20`, odd sector. -/
def oddOutLitP20N0 : ℕ := precomputed% 10816 0x226811b158c810fe
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP20) (slot (80 * 1260) 1 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `20`, even sector. -/
def evenOutLitP20N0 : ℕ := precomputed% 6400 0x74cc09c948cb4f8f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP20) (slot (80 * 1257) 1 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N0 : oddOut 20 0 = oddOutLitP20N0 ∧
    evenOut 20 0 = evenOutLitP20N0 := by
  have h0 := oddGramNodesP20_spec 0
  have h1 := oddGramNodesP20_spec 1
  have h2 := evenGramNodesP20_spec 0
  have h3 := evenGramNodesP20_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N0 : slot 128 (25 * (25 + 1)) (oddOut 20 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 0) = 1 := by
  rw [gramOutP20N0.1, gramOutP20N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `20`, odd sector. -/
def oddOutLitP20N1 : ℕ := precomputed% 10816 0x741e211fd88c3418
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP20) (slot (80 * 1260) 3 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `20`, even sector. -/
def evenOutLitP20N1 : ℕ := precomputed% 6400 0x5900bf442b1a4669
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP20) (slot (80 * 1257) 3 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N1 : oddOut 20 1 = oddOutLitP20N1 ∧
    evenOut 20 1 = evenOutLitP20N1 := by
  have h0 := oddGramNodesP20_spec 2
  have h1 := oddGramNodesP20_spec 3
  have h2 := evenGramNodesP20_spec 2
  have h3 := evenGramNodesP20_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N1 : slot 128 (25 * (25 + 1)) (oddOut 20 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 1) = 1 := by
  rw [gramOutP20N1.1, gramOutP20N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `20`, odd sector. -/
def oddOutLitP20N2 : ℕ := precomputed% 10816 0xbbbfb48924a92c98
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP20) (slot (80 * 1260) 5 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `20`, even sector. -/
def evenOutLitP20N2 : ℕ := precomputed% 6400 0x32849d5981b26bd5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP20) (slot (80 * 1257) 5 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N2 : oddOut 20 2 = oddOutLitP20N2 ∧
    evenOut 20 2 = evenOutLitP20N2 := by
  have h0 := oddGramNodesP20_spec 4
  have h1 := oddGramNodesP20_spec 5
  have h2 := evenGramNodesP20_spec 4
  have h3 := evenGramNodesP20_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N2 : slot 128 (25 * (25 + 1)) (oddOut 20 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 2) = 1 := by
  rw [gramOutP20N2.1, gramOutP20N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `20`, odd sector. -/
def oddOutLitP20N3 : ℕ := precomputed% 10816 0xe34faa72b736ffa5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP20) (slot (80 * 1260) 7 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `20`, even sector. -/
def evenOutLitP20N3 : ℕ := precomputed% 6400 0x021610b7f17d6bcc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP20) (slot (80 * 1257) 7 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N3 : oddOut 20 3 = oddOutLitP20N3 ∧
    evenOut 20 3 = evenOutLitP20N3 := by
  have h0 := oddGramNodesP20_spec 6
  have h1 := oddGramNodesP20_spec 7
  have h2 := evenGramNodesP20_spec 6
  have h3 := evenGramNodesP20_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N3 : slot 128 (25 * (25 + 1)) (oddOut 20 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 3) = 1 := by
  rw [gramOutP20N3.1, gramOutP20N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `20`, odd sector, plus the
bias. -/
def oddSumLitP20B0 : ℕ := precomputed% 20800 0x925ef80f21855d6f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 0 : ℤ) * pairsWide 650 oddOutLitP20N0)
      ((gramNodeWeight 20 1 : ℤ) * pairsWide 650 oddOutLitP20N1))
      ((gramNodeWeight 20 2 : ℤ) * pairsWide 650 oddOutLitP20N2))
      ((gramNodeWeight 20 3 : ℤ) * pairsWide 650 oddOutLitP20N3))
    (zBias 256 650)))

/-- On panel `20`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP20B0 : (oddSumLitP20B0 : ℤ) =
    (gramNodeWeight 20 0 : ℤ) * pairsWide 650 (oddOut 20 0) +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 650 (oddOut 20 1) +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 650 (oddOut 20 2) +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 650 (oddOut 20 3) + zBias 256 650 := by
  rw [gramOutP20N0.1, gramOutP20N1.1, gramOutP20N2.1, gramOutP20N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `20`, even sector, plus the
bias. -/
def evenSumLitP20B0 : ℕ := precomputed% 12160 0x37d1694269a0b65f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 0 : ℤ) * pairsWide 380 evenOutLitP20N0)
      ((gramNodeWeight 20 1 : ℤ) * pairsWide 380 evenOutLitP20N1))
      ((gramNodeWeight 20 2 : ℤ) * pairsWide 380 evenOutLitP20N2))
      ((gramNodeWeight 20 3 : ℤ) * pairsWide 380 evenOutLitP20N3))
    (zBias 256 380)))

/-- On panel `20`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP20B0 : (evenSumLitP20B0 : ℤ) =
    (gramNodeWeight 20 0 : ℤ) * pairsWide 380 (evenOut 20 0) +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 380 (evenOut 20 1) +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 380 (evenOut 20 2) +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 380 (evenOut 20 3) + zBias 256 380 := by
  rw [gramOutP20N0.2, gramOutP20N1.2, gramOutP20N2.2, gramOutP20N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `20`, odd sector. -/
def oddOutLitP20N4 : ℕ := precomputed% 10816 0x7dc150be17b25224
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP20) (slot (80 * 1260) 9 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `20`, even sector. -/
def evenOutLitP20N4 : ℕ := precomputed% 6400 0x09cd0d5d281ec020
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP20) (slot (80 * 1257) 9 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N4 : oddOut 20 4 = oddOutLitP20N4 ∧
    evenOut 20 4 = evenOutLitP20N4 := by
  have h0 := oddGramNodesP20_spec 8
  have h1 := oddGramNodesP20_spec 9
  have h2 := evenGramNodesP20_spec 8
  have h3 := evenGramNodesP20_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N4 : slot 128 (25 * (25 + 1)) (oddOut 20 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 4) = 1 := by
  rw [gramOutP20N4.1, gramOutP20N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `20`, odd sector. -/
def oddOutLitP20N5 : ℕ := precomputed% 10816 0x85c80a39512ad793
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP20) (slot (80 * 1260) 11 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `20`, even sector. -/
def evenOutLitP20N5 : ℕ := precomputed% 6400 0x74d7a4a39185745d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP20) (slot (80 * 1257) 11 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N5 : oddOut 20 5 = oddOutLitP20N5 ∧
    evenOut 20 5 = evenOutLitP20N5 := by
  have h0 := oddGramNodesP20_spec 10
  have h1 := oddGramNodesP20_spec 11
  have h2 := evenGramNodesP20_spec 10
  have h3 := evenGramNodesP20_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N5 : slot 128 (25 * (25 + 1)) (oddOut 20 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 5) = 1 := by
  rw [gramOutP20N5.1, gramOutP20N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `20`, odd sector. -/
def oddOutLitP20N6 : ℕ := precomputed% 10816 0x074e795cc1675289
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP20) (slot (80 * 1260) 13 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `20`, even sector. -/
def evenOutLitP20N6 : ℕ := precomputed% 6400 0x121b22e4b42957af
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP20) (slot (80 * 1257) 13 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N6 : oddOut 20 6 = oddOutLitP20N6 ∧
    evenOut 20 6 = evenOutLitP20N6 := by
  have h0 := oddGramNodesP20_spec 12
  have h1 := oddGramNodesP20_spec 13
  have h2 := evenGramNodesP20_spec 12
  have h3 := evenGramNodesP20_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N6 : slot 128 (25 * (25 + 1)) (oddOut 20 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 6) = 1 := by
  rw [gramOutP20N6.1, gramOutP20N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `20`, odd sector. -/
def oddOutLitP20N7 : ℕ := precomputed% 10816 0xff9d5c3135d87fd0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP20) (slot (80 * 1260) 15 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `20`, even sector. -/
def evenOutLitP20N7 : ℕ := precomputed% 6400 0x467e57628a030797
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP20) (slot (80 * 1257) 15 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N7 : oddOut 20 7 = oddOutLitP20N7 ∧
    evenOut 20 7 = evenOutLitP20N7 := by
  have h0 := oddGramNodesP20_spec 14
  have h1 := oddGramNodesP20_spec 15
  have h2 := evenGramNodesP20_spec 14
  have h3 := evenGramNodesP20_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N7 : slot 128 (25 * (25 + 1)) (oddOut 20 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 7) = 1 := by
  rw [gramOutP20N7.1, gramOutP20N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `20`, odd sector, plus the
bias. -/
def oddSumLitP20B1 : ℕ := precomputed% 20800 0xf94f926d5c276086
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 4 : ℤ) * pairsWide 650 oddOutLitP20N4)
      ((gramNodeWeight 20 5 : ℤ) * pairsWide 650 oddOutLitP20N5))
      ((gramNodeWeight 20 6 : ℤ) * pairsWide 650 oddOutLitP20N6))
      ((gramNodeWeight 20 7 : ℤ) * pairsWide 650 oddOutLitP20N7))
    (zBias 256 650)))

/-- On panel `20`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP20B1 : (oddSumLitP20B1 : ℤ) =
    (gramNodeWeight 20 4 : ℤ) * pairsWide 650 (oddOut 20 4) +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 650 (oddOut 20 5) +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 650 (oddOut 20 6) +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 650 (oddOut 20 7) + zBias 256 650 := by
  rw [gramOutP20N4.1, gramOutP20N5.1, gramOutP20N6.1, gramOutP20N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `20`, even sector, plus the
bias. -/
def evenSumLitP20B1 : ℕ := precomputed% 12160 0x4c7a98af6b916197
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 4 : ℤ) * pairsWide 380 evenOutLitP20N4)
      ((gramNodeWeight 20 5 : ℤ) * pairsWide 380 evenOutLitP20N5))
      ((gramNodeWeight 20 6 : ℤ) * pairsWide 380 evenOutLitP20N6))
      ((gramNodeWeight 20 7 : ℤ) * pairsWide 380 evenOutLitP20N7))
    (zBias 256 380)))

/-- On panel `20`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP20B1 : (evenSumLitP20B1 : ℤ) =
    (gramNodeWeight 20 4 : ℤ) * pairsWide 380 (evenOut 20 4) +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 380 (evenOut 20 5) +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 380 (evenOut 20 6) +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 380 (evenOut 20 7) + zBias 256 380 := by
  rw [gramOutP20N4.2, gramOutP20N5.2, gramOutP20N6.2, gramOutP20N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
