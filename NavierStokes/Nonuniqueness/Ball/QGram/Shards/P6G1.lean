/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `6`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `6`, odd sector. -/
def oddOutLitP6N8 : ℕ := precomputed% 10816 0x47515bb3f1f4202c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP6) (slot (80 * 1260) 17 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `6`, even sector. -/
def evenOutLitP6N8 : ℕ := precomputed% 6400 0x9b40d815fadfb7d3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP6) (slot (80 * 1257) 17 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N8 : oddOut 6 8 = oddOutLitP6N8 ∧
    evenOut 6 8 = evenOutLitP6N8 := by
  have h0 := oddGramNodesP6_spec 16
  have h1 := oddGramNodesP6_spec 17
  have h2 := evenGramNodesP6_spec 16
  have h3 := evenGramNodesP6_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N8 : slot 128 (25 * (25 + 1)) (oddOut 6 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 8) = 1 := by
  rw [gramOutP6N8.1, gramOutP6N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `6`, odd sector. -/
def oddOutLitP6N9 : ℕ := precomputed% 10816 0x2f68fd1266ad3a45
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP6) (slot (80 * 1260) 19 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `6`, even sector. -/
def evenOutLitP6N9 : ℕ := precomputed% 6400 0x9d15df2556235752
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP6) (slot (80 * 1257) 19 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N9 : oddOut 6 9 = oddOutLitP6N9 ∧
    evenOut 6 9 = evenOutLitP6N9 := by
  have h0 := oddGramNodesP6_spec 18
  have h1 := oddGramNodesP6_spec 19
  have h2 := evenGramNodesP6_spec 18
  have h3 := evenGramNodesP6_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N9 : slot 128 (25 * (25 + 1)) (oddOut 6 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 9) = 1 := by
  rw [gramOutP6N9.1, gramOutP6N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `6`, odd sector. -/
def oddOutLitP6N10 : ℕ := precomputed% 10816 0x7f0c8325c979cf5d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP6) (slot (80 * 1260) 21 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `6`, even sector. -/
def evenOutLitP6N10 : ℕ := precomputed% 6400 0x41751623055177d4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP6) (slot (80 * 1257) 21 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N10 : oddOut 6 10 = oddOutLitP6N10 ∧
    evenOut 6 10 = evenOutLitP6N10 := by
  have h0 := oddGramNodesP6_spec 20
  have h1 := oddGramNodesP6_spec 21
  have h2 := evenGramNodesP6_spec 20
  have h3 := evenGramNodesP6_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N10 : slot 128 (25 * (25 + 1)) (oddOut 6 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 10) = 1 := by
  rw [gramOutP6N10.1, gramOutP6N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `6`, odd sector. -/
def oddOutLitP6N11 : ℕ := precomputed% 10816 0xdd317f2667739e74
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP6) (slot (80 * 1260) 23 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `6`, even sector. -/
def evenOutLitP6N11 : ℕ := precomputed% 6400 0xf2308c39d6208e0d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP6) (slot (80 * 1257) 23 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N11 : oddOut 6 11 = oddOutLitP6N11 ∧
    evenOut 6 11 = evenOutLitP6N11 := by
  have h0 := oddGramNodesP6_spec 22
  have h1 := oddGramNodesP6_spec 23
  have h2 := evenGramNodesP6_spec 22
  have h3 := evenGramNodesP6_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N11 : slot 128 (25 * (25 + 1)) (oddOut 6 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 11) = 1 := by
  rw [gramOutP6N11.1, gramOutP6N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `6`, odd sector, plus the
bias. -/
def oddSumLitP6B2 : ℕ := precomputed% 20800 0x3ec9c868d25ca794
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 8 : ℤ) * pairsWide 650 oddOutLitP6N8)
      ((gramNodeWeight 6 9 : ℤ) * pairsWide 650 oddOutLitP6N9))
      ((gramNodeWeight 6 10 : ℤ) * pairsWide 650 oddOutLitP6N10))
      ((gramNodeWeight 6 11 : ℤ) * pairsWide 650 oddOutLitP6N11))
    (zBias 256 650)))

/-- On panel `6`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP6B2 : (oddSumLitP6B2 : ℤ) =
    (gramNodeWeight 6 8 : ℤ) * pairsWide 650 (oddOut 6 8) +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 650 (oddOut 6 9) +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 650 (oddOut 6 10) +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 650 (oddOut 6 11) + zBias 256 650 := by
  rw [gramOutP6N8.1, gramOutP6N9.1, gramOutP6N10.1, gramOutP6N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `6`, even sector, plus the
bias. -/
def evenSumLitP6B2 : ℕ := precomputed% 12160 0x15899779efac701e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 8 : ℤ) * pairsWide 380 evenOutLitP6N8)
      ((gramNodeWeight 6 9 : ℤ) * pairsWide 380 evenOutLitP6N9))
      ((gramNodeWeight 6 10 : ℤ) * pairsWide 380 evenOutLitP6N10))
      ((gramNodeWeight 6 11 : ℤ) * pairsWide 380 evenOutLitP6N11))
    (zBias 256 380)))

/-- On panel `6`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP6B2 : (evenSumLitP6B2 : ℤ) =
    (gramNodeWeight 6 8 : ℤ) * pairsWide 380 (evenOut 6 8) +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 380 (evenOut 6 9) +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 380 (evenOut 6 10) +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 380 (evenOut 6 11) + zBias 256 380 := by
  rw [gramOutP6N8.2, gramOutP6N9.2, gramOutP6N10.2, gramOutP6N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `6`, odd sector. -/
def oddOutLitP6N12 : ℕ := precomputed% 10816 0x1ac6761b3ba92c79
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP6) (slot (80 * 1260) 25 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `6`, even sector. -/
def evenOutLitP6N12 : ℕ := precomputed% 6400 0xc147ab8eb2a14dd1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP6) (slot (80 * 1257) 25 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N12 : oddOut 6 12 = oddOutLitP6N12 ∧
    evenOut 6 12 = evenOutLitP6N12 := by
  have h0 := oddGramNodesP6_spec 24
  have h1 := oddGramNodesP6_spec 25
  have h2 := evenGramNodesP6_spec 24
  have h3 := evenGramNodesP6_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N12 : slot 128 (25 * (25 + 1)) (oddOut 6 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 12) = 1 := by
  rw [gramOutP6N12.1, gramOutP6N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `6`, odd sector. -/
def oddOutLitP6N13 : ℕ := precomputed% 10816 0x8fed663d4e98843f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP6) (slot (80 * 1260) 27 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `6`, even sector. -/
def evenOutLitP6N13 : ℕ := precomputed% 6400 0x8a4b0d0420f1b023
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP6) (slot (80 * 1257) 27 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N13 : oddOut 6 13 = oddOutLitP6N13 ∧
    evenOut 6 13 = evenOutLitP6N13 := by
  have h0 := oddGramNodesP6_spec 26
  have h1 := oddGramNodesP6_spec 27
  have h2 := evenGramNodesP6_spec 26
  have h3 := evenGramNodesP6_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N13 : slot 128 (25 * (25 + 1)) (oddOut 6 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 13) = 1 := by
  rw [gramOutP6N13.1, gramOutP6N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `6`, odd sector. -/
def oddOutLitP6N14 : ℕ := precomputed% 10816 0x5aa1ad57f754ce75
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP6) (slot (80 * 1260) 29 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `6`, even sector. -/
def evenOutLitP6N14 : ℕ := precomputed% 6400 0x5366b6939f4d149e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP6) (slot (80 * 1257) 29 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N14 : oddOut 6 14 = oddOutLitP6N14 ∧
    evenOut 6 14 = evenOutLitP6N14 := by
  have h0 := oddGramNodesP6_spec 28
  have h1 := oddGramNodesP6_spec 29
  have h2 := evenGramNodesP6_spec 28
  have h3 := evenGramNodesP6_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N14 : slot 128 (25 * (25 + 1)) (oddOut 6 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 14) = 1 := by
  rw [gramOutP6N14.1, gramOutP6N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `6`, odd sector. -/
def oddOutLitP6N15 : ℕ := precomputed% 10816 0xcb8ffd67107651e5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP6) (slot (80 * 1260) 31 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `6`, even sector. -/
def evenOutLitP6N15 : ℕ := precomputed% 6400 0x9ac8ca696b7a5617
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP6) (slot (80 * 1257) 31 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N15 : oddOut 6 15 = oddOutLitP6N15 ∧
    evenOut 6 15 = evenOutLitP6N15 := by
  have h0 := oddGramNodesP6_spec 30
  have h1 := oddGramNodesP6_spec 31
  have h2 := evenGramNodesP6_spec 30
  have h3 := evenGramNodesP6_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N15 : slot 128 (25 * (25 + 1)) (oddOut 6 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 15) = 1 := by
  rw [gramOutP6N15.1, gramOutP6N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `6`, odd sector, plus the
bias. -/
def oddSumLitP6B3 : ℕ := precomputed% 20800 0x34959dd0f13f7fc6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 12 : ℤ) * pairsWide 650 oddOutLitP6N12)
      ((gramNodeWeight 6 13 : ℤ) * pairsWide 650 oddOutLitP6N13))
      ((gramNodeWeight 6 14 : ℤ) * pairsWide 650 oddOutLitP6N14))
      ((gramNodeWeight 6 15 : ℤ) * pairsWide 650 oddOutLitP6N15))
    (zBias 256 650)))

/-- On panel `6`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP6B3 : (oddSumLitP6B3 : ℤ) =
    (gramNodeWeight 6 12 : ℤ) * pairsWide 650 (oddOut 6 12) +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 650 (oddOut 6 13) +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 650 (oddOut 6 14) +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 650 (oddOut 6 15) + zBias 256 650 := by
  rw [gramOutP6N12.1, gramOutP6N13.1, gramOutP6N14.1, gramOutP6N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `6`, even sector, plus the
bias. -/
def evenSumLitP6B3 : ℕ := precomputed% 12160 0xf6ccc2a417cd67db
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 12 : ℤ) * pairsWide 380 evenOutLitP6N12)
      ((gramNodeWeight 6 13 : ℤ) * pairsWide 380 evenOutLitP6N13))
      ((gramNodeWeight 6 14 : ℤ) * pairsWide 380 evenOutLitP6N14))
      ((gramNodeWeight 6 15 : ℤ) * pairsWide 380 evenOutLitP6N15))
    (zBias 256 380)))

/-- On panel `6`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP6B3 : (evenSumLitP6B3 : ℤ) =
    (gramNodeWeight 6 12 : ℤ) * pairsWide 380 (evenOut 6 12) +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 380 (evenOut 6 13) +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 380 (evenOut 6 14) +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 380 (evenOut 6 15) + zBias 256 380 := by
  rw [gramOutP6N12.2, gramOutP6N13.2, gramOutP6N14.2, gramOutP6N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
