/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `18`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `18`, odd sector. -/
def oddOutLitP18N8 : ℕ := precomputed% 10816 0x7f0331740d76403b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP18) (slot (80 * 1260) 17 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `18`, even sector. -/
def evenOutLitP18N8 : ℕ := precomputed% 6400 0x00bd945868797880
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP18) (slot (80 * 1257) 17 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N8 : oddOut 18 8 = oddOutLitP18N8 ∧
    evenOut 18 8 = evenOutLitP18N8 := by
  have h0 := oddGramNodesP18_spec 16
  have h1 := oddGramNodesP18_spec 17
  have h2 := evenGramNodesP18_spec 16
  have h3 := evenGramNodesP18_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N8 : slot 128 (25 * (25 + 1)) (oddOut 18 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 8) = 1 := by
  rw [gramOutP18N8.1, gramOutP18N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `18`, odd sector. -/
def oddOutLitP18N9 : ℕ := precomputed% 10816 0x976f43e0c422a6b0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP18) (slot (80 * 1260) 19 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `18`, even sector. -/
def evenOutLitP18N9 : ℕ := precomputed% 6400 0xcf43f44cd416cf37
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP18) (slot (80 * 1257) 19 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N9 : oddOut 18 9 = oddOutLitP18N9 ∧
    evenOut 18 9 = evenOutLitP18N9 := by
  have h0 := oddGramNodesP18_spec 18
  have h1 := oddGramNodesP18_spec 19
  have h2 := evenGramNodesP18_spec 18
  have h3 := evenGramNodesP18_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N9 : slot 128 (25 * (25 + 1)) (oddOut 18 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 9) = 1 := by
  rw [gramOutP18N9.1, gramOutP18N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `18`, odd sector. -/
def oddOutLitP18N10 : ℕ := precomputed% 10816 0x8423e8a5b2877fc6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP18) (slot (80 * 1260) 21 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `18`, even sector. -/
def evenOutLitP18N10 : ℕ := precomputed% 6400 0xeb720a414ff4855a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP18) (slot (80 * 1257) 21 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N10 : oddOut 18 10 = oddOutLitP18N10 ∧
    evenOut 18 10 = evenOutLitP18N10 := by
  have h0 := oddGramNodesP18_spec 20
  have h1 := oddGramNodesP18_spec 21
  have h2 := evenGramNodesP18_spec 20
  have h3 := evenGramNodesP18_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N10 : slot 128 (25 * (25 + 1)) (oddOut 18 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 10) = 1 := by
  rw [gramOutP18N10.1, gramOutP18N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `18`, odd sector. -/
def oddOutLitP18N11 : ℕ := precomputed% 10816 0x8379b0948e3186ee
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP18) (slot (80 * 1260) 23 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `18`, even sector. -/
def evenOutLitP18N11 : ℕ := precomputed% 6400 0x9a3bbd3603121c67
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP18) (slot (80 * 1257) 23 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N11 : oddOut 18 11 = oddOutLitP18N11 ∧
    evenOut 18 11 = evenOutLitP18N11 := by
  have h0 := oddGramNodesP18_spec 22
  have h1 := oddGramNodesP18_spec 23
  have h2 := evenGramNodesP18_spec 22
  have h3 := evenGramNodesP18_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N11 : slot 128 (25 * (25 + 1)) (oddOut 18 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 11) = 1 := by
  rw [gramOutP18N11.1, gramOutP18N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B2 : ℕ := precomputed% 20800 0xe7916c8689ed5ac2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 8 : ℤ) * pairsWide 650 oddOutLitP18N8)
      ((gramNodeWeight 18 9 : ℤ) * pairsWide 650 oddOutLitP18N9))
      ((gramNodeWeight 18 10 : ℤ) * pairsWide 650 oddOutLitP18N10))
      ((gramNodeWeight 18 11 : ℤ) * pairsWide 650 oddOutLitP18N11))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B2 : (oddSumLitP18B2 : ℤ) =
    (gramNodeWeight 18 8 : ℤ) * pairsWide 650 (oddOut 18 8) +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 650 (oddOut 18 9) +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 650 (oddOut 18 10) +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 650 (oddOut 18 11) + zBias 256 650 := by
  rw [gramOutP18N8.1, gramOutP18N9.1, gramOutP18N10.1, gramOutP18N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B2 : ℕ := precomputed% 12160 0x17d43bd8a3b1e2f0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 8 : ℤ) * pairsWide 380 evenOutLitP18N8)
      ((gramNodeWeight 18 9 : ℤ) * pairsWide 380 evenOutLitP18N9))
      ((gramNodeWeight 18 10 : ℤ) * pairsWide 380 evenOutLitP18N10))
      ((gramNodeWeight 18 11 : ℤ) * pairsWide 380 evenOutLitP18N11))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B2 : (evenSumLitP18B2 : ℤ) =
    (gramNodeWeight 18 8 : ℤ) * pairsWide 380 (evenOut 18 8) +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 380 (evenOut 18 9) +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 380 (evenOut 18 10) +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 380 (evenOut 18 11) + zBias 256 380 := by
  rw [gramOutP18N8.2, gramOutP18N9.2, gramOutP18N10.2, gramOutP18N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `18`, odd sector. -/
def oddOutLitP18N12 : ℕ := precomputed% 10816 0x298a42ddb5766640
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP18) (slot (80 * 1260) 25 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `18`, even sector. -/
def evenOutLitP18N12 : ℕ := precomputed% 6400 0xdd7ae8aea3a627df
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP18) (slot (80 * 1257) 25 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N12 : oddOut 18 12 = oddOutLitP18N12 ∧
    evenOut 18 12 = evenOutLitP18N12 := by
  have h0 := oddGramNodesP18_spec 24
  have h1 := oddGramNodesP18_spec 25
  have h2 := evenGramNodesP18_spec 24
  have h3 := evenGramNodesP18_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N12 : slot 128 (25 * (25 + 1)) (oddOut 18 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 12) = 1 := by
  rw [gramOutP18N12.1, gramOutP18N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `18`, odd sector. -/
def oddOutLitP18N13 : ℕ := precomputed% 10816 0xae76c0a7347bea36
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP18) (slot (80 * 1260) 27 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `18`, even sector. -/
def evenOutLitP18N13 : ℕ := precomputed% 6400 0x83470854b593dbaf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP18) (slot (80 * 1257) 27 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N13 : oddOut 18 13 = oddOutLitP18N13 ∧
    evenOut 18 13 = evenOutLitP18N13 := by
  have h0 := oddGramNodesP18_spec 26
  have h1 := oddGramNodesP18_spec 27
  have h2 := evenGramNodesP18_spec 26
  have h3 := evenGramNodesP18_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N13 : slot 128 (25 * (25 + 1)) (oddOut 18 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 13) = 1 := by
  rw [gramOutP18N13.1, gramOutP18N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `18`, odd sector. -/
def oddOutLitP18N14 : ℕ := precomputed% 10816 0xc3531c13f6827405
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP18) (slot (80 * 1260) 29 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `18`, even sector. -/
def evenOutLitP18N14 : ℕ := precomputed% 6400 0x9d05295113df4f94
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP18) (slot (80 * 1257) 29 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N14 : oddOut 18 14 = oddOutLitP18N14 ∧
    evenOut 18 14 = evenOutLitP18N14 := by
  have h0 := oddGramNodesP18_spec 28
  have h1 := oddGramNodesP18_spec 29
  have h2 := evenGramNodesP18_spec 28
  have h3 := evenGramNodesP18_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N14 : slot 128 (25 * (25 + 1)) (oddOut 18 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 14) = 1 := by
  rw [gramOutP18N14.1, gramOutP18N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `18`, odd sector. -/
def oddOutLitP18N15 : ℕ := precomputed% 10816 0x833b43c1d126a868
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP18) (slot (80 * 1260) 31 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `18`, even sector. -/
def evenOutLitP18N15 : ℕ := precomputed% 6400 0xf068a29e871439d0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP18) (slot (80 * 1257) 31 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N15 : oddOut 18 15 = oddOutLitP18N15 ∧
    evenOut 18 15 = evenOutLitP18N15 := by
  have h0 := oddGramNodesP18_spec 30
  have h1 := oddGramNodesP18_spec 31
  have h2 := evenGramNodesP18_spec 30
  have h3 := evenGramNodesP18_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N15 : slot 128 (25 * (25 + 1)) (oddOut 18 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 15) = 1 := by
  rw [gramOutP18N15.1, gramOutP18N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B3 : ℕ := precomputed% 20800 0x661e131c76a9a4a0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 12 : ℤ) * pairsWide 650 oddOutLitP18N12)
      ((gramNodeWeight 18 13 : ℤ) * pairsWide 650 oddOutLitP18N13))
      ((gramNodeWeight 18 14 : ℤ) * pairsWide 650 oddOutLitP18N14))
      ((gramNodeWeight 18 15 : ℤ) * pairsWide 650 oddOutLitP18N15))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B3 : (oddSumLitP18B3 : ℤ) =
    (gramNodeWeight 18 12 : ℤ) * pairsWide 650 (oddOut 18 12) +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 650 (oddOut 18 13) +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 650 (oddOut 18 14) +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 650 (oddOut 18 15) + zBias 256 650 := by
  rw [gramOutP18N12.1, gramOutP18N13.1, gramOutP18N14.1, gramOutP18N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B3 : ℕ := precomputed% 12160 0xe39f8c0d5ecdf502
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 12 : ℤ) * pairsWide 380 evenOutLitP18N12)
      ((gramNodeWeight 18 13 : ℤ) * pairsWide 380 evenOutLitP18N13))
      ((gramNodeWeight 18 14 : ℤ) * pairsWide 380 evenOutLitP18N14))
      ((gramNodeWeight 18 15 : ℤ) * pairsWide 380 evenOutLitP18N15))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B3 : (evenSumLitP18B3 : ℤ) =
    (gramNodeWeight 18 12 : ℤ) * pairsWide 380 (evenOut 18 12) +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 380 (evenOut 18 13) +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 380 (evenOut 18 14) +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 380 (evenOut 18 15) + zBias 256 380 := by
  rw [gramOutP18N12.2, gramOutP18N13.2, gramOutP18N14.2, gramOutP18N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
