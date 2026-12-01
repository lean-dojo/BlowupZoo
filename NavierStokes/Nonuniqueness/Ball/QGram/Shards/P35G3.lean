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
# The Gram kernel at nodes `24`, …, `31` of panel `35`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `35`, odd sector. -/
def oddOutLitP35N24 : ℕ := precomputed% 10816 0x3d654c605fbfa028
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP35) (slot (80 * 1260) 49 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `35`, even sector. -/
def evenOutLitP35N24 : ℕ := precomputed% 6400 0xf281bfe0aa0bc1e6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP35) (slot (80 * 1257) 49 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N24 : oddOut 35 24 = oddOutLitP35N24 ∧
    evenOut 35 24 = evenOutLitP35N24 := by
  have h0 := oddGramNodesP35_spec 48
  have h1 := oddGramNodesP35_spec 49
  have h2 := evenGramNodesP35_spec 48
  have h3 := evenGramNodesP35_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N24 : slot 128 (25 * (25 + 1)) (oddOut 35 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 24) = 1 := by
  rw [gramOutP35N24.1, gramOutP35N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `35`, odd sector. -/
def oddOutLitP35N25 : ℕ := precomputed% 10816 0x4a9730d003351790
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP35) (slot (80 * 1260) 51 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `35`, even sector. -/
def evenOutLitP35N25 : ℕ := precomputed% 6400 0xeaf95039fc4a605e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP35) (slot (80 * 1257) 51 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N25 : oddOut 35 25 = oddOutLitP35N25 ∧
    evenOut 35 25 = evenOutLitP35N25 := by
  have h0 := oddGramNodesP35_spec 50
  have h1 := oddGramNodesP35_spec 51
  have h2 := evenGramNodesP35_spec 50
  have h3 := evenGramNodesP35_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N25 : slot 128 (25 * (25 + 1)) (oddOut 35 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 25) = 1 := by
  rw [gramOutP35N25.1, gramOutP35N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `35`, odd sector. -/
def oddOutLitP35N26 : ℕ := precomputed% 10816 0xa9117b7d09d66655
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP35) (slot (80 * 1260) 53 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `35`, even sector. -/
def evenOutLitP35N26 : ℕ := precomputed% 6400 0xc382d08018241ff4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP35) (slot (80 * 1257) 53 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N26 : oddOut 35 26 = oddOutLitP35N26 ∧
    evenOut 35 26 = evenOutLitP35N26 := by
  have h0 := oddGramNodesP35_spec 52
  have h1 := oddGramNodesP35_spec 53
  have h2 := evenGramNodesP35_spec 52
  have h3 := evenGramNodesP35_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N26 : slot 128 (25 * (25 + 1)) (oddOut 35 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 26) = 1 := by
  rw [gramOutP35N26.1, gramOutP35N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `35`, odd sector. -/
def oddOutLitP35N27 : ℕ := precomputed% 10816 0xa2dfa33d1f5db98a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP35) (slot (80 * 1260) 55 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `35`, even sector. -/
def evenOutLitP35N27 : ℕ := precomputed% 6400 0x33018f4f8f744a3c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP35) (slot (80 * 1257) 55 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N27 : oddOut 35 27 = oddOutLitP35N27 ∧
    evenOut 35 27 = evenOutLitP35N27 := by
  have h0 := oddGramNodesP35_spec 54
  have h1 := oddGramNodesP35_spec 55
  have h2 := evenGramNodesP35_spec 54
  have h3 := evenGramNodesP35_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N27 : slot 128 (25 * (25 + 1)) (oddOut 35 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 27) = 1 := by
  rw [gramOutP35N27.1, gramOutP35N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B6 : ℕ := precomputed% 20800 0x8a13df9a08cfc8cd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 24 : ℤ) * pairsWide 650 oddOutLitP35N24)
      ((gramNodeWeight 35 25 : ℤ) * pairsWide 650 oddOutLitP35N25))
      ((gramNodeWeight 35 26 : ℤ) * pairsWide 650 oddOutLitP35N26))
      ((gramNodeWeight 35 27 : ℤ) * pairsWide 650 oddOutLitP35N27))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B6 : (oddSumLitP35B6 : ℤ) =
    (gramNodeWeight 35 24 : ℤ) * pairsWide 650 (oddOut 35 24) +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 650 (oddOut 35 25) +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 650 (oddOut 35 26) +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 650 (oddOut 35 27) + zBias 256 650 := by
  rw [gramOutP35N24.1, gramOutP35N25.1, gramOutP35N26.1, gramOutP35N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B6 : ℕ := precomputed% 12160 0x1b84f56d82579fa6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 24 : ℤ) * pairsWide 380 evenOutLitP35N24)
      ((gramNodeWeight 35 25 : ℤ) * pairsWide 380 evenOutLitP35N25))
      ((gramNodeWeight 35 26 : ℤ) * pairsWide 380 evenOutLitP35N26))
      ((gramNodeWeight 35 27 : ℤ) * pairsWide 380 evenOutLitP35N27))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B6 : (evenSumLitP35B6 : ℤ) =
    (gramNodeWeight 35 24 : ℤ) * pairsWide 380 (evenOut 35 24) +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 380 (evenOut 35 25) +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 380 (evenOut 35 26) +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 380 (evenOut 35 27) + zBias 256 380 := by
  rw [gramOutP35N24.2, gramOutP35N25.2, gramOutP35N26.2, gramOutP35N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `35`, odd sector. -/
def oddOutLitP35N28 : ℕ := precomputed% 10816 0x7663eae82f210504
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP35) (slot (80 * 1260) 57 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `35`, even sector. -/
def evenOutLitP35N28 : ℕ := precomputed% 6400 0x01705e5cef7acf0c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP35) (slot (80 * 1257) 57 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N28 : oddOut 35 28 = oddOutLitP35N28 ∧
    evenOut 35 28 = evenOutLitP35N28 := by
  have h0 := oddGramNodesP35_spec 56
  have h1 := oddGramNodesP35_spec 57
  have h2 := evenGramNodesP35_spec 56
  have h3 := evenGramNodesP35_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N28 : slot 128 (25 * (25 + 1)) (oddOut 35 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 28) = 1 := by
  rw [gramOutP35N28.1, gramOutP35N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `35`, odd sector. -/
def oddOutLitP35N29 : ℕ := precomputed% 10816 0x1fc13cdd08f2c57c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP35) (slot (80 * 1260) 59 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `35`, even sector. -/
def evenOutLitP35N29 : ℕ := precomputed% 6400 0x1c5abff63ac27909
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP35) (slot (80 * 1257) 59 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N29 : oddOut 35 29 = oddOutLitP35N29 ∧
    evenOut 35 29 = evenOutLitP35N29 := by
  have h0 := oddGramNodesP35_spec 58
  have h1 := oddGramNodesP35_spec 59
  have h2 := evenGramNodesP35_spec 58
  have h3 := evenGramNodesP35_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N29 : slot 128 (25 * (25 + 1)) (oddOut 35 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 29) = 1 := by
  rw [gramOutP35N29.1, gramOutP35N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `35`, odd sector. -/
def oddOutLitP35N30 : ℕ := precomputed% 10816 0xede443ffef218caf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP35) (slot (80 * 1260) 61 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `35`, even sector. -/
def evenOutLitP35N30 : ℕ := precomputed% 6400 0x662817ed44c25c3b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP35) (slot (80 * 1257) 61 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N30 : oddOut 35 30 = oddOutLitP35N30 ∧
    evenOut 35 30 = evenOutLitP35N30 := by
  have h0 := oddGramNodesP35_spec 60
  have h1 := oddGramNodesP35_spec 61
  have h2 := evenGramNodesP35_spec 60
  have h3 := evenGramNodesP35_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N30 : slot 128 (25 * (25 + 1)) (oddOut 35 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 30) = 1 := by
  rw [gramOutP35N30.1, gramOutP35N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `35`, odd sector. -/
def oddOutLitP35N31 : ℕ := precomputed% 10816 0x1f03a0e205da34f4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP35) (slot (80 * 1260) 63 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `35`, even sector. -/
def evenOutLitP35N31 : ℕ := precomputed% 6400 0x782e901e149ec64a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP35) (slot (80 * 1257) 63 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N31 : oddOut 35 31 = oddOutLitP35N31 ∧
    evenOut 35 31 = evenOutLitP35N31 := by
  have h0 := oddGramNodesP35_spec 62
  have h1 := oddGramNodesP35_spec 63
  have h2 := evenGramNodesP35_spec 62
  have h3 := evenGramNodesP35_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N31 : slot 128 (25 * (25 + 1)) (oddOut 35 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 31) = 1 := by
  rw [gramOutP35N31.1, gramOutP35N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B7 : ℕ := precomputed% 20800 0x6de2e5a63546c6ac
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 28 : ℤ) * pairsWide 650 oddOutLitP35N28)
      ((gramNodeWeight 35 29 : ℤ) * pairsWide 650 oddOutLitP35N29))
      ((gramNodeWeight 35 30 : ℤ) * pairsWide 650 oddOutLitP35N30))
      ((gramNodeWeight 35 31 : ℤ) * pairsWide 650 oddOutLitP35N31))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B7 : (oddSumLitP35B7 : ℤ) =
    (gramNodeWeight 35 28 : ℤ) * pairsWide 650 (oddOut 35 28) +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 650 (oddOut 35 29) +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 650 (oddOut 35 30) +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 650 (oddOut 35 31) + zBias 256 650 := by
  rw [gramOutP35N28.1, gramOutP35N29.1, gramOutP35N30.1, gramOutP35N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B7 : ℕ := precomputed% 12160 0x6069d64d6d917bf6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 28 : ℤ) * pairsWide 380 evenOutLitP35N28)
      ((gramNodeWeight 35 29 : ℤ) * pairsWide 380 evenOutLitP35N29))
      ((gramNodeWeight 35 30 : ℤ) * pairsWide 380 evenOutLitP35N30))
      ((gramNodeWeight 35 31 : ℤ) * pairsWide 380 evenOutLitP35N31))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B7 : (evenSumLitP35B7 : ℤ) =
    (gramNodeWeight 35 28 : ℤ) * pairsWide 380 (evenOut 35 28) +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 380 (evenOut 35 29) +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 380 (evenOut 35 30) +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 380 (evenOut 35 31) + zBias 256 380 := by
  rw [gramOutP35N28.2, gramOutP35N29.2, gramOutP35N30.2, gramOutP35N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
