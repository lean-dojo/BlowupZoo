/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `10`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `10`, odd sector. -/
def oddOutLitP10N24 : ℕ := precomputed% 10816 0x09f4f1513954c1f7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP10) (slot (80 * 1260) 49 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `10`, even sector. -/
def evenOutLitP10N24 : ℕ := precomputed% 6400 0xa8e5548a6592dec2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP10) (slot (80 * 1257) 49 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N24 : oddOut 10 24 = oddOutLitP10N24 ∧
    evenOut 10 24 = evenOutLitP10N24 := by
  have h0 := oddGramNodesP10_spec 48
  have h1 := oddGramNodesP10_spec 49
  have h2 := evenGramNodesP10_spec 48
  have h3 := evenGramNodesP10_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N24 : slot 128 (25 * (25 + 1)) (oddOut 10 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 24) = 1 := by
  rw [gramOutP10N24.1, gramOutP10N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `10`, odd sector. -/
def oddOutLitP10N25 : ℕ := precomputed% 10816 0x9baf2c6904ac6469
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP10) (slot (80 * 1260) 51 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `10`, even sector. -/
def evenOutLitP10N25 : ℕ := precomputed% 6400 0xa1be831235f4c5f7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP10) (slot (80 * 1257) 51 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N25 : oddOut 10 25 = oddOutLitP10N25 ∧
    evenOut 10 25 = evenOutLitP10N25 := by
  have h0 := oddGramNodesP10_spec 50
  have h1 := oddGramNodesP10_spec 51
  have h2 := evenGramNodesP10_spec 50
  have h3 := evenGramNodesP10_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N25 : slot 128 (25 * (25 + 1)) (oddOut 10 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 25) = 1 := by
  rw [gramOutP10N25.1, gramOutP10N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `10`, odd sector. -/
def oddOutLitP10N26 : ℕ := precomputed% 10816 0x5a0ec756a7d351e7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP10) (slot (80 * 1260) 53 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `10`, even sector. -/
def evenOutLitP10N26 : ℕ := precomputed% 6400 0x59f29f942a5c4258
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP10) (slot (80 * 1257) 53 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N26 : oddOut 10 26 = oddOutLitP10N26 ∧
    evenOut 10 26 = evenOutLitP10N26 := by
  have h0 := oddGramNodesP10_spec 52
  have h1 := oddGramNodesP10_spec 53
  have h2 := evenGramNodesP10_spec 52
  have h3 := evenGramNodesP10_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N26 : slot 128 (25 * (25 + 1)) (oddOut 10 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 26) = 1 := by
  rw [gramOutP10N26.1, gramOutP10N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `10`, odd sector. -/
def oddOutLitP10N27 : ℕ := precomputed% 10816 0xdd12d7bd2be2e6c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP10) (slot (80 * 1260) 55 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `10`, even sector. -/
def evenOutLitP10N27 : ℕ := precomputed% 6400 0x20cce07aabef9b93
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP10) (slot (80 * 1257) 55 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N27 : oddOut 10 27 = oddOutLitP10N27 ∧
    evenOut 10 27 = evenOutLitP10N27 := by
  have h0 := oddGramNodesP10_spec 54
  have h1 := oddGramNodesP10_spec 55
  have h2 := evenGramNodesP10_spec 54
  have h3 := evenGramNodesP10_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N27 : slot 128 (25 * (25 + 1)) (oddOut 10 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 27) = 1 := by
  rw [gramOutP10N27.1, gramOutP10N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B6 : ℕ := precomputed% 20800 0x2349534e970e4dd8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 24 : ℤ) * pairsWide 650 oddOutLitP10N24)
      ((gramNodeWeight 10 25 : ℤ) * pairsWide 650 oddOutLitP10N25))
      ((gramNodeWeight 10 26 : ℤ) * pairsWide 650 oddOutLitP10N26))
      ((gramNodeWeight 10 27 : ℤ) * pairsWide 650 oddOutLitP10N27))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B6 : (oddSumLitP10B6 : ℤ) =
    (gramNodeWeight 10 24 : ℤ) * pairsWide 650 (oddOut 10 24) +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 650 (oddOut 10 25) +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 650 (oddOut 10 26) +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 650 (oddOut 10 27) + zBias 256 650 := by
  rw [gramOutP10N24.1, gramOutP10N25.1, gramOutP10N26.1, gramOutP10N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B6 : ℕ := precomputed% 12160 0x536770464fe986ed
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 24 : ℤ) * pairsWide 380 evenOutLitP10N24)
      ((gramNodeWeight 10 25 : ℤ) * pairsWide 380 evenOutLitP10N25))
      ((gramNodeWeight 10 26 : ℤ) * pairsWide 380 evenOutLitP10N26))
      ((gramNodeWeight 10 27 : ℤ) * pairsWide 380 evenOutLitP10N27))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B6 : (evenSumLitP10B6 : ℤ) =
    (gramNodeWeight 10 24 : ℤ) * pairsWide 380 (evenOut 10 24) +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 380 (evenOut 10 25) +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 380 (evenOut 10 26) +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 380 (evenOut 10 27) + zBias 256 380 := by
  rw [gramOutP10N24.2, gramOutP10N25.2, gramOutP10N26.2, gramOutP10N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `10`, odd sector. -/
def oddOutLitP10N28 : ℕ := precomputed% 10816 0xf45e97ec041c5b6f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP10) (slot (80 * 1260) 57 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `10`, even sector. -/
def evenOutLitP10N28 : ℕ := precomputed% 6400 0x53b2a8a254ca6660
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP10) (slot (80 * 1257) 57 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N28 : oddOut 10 28 = oddOutLitP10N28 ∧
    evenOut 10 28 = evenOutLitP10N28 := by
  have h0 := oddGramNodesP10_spec 56
  have h1 := oddGramNodesP10_spec 57
  have h2 := evenGramNodesP10_spec 56
  have h3 := evenGramNodesP10_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N28 : slot 128 (25 * (25 + 1)) (oddOut 10 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 28) = 1 := by
  rw [gramOutP10N28.1, gramOutP10N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `10`, odd sector. -/
def oddOutLitP10N29 : ℕ := precomputed% 10816 0xb4a22c0e1f0edb8b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP10) (slot (80 * 1260) 59 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `10`, even sector. -/
def evenOutLitP10N29 : ℕ := precomputed% 6400 0x6e4e7069264f8059
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP10) (slot (80 * 1257) 59 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N29 : oddOut 10 29 = oddOutLitP10N29 ∧
    evenOut 10 29 = evenOutLitP10N29 := by
  have h0 := oddGramNodesP10_spec 58
  have h1 := oddGramNodesP10_spec 59
  have h2 := evenGramNodesP10_spec 58
  have h3 := evenGramNodesP10_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N29 : slot 128 (25 * (25 + 1)) (oddOut 10 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 29) = 1 := by
  rw [gramOutP10N29.1, gramOutP10N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `10`, odd sector. -/
def oddOutLitP10N30 : ℕ := precomputed% 10816 0x34bea8942a1dbec2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP10) (slot (80 * 1260) 61 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `10`, even sector. -/
def evenOutLitP10N30 : ℕ := precomputed% 6400 0x2e619f701c825c1c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP10) (slot (80 * 1257) 61 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N30 : oddOut 10 30 = oddOutLitP10N30 ∧
    evenOut 10 30 = evenOutLitP10N30 := by
  have h0 := oddGramNodesP10_spec 60
  have h1 := oddGramNodesP10_spec 61
  have h2 := evenGramNodesP10_spec 60
  have h3 := evenGramNodesP10_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N30 : slot 128 (25 * (25 + 1)) (oddOut 10 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 30) = 1 := by
  rw [gramOutP10N30.1, gramOutP10N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `10`, odd sector. -/
def oddOutLitP10N31 : ℕ := precomputed% 10816 0xb35c1a7314c5e781
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP10) (slot (80 * 1260) 63 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `10`, even sector. -/
def evenOutLitP10N31 : ℕ := precomputed% 6400 0xe1bb57ca6635afcf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP10) (slot (80 * 1257) 63 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N31 : oddOut 10 31 = oddOutLitP10N31 ∧
    evenOut 10 31 = evenOutLitP10N31 := by
  have h0 := oddGramNodesP10_spec 62
  have h1 := oddGramNodesP10_spec 63
  have h2 := evenGramNodesP10_spec 62
  have h3 := evenGramNodesP10_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N31 : slot 128 (25 * (25 + 1)) (oddOut 10 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 31) = 1 := by
  rw [gramOutP10N31.1, gramOutP10N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B7 : ℕ := precomputed% 20800 0xe940cbdf76458e8c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 28 : ℤ) * pairsWide 650 oddOutLitP10N28)
      ((gramNodeWeight 10 29 : ℤ) * pairsWide 650 oddOutLitP10N29))
      ((gramNodeWeight 10 30 : ℤ) * pairsWide 650 oddOutLitP10N30))
      ((gramNodeWeight 10 31 : ℤ) * pairsWide 650 oddOutLitP10N31))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B7 : (oddSumLitP10B7 : ℤ) =
    (gramNodeWeight 10 28 : ℤ) * pairsWide 650 (oddOut 10 28) +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 650 (oddOut 10 29) +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 650 (oddOut 10 30) +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 650 (oddOut 10 31) + zBias 256 650 := by
  rw [gramOutP10N28.1, gramOutP10N29.1, gramOutP10N30.1, gramOutP10N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B7 : ℕ := precomputed% 12160 0x0dd81084684256a7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 28 : ℤ) * pairsWide 380 evenOutLitP10N28)
      ((gramNodeWeight 10 29 : ℤ) * pairsWide 380 evenOutLitP10N29))
      ((gramNodeWeight 10 30 : ℤ) * pairsWide 380 evenOutLitP10N30))
      ((gramNodeWeight 10 31 : ℤ) * pairsWide 380 evenOutLitP10N31))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B7 : (evenSumLitP10B7 : ℤ) =
    (gramNodeWeight 10 28 : ℤ) * pairsWide 380 (evenOut 10 28) +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 380 (evenOut 10 29) +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 380 (evenOut 10 30) +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 380 (evenOut 10 31) + zBias 256 380 := by
  rw [gramOutP10N28.2, gramOutP10N29.2, gramOutP10N30.2, gramOutP10N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
