/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `13`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `13`, odd sector. -/
def oddOutLitP13N24 : ℕ := precomputed% 10816 0x0477d35f8e1fed2d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP13) (slot (80 * 1260) 49 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `13`, even sector. -/
def evenOutLitP13N24 : ℕ := precomputed% 6400 0x1bcb3a86512469fd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP13) (slot (80 * 1257) 49 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N24 : oddOut 13 24 = oddOutLitP13N24 ∧
    evenOut 13 24 = evenOutLitP13N24 := by
  have h0 := oddGramNodesP13_spec 48
  have h1 := oddGramNodesP13_spec 49
  have h2 := evenGramNodesP13_spec 48
  have h3 := evenGramNodesP13_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N24 : slot 128 (25 * (25 + 1)) (oddOut 13 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 24) = 1 := by
  rw [gramOutP13N24.1, gramOutP13N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `13`, odd sector. -/
def oddOutLitP13N25 : ℕ := precomputed% 10816 0x4384fcfe0857c59b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP13) (slot (80 * 1260) 51 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `13`, even sector. -/
def evenOutLitP13N25 : ℕ := precomputed% 6400 0xfb3b532eca26caef
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP13) (slot (80 * 1257) 51 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N25 : oddOut 13 25 = oddOutLitP13N25 ∧
    evenOut 13 25 = evenOutLitP13N25 := by
  have h0 := oddGramNodesP13_spec 50
  have h1 := oddGramNodesP13_spec 51
  have h2 := evenGramNodesP13_spec 50
  have h3 := evenGramNodesP13_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N25 : slot 128 (25 * (25 + 1)) (oddOut 13 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 25) = 1 := by
  rw [gramOutP13N25.1, gramOutP13N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `13`, odd sector. -/
def oddOutLitP13N26 : ℕ := precomputed% 10816 0xee49140d264b03ef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP13) (slot (80 * 1260) 53 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `13`, even sector. -/
def evenOutLitP13N26 : ℕ := precomputed% 6400 0x5e22856823b05e49
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP13) (slot (80 * 1257) 53 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N26 : oddOut 13 26 = oddOutLitP13N26 ∧
    evenOut 13 26 = evenOutLitP13N26 := by
  have h0 := oddGramNodesP13_spec 52
  have h1 := oddGramNodesP13_spec 53
  have h2 := evenGramNodesP13_spec 52
  have h3 := evenGramNodesP13_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N26 : slot 128 (25 * (25 + 1)) (oddOut 13 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 26) = 1 := by
  rw [gramOutP13N26.1, gramOutP13N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `13`, odd sector. -/
def oddOutLitP13N27 : ℕ := precomputed% 10816 0x4a5f620b0e6a6f5f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP13) (slot (80 * 1260) 55 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `13`, even sector. -/
def evenOutLitP13N27 : ℕ := precomputed% 6400 0xcc61fbf6288fbc47
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP13) (slot (80 * 1257) 55 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N27 : oddOut 13 27 = oddOutLitP13N27 ∧
    evenOut 13 27 = evenOutLitP13N27 := by
  have h0 := oddGramNodesP13_spec 54
  have h1 := oddGramNodesP13_spec 55
  have h2 := evenGramNodesP13_spec 54
  have h3 := evenGramNodesP13_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N27 : slot 128 (25 * (25 + 1)) (oddOut 13 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 27) = 1 := by
  rw [gramOutP13N27.1, gramOutP13N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `13`, odd sector, plus the
bias. -/
def oddSumLitP13B6 : ℕ := precomputed% 20800 0x8eaf025395dfe09a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 24 : ℤ) * pairsWide 650 oddOutLitP13N24)
      ((gramNodeWeight 13 25 : ℤ) * pairsWide 650 oddOutLitP13N25))
      ((gramNodeWeight 13 26 : ℤ) * pairsWide 650 oddOutLitP13N26))
      ((gramNodeWeight 13 27 : ℤ) * pairsWide 650 oddOutLitP13N27))
    (zBias 256 650)))

/-- On panel `13`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP13B6 : (oddSumLitP13B6 : ℤ) =
    (gramNodeWeight 13 24 : ℤ) * pairsWide 650 (oddOut 13 24) +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 650 (oddOut 13 25) +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 650 (oddOut 13 26) +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 650 (oddOut 13 27) + zBias 256 650 := by
  rw [gramOutP13N24.1, gramOutP13N25.1, gramOutP13N26.1, gramOutP13N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `13`, even sector, plus the
bias. -/
def evenSumLitP13B6 : ℕ := precomputed% 12160 0x89cf23e46864ec33
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 24 : ℤ) * pairsWide 380 evenOutLitP13N24)
      ((gramNodeWeight 13 25 : ℤ) * pairsWide 380 evenOutLitP13N25))
      ((gramNodeWeight 13 26 : ℤ) * pairsWide 380 evenOutLitP13N26))
      ((gramNodeWeight 13 27 : ℤ) * pairsWide 380 evenOutLitP13N27))
    (zBias 256 380)))

/-- On panel `13`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP13B6 : (evenSumLitP13B6 : ℤ) =
    (gramNodeWeight 13 24 : ℤ) * pairsWide 380 (evenOut 13 24) +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 380 (evenOut 13 25) +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 380 (evenOut 13 26) +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 380 (evenOut 13 27) + zBias 256 380 := by
  rw [gramOutP13N24.2, gramOutP13N25.2, gramOutP13N26.2, gramOutP13N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `13`, odd sector. -/
def oddOutLitP13N28 : ℕ := precomputed% 10816 0x050007af43d12f98
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP13) (slot (80 * 1260) 57 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `13`, even sector. -/
def evenOutLitP13N28 : ℕ := precomputed% 6400 0x269ea9b0cf373985
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP13) (slot (80 * 1257) 57 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N28 : oddOut 13 28 = oddOutLitP13N28 ∧
    evenOut 13 28 = evenOutLitP13N28 := by
  have h0 := oddGramNodesP13_spec 56
  have h1 := oddGramNodesP13_spec 57
  have h2 := evenGramNodesP13_spec 56
  have h3 := evenGramNodesP13_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N28 : slot 128 (25 * (25 + 1)) (oddOut 13 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 28) = 1 := by
  rw [gramOutP13N28.1, gramOutP13N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `13`, odd sector. -/
def oddOutLitP13N29 : ℕ := precomputed% 10816 0xa1abbd4d34c35836
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP13) (slot (80 * 1260) 59 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `13`, even sector. -/
def evenOutLitP13N29 : ℕ := precomputed% 6400 0x231e3a20d63ac222
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP13) (slot (80 * 1257) 59 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N29 : oddOut 13 29 = oddOutLitP13N29 ∧
    evenOut 13 29 = evenOutLitP13N29 := by
  have h0 := oddGramNodesP13_spec 58
  have h1 := oddGramNodesP13_spec 59
  have h2 := evenGramNodesP13_spec 58
  have h3 := evenGramNodesP13_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N29 : slot 128 (25 * (25 + 1)) (oddOut 13 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 29) = 1 := by
  rw [gramOutP13N29.1, gramOutP13N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `13`, odd sector. -/
def oddOutLitP13N30 : ℕ := precomputed% 10816 0xba2f536f858d3fea
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP13) (slot (80 * 1260) 61 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `13`, even sector. -/
def evenOutLitP13N30 : ℕ := precomputed% 6400 0xd9f2aead71e03166
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP13) (slot (80 * 1257) 61 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N30 : oddOut 13 30 = oddOutLitP13N30 ∧
    evenOut 13 30 = evenOutLitP13N30 := by
  have h0 := oddGramNodesP13_spec 60
  have h1 := oddGramNodesP13_spec 61
  have h2 := evenGramNodesP13_spec 60
  have h3 := evenGramNodesP13_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N30 : slot 128 (25 * (25 + 1)) (oddOut 13 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 30) = 1 := by
  rw [gramOutP13N30.1, gramOutP13N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `13`, odd sector. -/
def oddOutLitP13N31 : ℕ := precomputed% 10816 0x44fbe4bfcfec9650
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP13) (slot (80 * 1260) 63 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `13`, even sector. -/
def evenOutLitP13N31 : ℕ := precomputed% 6400 0xac074debd0a0571b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP13) (slot (80 * 1257) 63 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N31 : oddOut 13 31 = oddOutLitP13N31 ∧
    evenOut 13 31 = evenOutLitP13N31 := by
  have h0 := oddGramNodesP13_spec 62
  have h1 := oddGramNodesP13_spec 63
  have h2 := evenGramNodesP13_spec 62
  have h3 := evenGramNodesP13_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N31 : slot 128 (25 * (25 + 1)) (oddOut 13 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 31) = 1 := by
  rw [gramOutP13N31.1, gramOutP13N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `13`, odd sector, plus the
bias. -/
def oddSumLitP13B7 : ℕ := precomputed% 20800 0x439ec73f63bb5949
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 28 : ℤ) * pairsWide 650 oddOutLitP13N28)
      ((gramNodeWeight 13 29 : ℤ) * pairsWide 650 oddOutLitP13N29))
      ((gramNodeWeight 13 30 : ℤ) * pairsWide 650 oddOutLitP13N30))
      ((gramNodeWeight 13 31 : ℤ) * pairsWide 650 oddOutLitP13N31))
    (zBias 256 650)))

/-- On panel `13`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP13B7 : (oddSumLitP13B7 : ℤ) =
    (gramNodeWeight 13 28 : ℤ) * pairsWide 650 (oddOut 13 28) +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 650 (oddOut 13 29) +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 650 (oddOut 13 30) +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 650 (oddOut 13 31) + zBias 256 650 := by
  rw [gramOutP13N28.1, gramOutP13N29.1, gramOutP13N30.1, gramOutP13N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `13`, even sector, plus the
bias. -/
def evenSumLitP13B7 : ℕ := precomputed% 12160 0xbc68f1c045ac6054
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 28 : ℤ) * pairsWide 380 evenOutLitP13N28)
      ((gramNodeWeight 13 29 : ℤ) * pairsWide 380 evenOutLitP13N29))
      ((gramNodeWeight 13 30 : ℤ) * pairsWide 380 evenOutLitP13N30))
      ((gramNodeWeight 13 31 : ℤ) * pairsWide 380 evenOutLitP13N31))
    (zBias 256 380)))

/-- On panel `13`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP13B7 : (evenSumLitP13B7 : ℤ) =
    (gramNodeWeight 13 28 : ℤ) * pairsWide 380 (evenOut 13 28) +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 380 (evenOut 13 29) +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 380 (evenOut 13 30) +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 380 (evenOut 13 31) + zBias 256 380 := by
  rw [gramOutP13N28.2, gramOutP13N29.2, gramOutP13N30.2, gramOutP13N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
