/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `4`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `4`, odd sector. -/
def oddOutLitP4N24 : ℕ := precomputed% 10816 0x476d2bb009d40534
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP4) (slot (80 * 1260) 49 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `4`, even sector. -/
def evenOutLitP4N24 : ℕ := precomputed% 6400 0x821c68cf9bc9d608
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP4) (slot (80 * 1257) 49 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N24 : oddOut 4 24 = oddOutLitP4N24 ∧
    evenOut 4 24 = evenOutLitP4N24 := by
  have h0 := oddGramNodesP4_spec 48
  have h1 := oddGramNodesP4_spec 49
  have h2 := evenGramNodesP4_spec 48
  have h3 := evenGramNodesP4_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N24 : slot 128 (25 * (25 + 1)) (oddOut 4 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 24) = 1 := by
  rw [gramOutP4N24.1, gramOutP4N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `4`, odd sector. -/
def oddOutLitP4N25 : ℕ := precomputed% 10816 0xd9ca82ef4b27bcd1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP4) (slot (80 * 1260) 51 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `4`, even sector. -/
def evenOutLitP4N25 : ℕ := precomputed% 6400 0xd015c6114272f86c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP4) (slot (80 * 1257) 51 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N25 : oddOut 4 25 = oddOutLitP4N25 ∧
    evenOut 4 25 = evenOutLitP4N25 := by
  have h0 := oddGramNodesP4_spec 50
  have h1 := oddGramNodesP4_spec 51
  have h2 := evenGramNodesP4_spec 50
  have h3 := evenGramNodesP4_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N25 : slot 128 (25 * (25 + 1)) (oddOut 4 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 25) = 1 := by
  rw [gramOutP4N25.1, gramOutP4N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `4`, odd sector. -/
def oddOutLitP4N26 : ℕ := precomputed% 10816 0x41fcd354e96e3ff8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP4) (slot (80 * 1260) 53 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `4`, even sector. -/
def evenOutLitP4N26 : ℕ := precomputed% 6400 0x2dac32f850f1de9f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP4) (slot (80 * 1257) 53 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N26 : oddOut 4 26 = oddOutLitP4N26 ∧
    evenOut 4 26 = evenOutLitP4N26 := by
  have h0 := oddGramNodesP4_spec 52
  have h1 := oddGramNodesP4_spec 53
  have h2 := evenGramNodesP4_spec 52
  have h3 := evenGramNodesP4_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N26 : slot 128 (25 * (25 + 1)) (oddOut 4 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 26) = 1 := by
  rw [gramOutP4N26.1, gramOutP4N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `4`, odd sector. -/
def oddOutLitP4N27 : ℕ := precomputed% 10816 0x0275f8f93025aa2e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP4) (slot (80 * 1260) 55 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `4`, even sector. -/
def evenOutLitP4N27 : ℕ := precomputed% 6400 0x50f093773057db4d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP4) (slot (80 * 1257) 55 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N27 : oddOut 4 27 = oddOutLitP4N27 ∧
    evenOut 4 27 = evenOutLitP4N27 := by
  have h0 := oddGramNodesP4_spec 54
  have h1 := oddGramNodesP4_spec 55
  have h2 := evenGramNodesP4_spec 54
  have h3 := evenGramNodesP4_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N27 : slot 128 (25 * (25 + 1)) (oddOut 4 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 27) = 1 := by
  rw [gramOutP4N27.1, gramOutP4N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `4`, odd sector, plus the
bias. -/
def oddSumLitP4B6 : ℕ := precomputed% 20800 0x2f98af937eb6e783
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 24 : ℤ) * pairsWide 650 oddOutLitP4N24)
      ((gramNodeWeight 4 25 : ℤ) * pairsWide 650 oddOutLitP4N25))
      ((gramNodeWeight 4 26 : ℤ) * pairsWide 650 oddOutLitP4N26))
      ((gramNodeWeight 4 27 : ℤ) * pairsWide 650 oddOutLitP4N27))
    (zBias 256 650)))

/-- On panel `4`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP4B6 : (oddSumLitP4B6 : ℤ) =
    (gramNodeWeight 4 24 : ℤ) * pairsWide 650 (oddOut 4 24) +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 650 (oddOut 4 25) +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 650 (oddOut 4 26) +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 650 (oddOut 4 27) + zBias 256 650 := by
  rw [gramOutP4N24.1, gramOutP4N25.1, gramOutP4N26.1, gramOutP4N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `4`, even sector, plus the
bias. -/
def evenSumLitP4B6 : ℕ := precomputed% 12160 0xa4bd54eacc57c3a0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 24 : ℤ) * pairsWide 380 evenOutLitP4N24)
      ((gramNodeWeight 4 25 : ℤ) * pairsWide 380 evenOutLitP4N25))
      ((gramNodeWeight 4 26 : ℤ) * pairsWide 380 evenOutLitP4N26))
      ((gramNodeWeight 4 27 : ℤ) * pairsWide 380 evenOutLitP4N27))
    (zBias 256 380)))

/-- On panel `4`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP4B6 : (evenSumLitP4B6 : ℤ) =
    (gramNodeWeight 4 24 : ℤ) * pairsWide 380 (evenOut 4 24) +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 380 (evenOut 4 25) +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 380 (evenOut 4 26) +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 380 (evenOut 4 27) + zBias 256 380 := by
  rw [gramOutP4N24.2, gramOutP4N25.2, gramOutP4N26.2, gramOutP4N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `4`, odd sector. -/
def oddOutLitP4N28 : ℕ := precomputed% 10816 0x8ccff2e2d0111fca
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP4) (slot (80 * 1260) 57 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `4`, even sector. -/
def evenOutLitP4N28 : ℕ := precomputed% 6400 0x2d918e7dd08e2fbf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP4) (slot (80 * 1257) 57 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N28 : oddOut 4 28 = oddOutLitP4N28 ∧
    evenOut 4 28 = evenOutLitP4N28 := by
  have h0 := oddGramNodesP4_spec 56
  have h1 := oddGramNodesP4_spec 57
  have h2 := evenGramNodesP4_spec 56
  have h3 := evenGramNodesP4_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N28 : slot 128 (25 * (25 + 1)) (oddOut 4 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 28) = 1 := by
  rw [gramOutP4N28.1, gramOutP4N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `4`, odd sector. -/
def oddOutLitP4N29 : ℕ := precomputed% 10816 0x9235ea094fb8d67f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP4) (slot (80 * 1260) 59 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `4`, even sector. -/
def evenOutLitP4N29 : ℕ := precomputed% 6400 0xc1196f20a15b16db
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP4) (slot (80 * 1257) 59 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N29 : oddOut 4 29 = oddOutLitP4N29 ∧
    evenOut 4 29 = evenOutLitP4N29 := by
  have h0 := oddGramNodesP4_spec 58
  have h1 := oddGramNodesP4_spec 59
  have h2 := evenGramNodesP4_spec 58
  have h3 := evenGramNodesP4_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N29 : slot 128 (25 * (25 + 1)) (oddOut 4 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 29) = 1 := by
  rw [gramOutP4N29.1, gramOutP4N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `4`, odd sector. -/
def oddOutLitP4N30 : ℕ := precomputed% 10816 0xb08b321d17e570f8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP4) (slot (80 * 1260) 61 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `4`, even sector. -/
def evenOutLitP4N30 : ℕ := precomputed% 6400 0xa78a9bed2918320a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP4) (slot (80 * 1257) 61 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N30 : oddOut 4 30 = oddOutLitP4N30 ∧
    evenOut 4 30 = evenOutLitP4N30 := by
  have h0 := oddGramNodesP4_spec 60
  have h1 := oddGramNodesP4_spec 61
  have h2 := evenGramNodesP4_spec 60
  have h3 := evenGramNodesP4_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N30 : slot 128 (25 * (25 + 1)) (oddOut 4 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 30) = 1 := by
  rw [gramOutP4N30.1, gramOutP4N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `4`, odd sector. -/
def oddOutLitP4N31 : ℕ := precomputed% 10816 0xc09a3ff01b837065
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP4) (slot (80 * 1260) 63 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `4`, even sector. -/
def evenOutLitP4N31 : ℕ := precomputed% 6400 0xa396bc1164a9fff4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP4) (slot (80 * 1257) 63 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N31 : oddOut 4 31 = oddOutLitP4N31 ∧
    evenOut 4 31 = evenOutLitP4N31 := by
  have h0 := oddGramNodesP4_spec 62
  have h1 := oddGramNodesP4_spec 63
  have h2 := evenGramNodesP4_spec 62
  have h3 := evenGramNodesP4_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N31 : slot 128 (25 * (25 + 1)) (oddOut 4 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 31) = 1 := by
  rw [gramOutP4N31.1, gramOutP4N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `4`, odd sector, plus the
bias. -/
def oddSumLitP4B7 : ℕ := precomputed% 20800 0xa39c38449d5dd8d2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 28 : ℤ) * pairsWide 650 oddOutLitP4N28)
      ((gramNodeWeight 4 29 : ℤ) * pairsWide 650 oddOutLitP4N29))
      ((gramNodeWeight 4 30 : ℤ) * pairsWide 650 oddOutLitP4N30))
      ((gramNodeWeight 4 31 : ℤ) * pairsWide 650 oddOutLitP4N31))
    (zBias 256 650)))

/-- On panel `4`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP4B7 : (oddSumLitP4B7 : ℤ) =
    (gramNodeWeight 4 28 : ℤ) * pairsWide 650 (oddOut 4 28) +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 650 (oddOut 4 29) +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 650 (oddOut 4 30) +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 650 (oddOut 4 31) + zBias 256 650 := by
  rw [gramOutP4N28.1, gramOutP4N29.1, gramOutP4N30.1, gramOutP4N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `4`, even sector, plus the
bias. -/
def evenSumLitP4B7 : ℕ := precomputed% 12160 0xdaad516ba20cc82c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 28 : ℤ) * pairsWide 380 evenOutLitP4N28)
      ((gramNodeWeight 4 29 : ℤ) * pairsWide 380 evenOutLitP4N29))
      ((gramNodeWeight 4 30 : ℤ) * pairsWide 380 evenOutLitP4N30))
      ((gramNodeWeight 4 31 : ℤ) * pairsWide 380 evenOutLitP4N31))
    (zBias 256 380)))

/-- On panel `4`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP4B7 : (evenSumLitP4B7 : ℤ) =
    (gramNodeWeight 4 28 : ℤ) * pairsWide 380 (evenOut 4 28) +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 380 (evenOut 4 29) +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 380 (evenOut 4 30) +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 380 (evenOut 4 31) + zBias 256 380 := by
  rw [gramOutP4N28.2, gramOutP4N29.2, gramOutP4N30.2, gramOutP4N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
