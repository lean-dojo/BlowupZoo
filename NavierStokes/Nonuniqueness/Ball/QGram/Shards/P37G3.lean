/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `37`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `37`, odd sector. -/
def oddOutLitP37N24 : ℕ := precomputed% 10816 0x4a256fce3b766eed
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP37) (slot (80 * 1260) 49 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `37`, even sector. -/
def evenOutLitP37N24 : ℕ := precomputed% 6400 0x74e2bc0dacecde0c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP37) (slot (80 * 1257) 49 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N24 : oddOut 37 24 = oddOutLitP37N24 ∧
    evenOut 37 24 = evenOutLitP37N24 := by
  have h0 := oddGramNodesP37_spec 48
  have h1 := oddGramNodesP37_spec 49
  have h2 := evenGramNodesP37_spec 48
  have h3 := evenGramNodesP37_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N24 : slot 128 (25 * (25 + 1)) (oddOut 37 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 24) = 1 := by
  rw [gramOutP37N24.1, gramOutP37N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `37`, odd sector. -/
def oddOutLitP37N25 : ℕ := precomputed% 10816 0x9dfb9ee06bbf0eb3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP37) (slot (80 * 1260) 51 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `37`, even sector. -/
def evenOutLitP37N25 : ℕ := precomputed% 6400 0x8f5985db515361b2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP37) (slot (80 * 1257) 51 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N25 : oddOut 37 25 = oddOutLitP37N25 ∧
    evenOut 37 25 = evenOutLitP37N25 := by
  have h0 := oddGramNodesP37_spec 50
  have h1 := oddGramNodesP37_spec 51
  have h2 := evenGramNodesP37_spec 50
  have h3 := evenGramNodesP37_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N25 : slot 128 (25 * (25 + 1)) (oddOut 37 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 25) = 1 := by
  rw [gramOutP37N25.1, gramOutP37N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `37`, odd sector. -/
def oddOutLitP37N26 : ℕ := precomputed% 10816 0x752229ee4176d060
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP37) (slot (80 * 1260) 53 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `37`, even sector. -/
def evenOutLitP37N26 : ℕ := precomputed% 6400 0x92f12774eab9e175
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP37) (slot (80 * 1257) 53 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N26 : oddOut 37 26 = oddOutLitP37N26 ∧
    evenOut 37 26 = evenOutLitP37N26 := by
  have h0 := oddGramNodesP37_spec 52
  have h1 := oddGramNodesP37_spec 53
  have h2 := evenGramNodesP37_spec 52
  have h3 := evenGramNodesP37_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N26 : slot 128 (25 * (25 + 1)) (oddOut 37 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 26) = 1 := by
  rw [gramOutP37N26.1, gramOutP37N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `37`, odd sector. -/
def oddOutLitP37N27 : ℕ := precomputed% 10816 0xa06b63f892e88900
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP37) (slot (80 * 1260) 55 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `37`, even sector. -/
def evenOutLitP37N27 : ℕ := precomputed% 6400 0x18bc815265422e7d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP37) (slot (80 * 1257) 55 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N27 : oddOut 37 27 = oddOutLitP37N27 ∧
    evenOut 37 27 = evenOutLitP37N27 := by
  have h0 := oddGramNodesP37_spec 54
  have h1 := oddGramNodesP37_spec 55
  have h2 := evenGramNodesP37_spec 54
  have h3 := evenGramNodesP37_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N27 : slot 128 (25 * (25 + 1)) (oddOut 37 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 27) = 1 := by
  rw [gramOutP37N27.1, gramOutP37N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B6 : ℕ := precomputed% 20800 0xbbf1152662515304
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 24 : ℤ) * pairsWide 650 oddOutLitP37N24)
      ((gramNodeWeight 37 25 : ℤ) * pairsWide 650 oddOutLitP37N25))
      ((gramNodeWeight 37 26 : ℤ) * pairsWide 650 oddOutLitP37N26))
      ((gramNodeWeight 37 27 : ℤ) * pairsWide 650 oddOutLitP37N27))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B6 : (oddSumLitP37B6 : ℤ) =
    (gramNodeWeight 37 24 : ℤ) * pairsWide 650 (oddOut 37 24) +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 650 (oddOut 37 25) +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 650 (oddOut 37 26) +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 650 (oddOut 37 27) + zBias 256 650 := by
  rw [gramOutP37N24.1, gramOutP37N25.1, gramOutP37N26.1, gramOutP37N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B6 : ℕ := precomputed% 12160 0x54971ec558f3f304
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 24 : ℤ) * pairsWide 380 evenOutLitP37N24)
      ((gramNodeWeight 37 25 : ℤ) * pairsWide 380 evenOutLitP37N25))
      ((gramNodeWeight 37 26 : ℤ) * pairsWide 380 evenOutLitP37N26))
      ((gramNodeWeight 37 27 : ℤ) * pairsWide 380 evenOutLitP37N27))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B6 : (evenSumLitP37B6 : ℤ) =
    (gramNodeWeight 37 24 : ℤ) * pairsWide 380 (evenOut 37 24) +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 380 (evenOut 37 25) +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 380 (evenOut 37 26) +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 380 (evenOut 37 27) + zBias 256 380 := by
  rw [gramOutP37N24.2, gramOutP37N25.2, gramOutP37N26.2, gramOutP37N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `37`, odd sector. -/
def oddOutLitP37N28 : ℕ := precomputed% 10816 0x5566c84b05e515e7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP37) (slot (80 * 1260) 57 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `37`, even sector. -/
def evenOutLitP37N28 : ℕ := precomputed% 6400 0xae8de18f526420b1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP37) (slot (80 * 1257) 57 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N28 : oddOut 37 28 = oddOutLitP37N28 ∧
    evenOut 37 28 = evenOutLitP37N28 := by
  have h0 := oddGramNodesP37_spec 56
  have h1 := oddGramNodesP37_spec 57
  have h2 := evenGramNodesP37_spec 56
  have h3 := evenGramNodesP37_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N28 : slot 128 (25 * (25 + 1)) (oddOut 37 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 28) = 1 := by
  rw [gramOutP37N28.1, gramOutP37N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `37`, odd sector. -/
def oddOutLitP37N29 : ℕ := precomputed% 10816 0x8e30a5f79010dc9e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP37) (slot (80 * 1260) 59 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `37`, even sector. -/
def evenOutLitP37N29 : ℕ := precomputed% 6400 0x9161578265f159a7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP37) (slot (80 * 1257) 59 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N29 : oddOut 37 29 = oddOutLitP37N29 ∧
    evenOut 37 29 = evenOutLitP37N29 := by
  have h0 := oddGramNodesP37_spec 58
  have h1 := oddGramNodesP37_spec 59
  have h2 := evenGramNodesP37_spec 58
  have h3 := evenGramNodesP37_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N29 : slot 128 (25 * (25 + 1)) (oddOut 37 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 29) = 1 := by
  rw [gramOutP37N29.1, gramOutP37N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `37`, odd sector. -/
def oddOutLitP37N30 : ℕ := precomputed% 10816 0x2d925e103138b22e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP37) (slot (80 * 1260) 61 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `37`, even sector. -/
def evenOutLitP37N30 : ℕ := precomputed% 6400 0xca17f62b80fc85cc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP37) (slot (80 * 1257) 61 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N30 : oddOut 37 30 = oddOutLitP37N30 ∧
    evenOut 37 30 = evenOutLitP37N30 := by
  have h0 := oddGramNodesP37_spec 60
  have h1 := oddGramNodesP37_spec 61
  have h2 := evenGramNodesP37_spec 60
  have h3 := evenGramNodesP37_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N30 : slot 128 (25 * (25 + 1)) (oddOut 37 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 30) = 1 := by
  rw [gramOutP37N30.1, gramOutP37N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `37`, odd sector. -/
def oddOutLitP37N31 : ℕ := precomputed% 10816 0x90c1a77c6de75289
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP37) (slot (80 * 1260) 63 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `37`, even sector. -/
def evenOutLitP37N31 : ℕ := precomputed% 6400 0xba405db77abf2d92
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP37) (slot (80 * 1257) 63 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N31 : oddOut 37 31 = oddOutLitP37N31 ∧
    evenOut 37 31 = evenOutLitP37N31 := by
  have h0 := oddGramNodesP37_spec 62
  have h1 := oddGramNodesP37_spec 63
  have h2 := evenGramNodesP37_spec 62
  have h3 := evenGramNodesP37_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N31 : slot 128 (25 * (25 + 1)) (oddOut 37 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 31) = 1 := by
  rw [gramOutP37N31.1, gramOutP37N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B7 : ℕ := precomputed% 20800 0xca9af504033ff4fd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 28 : ℤ) * pairsWide 650 oddOutLitP37N28)
      ((gramNodeWeight 37 29 : ℤ) * pairsWide 650 oddOutLitP37N29))
      ((gramNodeWeight 37 30 : ℤ) * pairsWide 650 oddOutLitP37N30))
      ((gramNodeWeight 37 31 : ℤ) * pairsWide 650 oddOutLitP37N31))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B7 : (oddSumLitP37B7 : ℤ) =
    (gramNodeWeight 37 28 : ℤ) * pairsWide 650 (oddOut 37 28) +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 650 (oddOut 37 29) +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 650 (oddOut 37 30) +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 650 (oddOut 37 31) + zBias 256 650 := by
  rw [gramOutP37N28.1, gramOutP37N29.1, gramOutP37N30.1, gramOutP37N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B7 : ℕ := precomputed% 12160 0x7955ec48cb72b109
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 28 : ℤ) * pairsWide 380 evenOutLitP37N28)
      ((gramNodeWeight 37 29 : ℤ) * pairsWide 380 evenOutLitP37N29))
      ((gramNodeWeight 37 30 : ℤ) * pairsWide 380 evenOutLitP37N30))
      ((gramNodeWeight 37 31 : ℤ) * pairsWide 380 evenOutLitP37N31))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B7 : (evenSumLitP37B7 : ℤ) =
    (gramNodeWeight 37 28 : ℤ) * pairsWide 380 (evenOut 37 28) +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 380 (evenOut 37 29) +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 380 (evenOut 37 30) +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 380 (evenOut 37 31) + zBias 256 380 := by
  rw [gramOutP37N28.2, gramOutP37N29.2, gramOutP37N30.2, gramOutP37N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
