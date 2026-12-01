/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `16`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `16`, odd sector. -/
def oddOutLitP16N24 : ℕ := precomputed% 10816 0x2904e33e9634cefb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP16) (slot (80 * 1260) 49 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `16`, even sector. -/
def evenOutLitP16N24 : ℕ := precomputed% 6400 0xf451b0163d6cff0d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP16) (slot (80 * 1257) 49 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N24 : oddOut 16 24 = oddOutLitP16N24 ∧
    evenOut 16 24 = evenOutLitP16N24 := by
  have h0 := oddGramNodesP16_spec 48
  have h1 := oddGramNodesP16_spec 49
  have h2 := evenGramNodesP16_spec 48
  have h3 := evenGramNodesP16_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N24 : slot 128 (25 * (25 + 1)) (oddOut 16 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 24) = 1 := by
  rw [gramOutP16N24.1, gramOutP16N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `16`, odd sector. -/
def oddOutLitP16N25 : ℕ := precomputed% 10816 0xfc75226b53802845
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP16) (slot (80 * 1260) 51 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `16`, even sector. -/
def evenOutLitP16N25 : ℕ := precomputed% 6400 0xf2742773f9243d27
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP16) (slot (80 * 1257) 51 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N25 : oddOut 16 25 = oddOutLitP16N25 ∧
    evenOut 16 25 = evenOutLitP16N25 := by
  have h0 := oddGramNodesP16_spec 50
  have h1 := oddGramNodesP16_spec 51
  have h2 := evenGramNodesP16_spec 50
  have h3 := evenGramNodesP16_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N25 : slot 128 (25 * (25 + 1)) (oddOut 16 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 25) = 1 := by
  rw [gramOutP16N25.1, gramOutP16N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `16`, odd sector. -/
def oddOutLitP16N26 : ℕ := precomputed% 10816 0x16db49d9160c23da
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP16) (slot (80 * 1260) 53 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `16`, even sector. -/
def evenOutLitP16N26 : ℕ := precomputed% 6400 0x78ee4a63a4f919f8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP16) (slot (80 * 1257) 53 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N26 : oddOut 16 26 = oddOutLitP16N26 ∧
    evenOut 16 26 = evenOutLitP16N26 := by
  have h0 := oddGramNodesP16_spec 52
  have h1 := oddGramNodesP16_spec 53
  have h2 := evenGramNodesP16_spec 52
  have h3 := evenGramNodesP16_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N26 : slot 128 (25 * (25 + 1)) (oddOut 16 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 26) = 1 := by
  rw [gramOutP16N26.1, gramOutP16N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `16`, odd sector. -/
def oddOutLitP16N27 : ℕ := precomputed% 10816 0x4e06a3caaed8c6d3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP16) (slot (80 * 1260) 55 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `16`, even sector. -/
def evenOutLitP16N27 : ℕ := precomputed% 6400 0x3e79f9e179038e8f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP16) (slot (80 * 1257) 55 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N27 : oddOut 16 27 = oddOutLitP16N27 ∧
    evenOut 16 27 = evenOutLitP16N27 := by
  have h0 := oddGramNodesP16_spec 54
  have h1 := oddGramNodesP16_spec 55
  have h2 := evenGramNodesP16_spec 54
  have h3 := evenGramNodesP16_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N27 : slot 128 (25 * (25 + 1)) (oddOut 16 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 27) = 1 := by
  rw [gramOutP16N27.1, gramOutP16N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B6 : ℕ := precomputed% 20800 0x411aefefd3877564
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 24 : ℤ) * pairsWide 650 oddOutLitP16N24)
      ((gramNodeWeight 16 25 : ℤ) * pairsWide 650 oddOutLitP16N25))
      ((gramNodeWeight 16 26 : ℤ) * pairsWide 650 oddOutLitP16N26))
      ((gramNodeWeight 16 27 : ℤ) * pairsWide 650 oddOutLitP16N27))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B6 : (oddSumLitP16B6 : ℤ) =
    (gramNodeWeight 16 24 : ℤ) * pairsWide 650 (oddOut 16 24) +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 650 (oddOut 16 25) +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 650 (oddOut 16 26) +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 650 (oddOut 16 27) + zBias 256 650 := by
  rw [gramOutP16N24.1, gramOutP16N25.1, gramOutP16N26.1, gramOutP16N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B6 : ℕ := precomputed% 12160 0xd93a0b7f735f5fd9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 24 : ℤ) * pairsWide 380 evenOutLitP16N24)
      ((gramNodeWeight 16 25 : ℤ) * pairsWide 380 evenOutLitP16N25))
      ((gramNodeWeight 16 26 : ℤ) * pairsWide 380 evenOutLitP16N26))
      ((gramNodeWeight 16 27 : ℤ) * pairsWide 380 evenOutLitP16N27))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B6 : (evenSumLitP16B6 : ℤ) =
    (gramNodeWeight 16 24 : ℤ) * pairsWide 380 (evenOut 16 24) +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 380 (evenOut 16 25) +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 380 (evenOut 16 26) +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 380 (evenOut 16 27) + zBias 256 380 := by
  rw [gramOutP16N24.2, gramOutP16N25.2, gramOutP16N26.2, gramOutP16N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `16`, odd sector. -/
def oddOutLitP16N28 : ℕ := precomputed% 10816 0x7ac86b56f71ab204
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP16) (slot (80 * 1260) 57 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `16`, even sector. -/
def evenOutLitP16N28 : ℕ := precomputed% 6400 0x6a1b5eecaa4d31d4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP16) (slot (80 * 1257) 57 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N28 : oddOut 16 28 = oddOutLitP16N28 ∧
    evenOut 16 28 = evenOutLitP16N28 := by
  have h0 := oddGramNodesP16_spec 56
  have h1 := oddGramNodesP16_spec 57
  have h2 := evenGramNodesP16_spec 56
  have h3 := evenGramNodesP16_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N28 : slot 128 (25 * (25 + 1)) (oddOut 16 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 28) = 1 := by
  rw [gramOutP16N28.1, gramOutP16N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `16`, odd sector. -/
def oddOutLitP16N29 : ℕ := precomputed% 10816 0x55974e839330aa5f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP16) (slot (80 * 1260) 59 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `16`, even sector. -/
def evenOutLitP16N29 : ℕ := precomputed% 6400 0xfb59cebd007003cf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP16) (slot (80 * 1257) 59 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N29 : oddOut 16 29 = oddOutLitP16N29 ∧
    evenOut 16 29 = evenOutLitP16N29 := by
  have h0 := oddGramNodesP16_spec 58
  have h1 := oddGramNodesP16_spec 59
  have h2 := evenGramNodesP16_spec 58
  have h3 := evenGramNodesP16_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N29 : slot 128 (25 * (25 + 1)) (oddOut 16 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 29) = 1 := by
  rw [gramOutP16N29.1, gramOutP16N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `16`, odd sector. -/
def oddOutLitP16N30 : ℕ := precomputed% 10816 0xf80b66f83599971d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP16) (slot (80 * 1260) 61 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `16`, even sector. -/
def evenOutLitP16N30 : ℕ := precomputed% 6400 0x3aabdb649635bb71
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP16) (slot (80 * 1257) 61 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N30 : oddOut 16 30 = oddOutLitP16N30 ∧
    evenOut 16 30 = evenOutLitP16N30 := by
  have h0 := oddGramNodesP16_spec 60
  have h1 := oddGramNodesP16_spec 61
  have h2 := evenGramNodesP16_spec 60
  have h3 := evenGramNodesP16_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N30 : slot 128 (25 * (25 + 1)) (oddOut 16 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 30) = 1 := by
  rw [gramOutP16N30.1, gramOutP16N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `16`, odd sector. -/
def oddOutLitP16N31 : ℕ := precomputed% 10816 0x1940af40edd0a094
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP16) (slot (80 * 1260) 63 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `16`, even sector. -/
def evenOutLitP16N31 : ℕ := precomputed% 6400 0x678b696ac45f8773
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP16) (slot (80 * 1257) 63 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N31 : oddOut 16 31 = oddOutLitP16N31 ∧
    evenOut 16 31 = evenOutLitP16N31 := by
  have h0 := oddGramNodesP16_spec 62
  have h1 := oddGramNodesP16_spec 63
  have h2 := evenGramNodesP16_spec 62
  have h3 := evenGramNodesP16_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N31 : slot 128 (25 * (25 + 1)) (oddOut 16 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 31) = 1 := by
  rw [gramOutP16N31.1, gramOutP16N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B7 : ℕ := precomputed% 20800 0x73a3cc00f99470d5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 28 : ℤ) * pairsWide 650 oddOutLitP16N28)
      ((gramNodeWeight 16 29 : ℤ) * pairsWide 650 oddOutLitP16N29))
      ((gramNodeWeight 16 30 : ℤ) * pairsWide 650 oddOutLitP16N30))
      ((gramNodeWeight 16 31 : ℤ) * pairsWide 650 oddOutLitP16N31))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B7 : (oddSumLitP16B7 : ℤ) =
    (gramNodeWeight 16 28 : ℤ) * pairsWide 650 (oddOut 16 28) +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 650 (oddOut 16 29) +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 650 (oddOut 16 30) +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 650 (oddOut 16 31) + zBias 256 650 := by
  rw [gramOutP16N28.1, gramOutP16N29.1, gramOutP16N30.1, gramOutP16N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B7 : ℕ := precomputed% 12160 0xa27a31fcebaaffef
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 28 : ℤ) * pairsWide 380 evenOutLitP16N28)
      ((gramNodeWeight 16 29 : ℤ) * pairsWide 380 evenOutLitP16N29))
      ((gramNodeWeight 16 30 : ℤ) * pairsWide 380 evenOutLitP16N30))
      ((gramNodeWeight 16 31 : ℤ) * pairsWide 380 evenOutLitP16N31))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B7 : (evenSumLitP16B7 : ℤ) =
    (gramNodeWeight 16 28 : ℤ) * pairsWide 380 (evenOut 16 28) +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 380 (evenOut 16 29) +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 380 (evenOut 16 30) +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 380 (evenOut 16 31) + zBias 256 380 := by
  rw [gramOutP16N28.2, gramOutP16N29.2, gramOutP16N30.2, gramOutP16N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
