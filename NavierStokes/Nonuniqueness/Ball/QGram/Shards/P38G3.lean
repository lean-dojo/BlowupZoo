/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `38`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `38`, odd sector. -/
def oddOutLitP38N24 : ℕ := precomputed% 10816 0x4bc90abc8e5d8778
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP38) (slot (80 * 1260) 49 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `38`, even sector. -/
def evenOutLitP38N24 : ℕ := precomputed% 6400 0xb28593cb6d0b8321
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP38) (slot (80 * 1257) 49 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N24 : oddOut 38 24 = oddOutLitP38N24 ∧
    evenOut 38 24 = evenOutLitP38N24 := by
  have h0 := oddGramNodesP38_spec 48
  have h1 := oddGramNodesP38_spec 49
  have h2 := evenGramNodesP38_spec 48
  have h3 := evenGramNodesP38_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N24 : slot 128 (25 * (25 + 1)) (oddOut 38 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 24) = 1 := by
  rw [gramOutP38N24.1, gramOutP38N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `38`, odd sector. -/
def oddOutLitP38N25 : ℕ := precomputed% 10816 0x8089a0d0ffaa34be
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP38) (slot (80 * 1260) 51 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `38`, even sector. -/
def evenOutLitP38N25 : ℕ := precomputed% 6400 0xc3f349570451502e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP38) (slot (80 * 1257) 51 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N25 : oddOut 38 25 = oddOutLitP38N25 ∧
    evenOut 38 25 = evenOutLitP38N25 := by
  have h0 := oddGramNodesP38_spec 50
  have h1 := oddGramNodesP38_spec 51
  have h2 := evenGramNodesP38_spec 50
  have h3 := evenGramNodesP38_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N25 : slot 128 (25 * (25 + 1)) (oddOut 38 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 25) = 1 := by
  rw [gramOutP38N25.1, gramOutP38N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `38`, odd sector. -/
def oddOutLitP38N26 : ℕ := precomputed% 10816 0x02f2a5739db9d1cd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP38) (slot (80 * 1260) 53 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `38`, even sector. -/
def evenOutLitP38N26 : ℕ := precomputed% 6400 0xd3ccd8c36104c654
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP38) (slot (80 * 1257) 53 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N26 : oddOut 38 26 = oddOutLitP38N26 ∧
    evenOut 38 26 = evenOutLitP38N26 := by
  have h0 := oddGramNodesP38_spec 52
  have h1 := oddGramNodesP38_spec 53
  have h2 := evenGramNodesP38_spec 52
  have h3 := evenGramNodesP38_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N26 : slot 128 (25 * (25 + 1)) (oddOut 38 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 26) = 1 := by
  rw [gramOutP38N26.1, gramOutP38N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `38`, odd sector. -/
def oddOutLitP38N27 : ℕ := precomputed% 10816 0xe480e690f3e4aaaa
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP38) (slot (80 * 1260) 55 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `38`, even sector. -/
def evenOutLitP38N27 : ℕ := precomputed% 6400 0x381d636d51e0aa63
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP38) (slot (80 * 1257) 55 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N27 : oddOut 38 27 = oddOutLitP38N27 ∧
    evenOut 38 27 = evenOutLitP38N27 := by
  have h0 := oddGramNodesP38_spec 54
  have h1 := oddGramNodesP38_spec 55
  have h2 := evenGramNodesP38_spec 54
  have h3 := evenGramNodesP38_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N27 : slot 128 (25 * (25 + 1)) (oddOut 38 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 27) = 1 := by
  rw [gramOutP38N27.1, gramOutP38N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B6 : ℕ := precomputed% 20800 0x41c0094620610179
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 24 : ℤ) * pairsWide 650 oddOutLitP38N24)
      ((gramNodeWeight 38 25 : ℤ) * pairsWide 650 oddOutLitP38N25))
      ((gramNodeWeight 38 26 : ℤ) * pairsWide 650 oddOutLitP38N26))
      ((gramNodeWeight 38 27 : ℤ) * pairsWide 650 oddOutLitP38N27))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B6 : (oddSumLitP38B6 : ℤ) =
    (gramNodeWeight 38 24 : ℤ) * pairsWide 650 (oddOut 38 24) +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 650 (oddOut 38 25) +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 650 (oddOut 38 26) +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 650 (oddOut 38 27) + zBias 256 650 := by
  rw [gramOutP38N24.1, gramOutP38N25.1, gramOutP38N26.1, gramOutP38N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B6 : ℕ := precomputed% 12160 0x3bcb216544bb39b4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 24 : ℤ) * pairsWide 380 evenOutLitP38N24)
      ((gramNodeWeight 38 25 : ℤ) * pairsWide 380 evenOutLitP38N25))
      ((gramNodeWeight 38 26 : ℤ) * pairsWide 380 evenOutLitP38N26))
      ((gramNodeWeight 38 27 : ℤ) * pairsWide 380 evenOutLitP38N27))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B6 : (evenSumLitP38B6 : ℤ) =
    (gramNodeWeight 38 24 : ℤ) * pairsWide 380 (evenOut 38 24) +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 380 (evenOut 38 25) +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 380 (evenOut 38 26) +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 380 (evenOut 38 27) + zBias 256 380 := by
  rw [gramOutP38N24.2, gramOutP38N25.2, gramOutP38N26.2, gramOutP38N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `38`, odd sector. -/
def oddOutLitP38N28 : ℕ := precomputed% 10816 0xb34f6e1d0d8967db
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP38) (slot (80 * 1260) 57 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `38`, even sector. -/
def evenOutLitP38N28 : ℕ := precomputed% 6400 0x3750f17f2ae02213
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP38) (slot (80 * 1257) 57 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N28 : oddOut 38 28 = oddOutLitP38N28 ∧
    evenOut 38 28 = evenOutLitP38N28 := by
  have h0 := oddGramNodesP38_spec 56
  have h1 := oddGramNodesP38_spec 57
  have h2 := evenGramNodesP38_spec 56
  have h3 := evenGramNodesP38_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N28 : slot 128 (25 * (25 + 1)) (oddOut 38 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 28) = 1 := by
  rw [gramOutP38N28.1, gramOutP38N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `38`, odd sector. -/
def oddOutLitP38N29 : ℕ := precomputed% 10816 0x5d48cbabdee5eeda
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP38) (slot (80 * 1260) 59 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `38`, even sector. -/
def evenOutLitP38N29 : ℕ := precomputed% 6400 0xff742cc7929d6707
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP38) (slot (80 * 1257) 59 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N29 : oddOut 38 29 = oddOutLitP38N29 ∧
    evenOut 38 29 = evenOutLitP38N29 := by
  have h0 := oddGramNodesP38_spec 58
  have h1 := oddGramNodesP38_spec 59
  have h2 := evenGramNodesP38_spec 58
  have h3 := evenGramNodesP38_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N29 : slot 128 (25 * (25 + 1)) (oddOut 38 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 29) = 1 := by
  rw [gramOutP38N29.1, gramOutP38N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `38`, odd sector. -/
def oddOutLitP38N30 : ℕ := precomputed% 10816 0xbbb04c1dcd9b44b8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP38) (slot (80 * 1260) 61 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `38`, even sector. -/
def evenOutLitP38N30 : ℕ := precomputed% 6400 0xd43de6f70c5c9085
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP38) (slot (80 * 1257) 61 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N30 : oddOut 38 30 = oddOutLitP38N30 ∧
    evenOut 38 30 = evenOutLitP38N30 := by
  have h0 := oddGramNodesP38_spec 60
  have h1 := oddGramNodesP38_spec 61
  have h2 := evenGramNodesP38_spec 60
  have h3 := evenGramNodesP38_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N30 : slot 128 (25 * (25 + 1)) (oddOut 38 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 30) = 1 := by
  rw [gramOutP38N30.1, gramOutP38N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `38`, odd sector. -/
def oddOutLitP38N31 : ℕ := precomputed% 10816 0x504be39e4efa3aea
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP38) (slot (80 * 1260) 63 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `38`, even sector. -/
def evenOutLitP38N31 : ℕ := precomputed% 6400 0xf0c4048b4df17771
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP38) (slot (80 * 1257) 63 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N31 : oddOut 38 31 = oddOutLitP38N31 ∧
    evenOut 38 31 = evenOutLitP38N31 := by
  have h0 := oddGramNodesP38_spec 62
  have h1 := oddGramNodesP38_spec 63
  have h2 := evenGramNodesP38_spec 62
  have h3 := evenGramNodesP38_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N31 : slot 128 (25 * (25 + 1)) (oddOut 38 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 31) = 1 := by
  rw [gramOutP38N31.1, gramOutP38N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B7 : ℕ := precomputed% 20800 0xee16522314326af0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 28 : ℤ) * pairsWide 650 oddOutLitP38N28)
      ((gramNodeWeight 38 29 : ℤ) * pairsWide 650 oddOutLitP38N29))
      ((gramNodeWeight 38 30 : ℤ) * pairsWide 650 oddOutLitP38N30))
      ((gramNodeWeight 38 31 : ℤ) * pairsWide 650 oddOutLitP38N31))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B7 : (oddSumLitP38B7 : ℤ) =
    (gramNodeWeight 38 28 : ℤ) * pairsWide 650 (oddOut 38 28) +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 650 (oddOut 38 29) +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 650 (oddOut 38 30) +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 650 (oddOut 38 31) + zBias 256 650 := by
  rw [gramOutP38N28.1, gramOutP38N29.1, gramOutP38N30.1, gramOutP38N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B7 : ℕ := precomputed% 12160 0x29e8706c3bf82d1c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 28 : ℤ) * pairsWide 380 evenOutLitP38N28)
      ((gramNodeWeight 38 29 : ℤ) * pairsWide 380 evenOutLitP38N29))
      ((gramNodeWeight 38 30 : ℤ) * pairsWide 380 evenOutLitP38N30))
      ((gramNodeWeight 38 31 : ℤ) * pairsWide 380 evenOutLitP38N31))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B7 : (evenSumLitP38B7 : ℤ) =
    (gramNodeWeight 38 28 : ℤ) * pairsWide 380 (evenOut 38 28) +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 380 (evenOut 38 29) +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 380 (evenOut 38 30) +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 380 (evenOut 38 31) + zBias 256 380 := by
  rw [gramOutP38N28.2, gramOutP38N29.2, gramOutP38N30.2, gramOutP38N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
