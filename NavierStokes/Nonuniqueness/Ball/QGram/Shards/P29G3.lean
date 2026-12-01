/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `29`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `29`, odd sector. -/
def oddOutLitP29N24 : ℕ := precomputed% 10816 0x205e5ad90d042dfd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP29) (slot (80 * 1260) 49 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `29`, even sector. -/
def evenOutLitP29N24 : ℕ := precomputed% 6400 0xea5b4b71f41fa54f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP29) (slot (80 * 1257) 49 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N24 : oddOut 29 24 = oddOutLitP29N24 ∧
    evenOut 29 24 = evenOutLitP29N24 := by
  have h0 := oddGramNodesP29_spec 48
  have h1 := oddGramNodesP29_spec 49
  have h2 := evenGramNodesP29_spec 48
  have h3 := evenGramNodesP29_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N24 : slot 128 (25 * (25 + 1)) (oddOut 29 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 24) = 1 := by
  rw [gramOutP29N24.1, gramOutP29N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `29`, odd sector. -/
def oddOutLitP29N25 : ℕ := precomputed% 10816 0xd21a1088306fae6f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP29) (slot (80 * 1260) 51 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `29`, even sector. -/
def evenOutLitP29N25 : ℕ := precomputed% 6400 0x2fae1b7657d350fe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP29) (slot (80 * 1257) 51 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N25 : oddOut 29 25 = oddOutLitP29N25 ∧
    evenOut 29 25 = evenOutLitP29N25 := by
  have h0 := oddGramNodesP29_spec 50
  have h1 := oddGramNodesP29_spec 51
  have h2 := evenGramNodesP29_spec 50
  have h3 := evenGramNodesP29_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N25 : slot 128 (25 * (25 + 1)) (oddOut 29 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 25) = 1 := by
  rw [gramOutP29N25.1, gramOutP29N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `29`, odd sector. -/
def oddOutLitP29N26 : ℕ := precomputed% 10816 0x59f61e75859559cf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP29) (slot (80 * 1260) 53 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `29`, even sector. -/
def evenOutLitP29N26 : ℕ := precomputed% 6400 0x07a86029dc54c0d0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP29) (slot (80 * 1257) 53 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N26 : oddOut 29 26 = oddOutLitP29N26 ∧
    evenOut 29 26 = evenOutLitP29N26 := by
  have h0 := oddGramNodesP29_spec 52
  have h1 := oddGramNodesP29_spec 53
  have h2 := evenGramNodesP29_spec 52
  have h3 := evenGramNodesP29_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N26 : slot 128 (25 * (25 + 1)) (oddOut 29 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 26) = 1 := by
  rw [gramOutP29N26.1, gramOutP29N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `29`, odd sector. -/
def oddOutLitP29N27 : ℕ := precomputed% 10816 0x984f5aa833d32470
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP29) (slot (80 * 1260) 55 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `29`, even sector. -/
def evenOutLitP29N27 : ℕ := precomputed% 6400 0xccfeb3e1141d23ca
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP29) (slot (80 * 1257) 55 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N27 : oddOut 29 27 = oddOutLitP29N27 ∧
    evenOut 29 27 = evenOutLitP29N27 := by
  have h0 := oddGramNodesP29_spec 54
  have h1 := oddGramNodesP29_spec 55
  have h2 := evenGramNodesP29_spec 54
  have h3 := evenGramNodesP29_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N27 : slot 128 (25 * (25 + 1)) (oddOut 29 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 27) = 1 := by
  rw [gramOutP29N27.1, gramOutP29N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B6 : ℕ := precomputed% 20800 0x5bd6a1c21c80918d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 24 : ℤ) * pairsWide 650 oddOutLitP29N24)
      ((gramNodeWeight 29 25 : ℤ) * pairsWide 650 oddOutLitP29N25))
      ((gramNodeWeight 29 26 : ℤ) * pairsWide 650 oddOutLitP29N26))
      ((gramNodeWeight 29 27 : ℤ) * pairsWide 650 oddOutLitP29N27))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B6 : (oddSumLitP29B6 : ℤ) =
    (gramNodeWeight 29 24 : ℤ) * pairsWide 650 (oddOut 29 24) +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 650 (oddOut 29 25) +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 650 (oddOut 29 26) +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 650 (oddOut 29 27) + zBias 256 650 := by
  rw [gramOutP29N24.1, gramOutP29N25.1, gramOutP29N26.1, gramOutP29N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B6 : ℕ := precomputed% 12160 0x48a66e9452a8a0a3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 24 : ℤ) * pairsWide 380 evenOutLitP29N24)
      ((gramNodeWeight 29 25 : ℤ) * pairsWide 380 evenOutLitP29N25))
      ((gramNodeWeight 29 26 : ℤ) * pairsWide 380 evenOutLitP29N26))
      ((gramNodeWeight 29 27 : ℤ) * pairsWide 380 evenOutLitP29N27))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B6 : (evenSumLitP29B6 : ℤ) =
    (gramNodeWeight 29 24 : ℤ) * pairsWide 380 (evenOut 29 24) +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 380 (evenOut 29 25) +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 380 (evenOut 29 26) +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 380 (evenOut 29 27) + zBias 256 380 := by
  rw [gramOutP29N24.2, gramOutP29N25.2, gramOutP29N26.2, gramOutP29N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `29`, odd sector. -/
def oddOutLitP29N28 : ℕ := precomputed% 10816 0x33ff7df45aecafe9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP29) (slot (80 * 1260) 57 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `29`, even sector. -/
def evenOutLitP29N28 : ℕ := precomputed% 6400 0x4b1a6826d87c6536
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP29) (slot (80 * 1257) 57 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N28 : oddOut 29 28 = oddOutLitP29N28 ∧
    evenOut 29 28 = evenOutLitP29N28 := by
  have h0 := oddGramNodesP29_spec 56
  have h1 := oddGramNodesP29_spec 57
  have h2 := evenGramNodesP29_spec 56
  have h3 := evenGramNodesP29_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N28 : slot 128 (25 * (25 + 1)) (oddOut 29 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 28) = 1 := by
  rw [gramOutP29N28.1, gramOutP29N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `29`, odd sector. -/
def oddOutLitP29N29 : ℕ := precomputed% 10816 0xc3b1c85ff8d9203e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP29) (slot (80 * 1260) 59 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `29`, even sector. -/
def evenOutLitP29N29 : ℕ := precomputed% 6400 0x20a342f6a01d1e42
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP29) (slot (80 * 1257) 59 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N29 : oddOut 29 29 = oddOutLitP29N29 ∧
    evenOut 29 29 = evenOutLitP29N29 := by
  have h0 := oddGramNodesP29_spec 58
  have h1 := oddGramNodesP29_spec 59
  have h2 := evenGramNodesP29_spec 58
  have h3 := evenGramNodesP29_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N29 : slot 128 (25 * (25 + 1)) (oddOut 29 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 29) = 1 := by
  rw [gramOutP29N29.1, gramOutP29N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `29`, odd sector. -/
def oddOutLitP29N30 : ℕ := precomputed% 10816 0xb1e50962d1116246
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP29) (slot (80 * 1260) 61 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `29`, even sector. -/
def evenOutLitP29N30 : ℕ := precomputed% 6400 0x95230fc8493dc5b8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP29) (slot (80 * 1257) 61 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N30 : oddOut 29 30 = oddOutLitP29N30 ∧
    evenOut 29 30 = evenOutLitP29N30 := by
  have h0 := oddGramNodesP29_spec 60
  have h1 := oddGramNodesP29_spec 61
  have h2 := evenGramNodesP29_spec 60
  have h3 := evenGramNodesP29_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N30 : slot 128 (25 * (25 + 1)) (oddOut 29 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 30) = 1 := by
  rw [gramOutP29N30.1, gramOutP29N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `29`, odd sector. -/
def oddOutLitP29N31 : ℕ := precomputed% 10816 0x9c15e502bbb64760
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP29) (slot (80 * 1260) 63 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `29`, even sector. -/
def evenOutLitP29N31 : ℕ := precomputed% 6400 0x92a5165b1f406151
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP29) (slot (80 * 1257) 63 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N31 : oddOut 29 31 = oddOutLitP29N31 ∧
    evenOut 29 31 = evenOutLitP29N31 := by
  have h0 := oddGramNodesP29_spec 62
  have h1 := oddGramNodesP29_spec 63
  have h2 := evenGramNodesP29_spec 62
  have h3 := evenGramNodesP29_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N31 : slot 128 (25 * (25 + 1)) (oddOut 29 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 31) = 1 := by
  rw [gramOutP29N31.1, gramOutP29N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B7 : ℕ := precomputed% 20800 0x5e7c13208b4b90e5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 28 : ℤ) * pairsWide 650 oddOutLitP29N28)
      ((gramNodeWeight 29 29 : ℤ) * pairsWide 650 oddOutLitP29N29))
      ((gramNodeWeight 29 30 : ℤ) * pairsWide 650 oddOutLitP29N30))
      ((gramNodeWeight 29 31 : ℤ) * pairsWide 650 oddOutLitP29N31))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B7 : (oddSumLitP29B7 : ℤ) =
    (gramNodeWeight 29 28 : ℤ) * pairsWide 650 (oddOut 29 28) +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 650 (oddOut 29 29) +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 650 (oddOut 29 30) +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 650 (oddOut 29 31) + zBias 256 650 := by
  rw [gramOutP29N28.1, gramOutP29N29.1, gramOutP29N30.1, gramOutP29N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B7 : ℕ := precomputed% 12160 0x93799c931a24e1e3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 28 : ℤ) * pairsWide 380 evenOutLitP29N28)
      ((gramNodeWeight 29 29 : ℤ) * pairsWide 380 evenOutLitP29N29))
      ((gramNodeWeight 29 30 : ℤ) * pairsWide 380 evenOutLitP29N30))
      ((gramNodeWeight 29 31 : ℤ) * pairsWide 380 evenOutLitP29N31))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B7 : (evenSumLitP29B7 : ℤ) =
    (gramNodeWeight 29 28 : ℤ) * pairsWide 380 (evenOut 29 28) +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 380 (evenOut 29 29) +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 380 (evenOut 29 30) +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 380 (evenOut 29 31) + zBias 256 380 := by
  rw [gramOutP29N28.2, gramOutP29N29.2, gramOutP29N30.2, gramOutP29N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
