/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `28`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `28`, odd sector. -/
def oddOutLitP28N24 : ℕ := precomputed% 10816 0xfb6bb72dd9d59e0a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP28) (slot (80 * 1260) 49 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `28`, even sector. -/
def evenOutLitP28N24 : ℕ := precomputed% 6400 0x3a2faf1a491f64a7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP28) (slot (80 * 1257) 49 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N24 : oddOut 28 24 = oddOutLitP28N24 ∧
    evenOut 28 24 = evenOutLitP28N24 := by
  have h0 := oddGramNodesP28_spec 48
  have h1 := oddGramNodesP28_spec 49
  have h2 := evenGramNodesP28_spec 48
  have h3 := evenGramNodesP28_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N24 : slot 128 (25 * (25 + 1)) (oddOut 28 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 24) = 1 := by
  rw [gramOutP28N24.1, gramOutP28N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `28`, odd sector. -/
def oddOutLitP28N25 : ℕ := precomputed% 10816 0x7ac1f29982a72561
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP28) (slot (80 * 1260) 51 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `28`, even sector. -/
def evenOutLitP28N25 : ℕ := precomputed% 6400 0x742f6856d9047ee7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP28) (slot (80 * 1257) 51 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N25 : oddOut 28 25 = oddOutLitP28N25 ∧
    evenOut 28 25 = evenOutLitP28N25 := by
  have h0 := oddGramNodesP28_spec 50
  have h1 := oddGramNodesP28_spec 51
  have h2 := evenGramNodesP28_spec 50
  have h3 := evenGramNodesP28_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N25 : slot 128 (25 * (25 + 1)) (oddOut 28 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 25) = 1 := by
  rw [gramOutP28N25.1, gramOutP28N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `28`, odd sector. -/
def oddOutLitP28N26 : ℕ := precomputed% 10816 0xaa727cf40bec6312
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP28) (slot (80 * 1260) 53 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `28`, even sector. -/
def evenOutLitP28N26 : ℕ := precomputed% 6400 0x0a07f147d964a608
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP28) (slot (80 * 1257) 53 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N26 : oddOut 28 26 = oddOutLitP28N26 ∧
    evenOut 28 26 = evenOutLitP28N26 := by
  have h0 := oddGramNodesP28_spec 52
  have h1 := oddGramNodesP28_spec 53
  have h2 := evenGramNodesP28_spec 52
  have h3 := evenGramNodesP28_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N26 : slot 128 (25 * (25 + 1)) (oddOut 28 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 26) = 1 := by
  rw [gramOutP28N26.1, gramOutP28N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `28`, odd sector. -/
def oddOutLitP28N27 : ℕ := precomputed% 10816 0xb6827bc908932551
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP28) (slot (80 * 1260) 55 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `28`, even sector. -/
def evenOutLitP28N27 : ℕ := precomputed% 6400 0x66596ede62e13206
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP28) (slot (80 * 1257) 55 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N27 : oddOut 28 27 = oddOutLitP28N27 ∧
    evenOut 28 27 = evenOutLitP28N27 := by
  have h0 := oddGramNodesP28_spec 54
  have h1 := oddGramNodesP28_spec 55
  have h2 := evenGramNodesP28_spec 54
  have h3 := evenGramNodesP28_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N27 : slot 128 (25 * (25 + 1)) (oddOut 28 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 27) = 1 := by
  rw [gramOutP28N27.1, gramOutP28N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B6 : ℕ := precomputed% 20800 0xfe10da802e14abb9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 24 : ℤ) * pairsWide 650 oddOutLitP28N24)
      ((gramNodeWeight 28 25 : ℤ) * pairsWide 650 oddOutLitP28N25))
      ((gramNodeWeight 28 26 : ℤ) * pairsWide 650 oddOutLitP28N26))
      ((gramNodeWeight 28 27 : ℤ) * pairsWide 650 oddOutLitP28N27))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B6 : (oddSumLitP28B6 : ℤ) =
    (gramNodeWeight 28 24 : ℤ) * pairsWide 650 (oddOut 28 24) +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 650 (oddOut 28 25) +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 650 (oddOut 28 26) +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 650 (oddOut 28 27) + zBias 256 650 := by
  rw [gramOutP28N24.1, gramOutP28N25.1, gramOutP28N26.1, gramOutP28N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B6 : ℕ := precomputed% 12160 0x1a876976c74fc06e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 24 : ℤ) * pairsWide 380 evenOutLitP28N24)
      ((gramNodeWeight 28 25 : ℤ) * pairsWide 380 evenOutLitP28N25))
      ((gramNodeWeight 28 26 : ℤ) * pairsWide 380 evenOutLitP28N26))
      ((gramNodeWeight 28 27 : ℤ) * pairsWide 380 evenOutLitP28N27))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B6 : (evenSumLitP28B6 : ℤ) =
    (gramNodeWeight 28 24 : ℤ) * pairsWide 380 (evenOut 28 24) +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 380 (evenOut 28 25) +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 380 (evenOut 28 26) +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 380 (evenOut 28 27) + zBias 256 380 := by
  rw [gramOutP28N24.2, gramOutP28N25.2, gramOutP28N26.2, gramOutP28N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `28`, odd sector. -/
def oddOutLitP28N28 : ℕ := precomputed% 10816 0xdd8b6267d6ab62ec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP28) (slot (80 * 1260) 57 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `28`, even sector. -/
def evenOutLitP28N28 : ℕ := precomputed% 6400 0xb1805655588c57fb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP28) (slot (80 * 1257) 57 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N28 : oddOut 28 28 = oddOutLitP28N28 ∧
    evenOut 28 28 = evenOutLitP28N28 := by
  have h0 := oddGramNodesP28_spec 56
  have h1 := oddGramNodesP28_spec 57
  have h2 := evenGramNodesP28_spec 56
  have h3 := evenGramNodesP28_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N28 : slot 128 (25 * (25 + 1)) (oddOut 28 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 28) = 1 := by
  rw [gramOutP28N28.1, gramOutP28N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `28`, odd sector. -/
def oddOutLitP28N29 : ℕ := precomputed% 10816 0x52a39d39994f9b21
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP28) (slot (80 * 1260) 59 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `28`, even sector. -/
def evenOutLitP28N29 : ℕ := precomputed% 6400 0x36971841fcc615ff
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP28) (slot (80 * 1257) 59 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N29 : oddOut 28 29 = oddOutLitP28N29 ∧
    evenOut 28 29 = evenOutLitP28N29 := by
  have h0 := oddGramNodesP28_spec 58
  have h1 := oddGramNodesP28_spec 59
  have h2 := evenGramNodesP28_spec 58
  have h3 := evenGramNodesP28_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N29 : slot 128 (25 * (25 + 1)) (oddOut 28 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 29) = 1 := by
  rw [gramOutP28N29.1, gramOutP28N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `28`, odd sector. -/
def oddOutLitP28N30 : ℕ := precomputed% 10816 0xadd9e7d143d07a87
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP28) (slot (80 * 1260) 61 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `28`, even sector. -/
def evenOutLitP28N30 : ℕ := precomputed% 6400 0x984f931579d77770
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP28) (slot (80 * 1257) 61 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N30 : oddOut 28 30 = oddOutLitP28N30 ∧
    evenOut 28 30 = evenOutLitP28N30 := by
  have h0 := oddGramNodesP28_spec 60
  have h1 := oddGramNodesP28_spec 61
  have h2 := evenGramNodesP28_spec 60
  have h3 := evenGramNodesP28_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N30 : slot 128 (25 * (25 + 1)) (oddOut 28 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 30) = 1 := by
  rw [gramOutP28N30.1, gramOutP28N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `28`, odd sector. -/
def oddOutLitP28N31 : ℕ := precomputed% 10816 0x54e5f0daa1c1caef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP28) (slot (80 * 1260) 63 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `28`, even sector. -/
def evenOutLitP28N31 : ℕ := precomputed% 6400 0xeb1918fab46fad07
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP28) (slot (80 * 1257) 63 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N31 : oddOut 28 31 = oddOutLitP28N31 ∧
    evenOut 28 31 = evenOutLitP28N31 := by
  have h0 := oddGramNodesP28_spec 62
  have h1 := oddGramNodesP28_spec 63
  have h2 := evenGramNodesP28_spec 62
  have h3 := evenGramNodesP28_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N31 : slot 128 (25 * (25 + 1)) (oddOut 28 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 31) = 1 := by
  rw [gramOutP28N31.1, gramOutP28N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B7 : ℕ := precomputed% 20800 0xa123d57421956d2d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 28 : ℤ) * pairsWide 650 oddOutLitP28N28)
      ((gramNodeWeight 28 29 : ℤ) * pairsWide 650 oddOutLitP28N29))
      ((gramNodeWeight 28 30 : ℤ) * pairsWide 650 oddOutLitP28N30))
      ((gramNodeWeight 28 31 : ℤ) * pairsWide 650 oddOutLitP28N31))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B7 : (oddSumLitP28B7 : ℤ) =
    (gramNodeWeight 28 28 : ℤ) * pairsWide 650 (oddOut 28 28) +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 650 (oddOut 28 29) +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 650 (oddOut 28 30) +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 650 (oddOut 28 31) + zBias 256 650 := by
  rw [gramOutP28N28.1, gramOutP28N29.1, gramOutP28N30.1, gramOutP28N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B7 : ℕ := precomputed% 12160 0x785c06130ef73aca
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 28 : ℤ) * pairsWide 380 evenOutLitP28N28)
      ((gramNodeWeight 28 29 : ℤ) * pairsWide 380 evenOutLitP28N29))
      ((gramNodeWeight 28 30 : ℤ) * pairsWide 380 evenOutLitP28N30))
      ((gramNodeWeight 28 31 : ℤ) * pairsWide 380 evenOutLitP28N31))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B7 : (evenSumLitP28B7 : ℤ) =
    (gramNodeWeight 28 28 : ℤ) * pairsWide 380 (evenOut 28 28) +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 380 (evenOut 28 29) +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 380 (evenOut 28 30) +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 380 (evenOut 28 31) + zBias 256 380 := by
  rw [gramOutP28N28.2, gramOutP28N29.2, gramOutP28N30.2, gramOutP28N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
