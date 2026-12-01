/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `22`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `22`, odd sector. -/
def oddOutLitP22N24 : ℕ := precomputed% 10816 0x4180a2fc77bd3848
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP22) (slot (80 * 1260) 49 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `22`, even sector. -/
def evenOutLitP22N24 : ℕ := precomputed% 6400 0x28e6dfcf79894a7f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP22) (slot (80 * 1257) 49 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N24 : oddOut 22 24 = oddOutLitP22N24 ∧
    evenOut 22 24 = evenOutLitP22N24 := by
  have h0 := oddGramNodesP22_spec 48
  have h1 := oddGramNodesP22_spec 49
  have h2 := evenGramNodesP22_spec 48
  have h3 := evenGramNodesP22_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N24 : slot 128 (25 * (25 + 1)) (oddOut 22 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 24) = 1 := by
  rw [gramOutP22N24.1, gramOutP22N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `22`, odd sector. -/
def oddOutLitP22N25 : ℕ := precomputed% 10816 0xd4613f1c6d6461dd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP22) (slot (80 * 1260) 51 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `22`, even sector. -/
def evenOutLitP22N25 : ℕ := precomputed% 6400 0x377dc790e50d5e08
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP22) (slot (80 * 1257) 51 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N25 : oddOut 22 25 = oddOutLitP22N25 ∧
    evenOut 22 25 = evenOutLitP22N25 := by
  have h0 := oddGramNodesP22_spec 50
  have h1 := oddGramNodesP22_spec 51
  have h2 := evenGramNodesP22_spec 50
  have h3 := evenGramNodesP22_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N25 : slot 128 (25 * (25 + 1)) (oddOut 22 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 25) = 1 := by
  rw [gramOutP22N25.1, gramOutP22N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `22`, odd sector. -/
def oddOutLitP22N26 : ℕ := precomputed% 10816 0x3c029704f760a5ce
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP22) (slot (80 * 1260) 53 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `22`, even sector. -/
def evenOutLitP22N26 : ℕ := precomputed% 6400 0x71973e77f57d730c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP22) (slot (80 * 1257) 53 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N26 : oddOut 22 26 = oddOutLitP22N26 ∧
    evenOut 22 26 = evenOutLitP22N26 := by
  have h0 := oddGramNodesP22_spec 52
  have h1 := oddGramNodesP22_spec 53
  have h2 := evenGramNodesP22_spec 52
  have h3 := evenGramNodesP22_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N26 : slot 128 (25 * (25 + 1)) (oddOut 22 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 26) = 1 := by
  rw [gramOutP22N26.1, gramOutP22N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `22`, odd sector. -/
def oddOutLitP22N27 : ℕ := precomputed% 10816 0x87f9d1fb8f972ce1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP22) (slot (80 * 1260) 55 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `22`, even sector. -/
def evenOutLitP22N27 : ℕ := precomputed% 6400 0x40e5ef9f59b12dec
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP22) (slot (80 * 1257) 55 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N27 : oddOut 22 27 = oddOutLitP22N27 ∧
    evenOut 22 27 = evenOutLitP22N27 := by
  have h0 := oddGramNodesP22_spec 54
  have h1 := oddGramNodesP22_spec 55
  have h2 := evenGramNodesP22_spec 54
  have h3 := evenGramNodesP22_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N27 : slot 128 (25 * (25 + 1)) (oddOut 22 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 27) = 1 := by
  rw [gramOutP22N27.1, gramOutP22N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `22`, odd sector, plus the
bias. -/
def oddSumLitP22B6 : ℕ := precomputed% 20800 0x28dfbbd5aa02868c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 24 : ℤ) * pairsWide 650 oddOutLitP22N24)
      ((gramNodeWeight 22 25 : ℤ) * pairsWide 650 oddOutLitP22N25))
      ((gramNodeWeight 22 26 : ℤ) * pairsWide 650 oddOutLitP22N26))
      ((gramNodeWeight 22 27 : ℤ) * pairsWide 650 oddOutLitP22N27))
    (zBias 256 650)))

/-- On panel `22`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP22B6 : (oddSumLitP22B6 : ℤ) =
    (gramNodeWeight 22 24 : ℤ) * pairsWide 650 (oddOut 22 24) +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 650 (oddOut 22 25) +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 650 (oddOut 22 26) +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 650 (oddOut 22 27) + zBias 256 650 := by
  rw [gramOutP22N24.1, gramOutP22N25.1, gramOutP22N26.1, gramOutP22N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `22`, even sector, plus the
bias. -/
def evenSumLitP22B6 : ℕ := precomputed% 12160 0xf1ede372a6b50a3f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 24 : ℤ) * pairsWide 380 evenOutLitP22N24)
      ((gramNodeWeight 22 25 : ℤ) * pairsWide 380 evenOutLitP22N25))
      ((gramNodeWeight 22 26 : ℤ) * pairsWide 380 evenOutLitP22N26))
      ((gramNodeWeight 22 27 : ℤ) * pairsWide 380 evenOutLitP22N27))
    (zBias 256 380)))

/-- On panel `22`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP22B6 : (evenSumLitP22B6 : ℤ) =
    (gramNodeWeight 22 24 : ℤ) * pairsWide 380 (evenOut 22 24) +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 380 (evenOut 22 25) +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 380 (evenOut 22 26) +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 380 (evenOut 22 27) + zBias 256 380 := by
  rw [gramOutP22N24.2, gramOutP22N25.2, gramOutP22N26.2, gramOutP22N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `22`, odd sector. -/
def oddOutLitP22N28 : ℕ := precomputed% 10816 0xdcf3cf17c40fe6d2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP22) (slot (80 * 1260) 57 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `22`, even sector. -/
def evenOutLitP22N28 : ℕ := precomputed% 6400 0x155ef50b19f45925
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP22) (slot (80 * 1257) 57 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N28 : oddOut 22 28 = oddOutLitP22N28 ∧
    evenOut 22 28 = evenOutLitP22N28 := by
  have h0 := oddGramNodesP22_spec 56
  have h1 := oddGramNodesP22_spec 57
  have h2 := evenGramNodesP22_spec 56
  have h3 := evenGramNodesP22_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N28 : slot 128 (25 * (25 + 1)) (oddOut 22 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 28) = 1 := by
  rw [gramOutP22N28.1, gramOutP22N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `22`, odd sector. -/
def oddOutLitP22N29 : ℕ := precomputed% 10816 0x9168c351bedf80a3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP22) (slot (80 * 1260) 59 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `22`, even sector. -/
def evenOutLitP22N29 : ℕ := precomputed% 6400 0x993f8bead79c652d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP22) (slot (80 * 1257) 59 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N29 : oddOut 22 29 = oddOutLitP22N29 ∧
    evenOut 22 29 = evenOutLitP22N29 := by
  have h0 := oddGramNodesP22_spec 58
  have h1 := oddGramNodesP22_spec 59
  have h2 := evenGramNodesP22_spec 58
  have h3 := evenGramNodesP22_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N29 : slot 128 (25 * (25 + 1)) (oddOut 22 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 29) = 1 := by
  rw [gramOutP22N29.1, gramOutP22N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `22`, odd sector. -/
def oddOutLitP22N30 : ℕ := precomputed% 10816 0x5fc57c72e7268324
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP22) (slot (80 * 1260) 61 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `22`, even sector. -/
def evenOutLitP22N30 : ℕ := precomputed% 6400 0x6fbf8f14da5a15eb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP22) (slot (80 * 1257) 61 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N30 : oddOut 22 30 = oddOutLitP22N30 ∧
    evenOut 22 30 = evenOutLitP22N30 := by
  have h0 := oddGramNodesP22_spec 60
  have h1 := oddGramNodesP22_spec 61
  have h2 := evenGramNodesP22_spec 60
  have h3 := evenGramNodesP22_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N30 : slot 128 (25 * (25 + 1)) (oddOut 22 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 30) = 1 := by
  rw [gramOutP22N30.1, gramOutP22N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `22`, odd sector. -/
def oddOutLitP22N31 : ℕ := precomputed% 10816 0xb0d794237971b29a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP22) (slot (80 * 1260) 63 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `22`, even sector. -/
def evenOutLitP22N31 : ℕ := precomputed% 6400 0xf9371fbe4caf0922
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP22) (slot (80 * 1257) 63 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N31 : oddOut 22 31 = oddOutLitP22N31 ∧
    evenOut 22 31 = evenOutLitP22N31 := by
  have h0 := oddGramNodesP22_spec 62
  have h1 := oddGramNodesP22_spec 63
  have h2 := evenGramNodesP22_spec 62
  have h3 := evenGramNodesP22_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N31 : slot 128 (25 * (25 + 1)) (oddOut 22 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 31) = 1 := by
  rw [gramOutP22N31.1, gramOutP22N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `22`, odd sector, plus the
bias. -/
def oddSumLitP22B7 : ℕ := precomputed% 20800 0xfe582ef49e8bb2b0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 28 : ℤ) * pairsWide 650 oddOutLitP22N28)
      ((gramNodeWeight 22 29 : ℤ) * pairsWide 650 oddOutLitP22N29))
      ((gramNodeWeight 22 30 : ℤ) * pairsWide 650 oddOutLitP22N30))
      ((gramNodeWeight 22 31 : ℤ) * pairsWide 650 oddOutLitP22N31))
    (zBias 256 650)))

/-- On panel `22`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP22B7 : (oddSumLitP22B7 : ℤ) =
    (gramNodeWeight 22 28 : ℤ) * pairsWide 650 (oddOut 22 28) +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 650 (oddOut 22 29) +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 650 (oddOut 22 30) +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 650 (oddOut 22 31) + zBias 256 650 := by
  rw [gramOutP22N28.1, gramOutP22N29.1, gramOutP22N30.1, gramOutP22N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `22`, even sector, plus the
bias. -/
def evenSumLitP22B7 : ℕ := precomputed% 12160 0x26271ba98c1b9cff
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 28 : ℤ) * pairsWide 380 evenOutLitP22N28)
      ((gramNodeWeight 22 29 : ℤ) * pairsWide 380 evenOutLitP22N29))
      ((gramNodeWeight 22 30 : ℤ) * pairsWide 380 evenOutLitP22N30))
      ((gramNodeWeight 22 31 : ℤ) * pairsWide 380 evenOutLitP22N31))
    (zBias 256 380)))

/-- On panel `22`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP22B7 : (evenSumLitP22B7 : ℤ) =
    (gramNodeWeight 22 28 : ℤ) * pairsWide 380 (evenOut 22 28) +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 380 (evenOut 22 29) +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 380 (evenOut 22 30) +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 380 (evenOut 22 31) + zBias 256 380 := by
  rw [gramOutP22N28.2, gramOutP22N29.2, gramOutP22N30.2, gramOutP22N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
