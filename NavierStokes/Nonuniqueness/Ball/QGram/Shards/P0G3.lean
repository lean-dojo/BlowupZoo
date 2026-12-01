/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `0`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `0`, odd sector. -/
def oddOutLitP0N24 : ℕ := precomputed% 10816 0xb1218d058c79a269
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP0) (slot (80 * 1260) 49 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `0`, even sector. -/
def evenOutLitP0N24 : ℕ := precomputed% 6400 0x251fe319c4da25b8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP0) (slot (80 * 1257) 49 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N24 : oddOut 0 24 = oddOutLitP0N24 ∧
    evenOut 0 24 = evenOutLitP0N24 := by
  have h0 := oddGramNodesP0_spec 48
  have h1 := oddGramNodesP0_spec 49
  have h2 := evenGramNodesP0_spec 48
  have h3 := evenGramNodesP0_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N24 : slot 128 (25 * (25 + 1)) (oddOut 0 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 24) = 1 := by
  rw [gramOutP0N24.1, gramOutP0N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `0`, odd sector. -/
def oddOutLitP0N25 : ℕ := precomputed% 10816 0xe2fe258e53dd5d5d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP0) (slot (80 * 1260) 51 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `0`, even sector. -/
def evenOutLitP0N25 : ℕ := precomputed% 6400 0xda0bd3c01b9b0759
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP0) (slot (80 * 1257) 51 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N25 : oddOut 0 25 = oddOutLitP0N25 ∧
    evenOut 0 25 = evenOutLitP0N25 := by
  have h0 := oddGramNodesP0_spec 50
  have h1 := oddGramNodesP0_spec 51
  have h2 := evenGramNodesP0_spec 50
  have h3 := evenGramNodesP0_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N25 : slot 128 (25 * (25 + 1)) (oddOut 0 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 25) = 1 := by
  rw [gramOutP0N25.1, gramOutP0N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `0`, odd sector. -/
def oddOutLitP0N26 : ℕ := precomputed% 10816 0xe586b4d9c9441adc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP0) (slot (80 * 1260) 53 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `0`, even sector. -/
def evenOutLitP0N26 : ℕ := precomputed% 6400 0x904964586a4bc94a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP0) (slot (80 * 1257) 53 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N26 : oddOut 0 26 = oddOutLitP0N26 ∧
    evenOut 0 26 = evenOutLitP0N26 := by
  have h0 := oddGramNodesP0_spec 52
  have h1 := oddGramNodesP0_spec 53
  have h2 := evenGramNodesP0_spec 52
  have h3 := evenGramNodesP0_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N26 : slot 128 (25 * (25 + 1)) (oddOut 0 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 26) = 1 := by
  rw [gramOutP0N26.1, gramOutP0N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `0`, odd sector. -/
def oddOutLitP0N27 : ℕ := precomputed% 10816 0x7e08e04183311cb7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP0) (slot (80 * 1260) 55 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `0`, even sector. -/
def evenOutLitP0N27 : ℕ := precomputed% 6400 0x3b10f387a75f8ac7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP0) (slot (80 * 1257) 55 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N27 : oddOut 0 27 = oddOutLitP0N27 ∧
    evenOut 0 27 = evenOutLitP0N27 := by
  have h0 := oddGramNodesP0_spec 54
  have h1 := oddGramNodesP0_spec 55
  have h2 := evenGramNodesP0_spec 54
  have h3 := evenGramNodesP0_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N27 : slot 128 (25 * (25 + 1)) (oddOut 0 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 27) = 1 := by
  rw [gramOutP0N27.1, gramOutP0N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B6 : ℕ := precomputed% 20800 0x7474b6c65be594d2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 24 : ℤ) * pairsWide 650 oddOutLitP0N24)
      ((gramNodeWeight 0 25 : ℤ) * pairsWide 650 oddOutLitP0N25))
      ((gramNodeWeight 0 26 : ℤ) * pairsWide 650 oddOutLitP0N26))
      ((gramNodeWeight 0 27 : ℤ) * pairsWide 650 oddOutLitP0N27))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B6 : (oddSumLitP0B6 : ℤ) =
    (gramNodeWeight 0 24 : ℤ) * pairsWide 650 (oddOut 0 24) +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 650 (oddOut 0 25) +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 650 (oddOut 0 26) +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 650 (oddOut 0 27) + zBias 256 650 := by
  rw [gramOutP0N24.1, gramOutP0N25.1, gramOutP0N26.1, gramOutP0N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B6 : ℕ := precomputed% 12160 0xda6509e4cea032e8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 24 : ℤ) * pairsWide 380 evenOutLitP0N24)
      ((gramNodeWeight 0 25 : ℤ) * pairsWide 380 evenOutLitP0N25))
      ((gramNodeWeight 0 26 : ℤ) * pairsWide 380 evenOutLitP0N26))
      ((gramNodeWeight 0 27 : ℤ) * pairsWide 380 evenOutLitP0N27))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B6 : (evenSumLitP0B6 : ℤ) =
    (gramNodeWeight 0 24 : ℤ) * pairsWide 380 (evenOut 0 24) +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 380 (evenOut 0 25) +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 380 (evenOut 0 26) +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 380 (evenOut 0 27) + zBias 256 380 := by
  rw [gramOutP0N24.2, gramOutP0N25.2, gramOutP0N26.2, gramOutP0N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `0`, odd sector. -/
def oddOutLitP0N28 : ℕ := precomputed% 10816 0xa03a9d452d3465ae
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP0) (slot (80 * 1260) 57 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `0`, even sector. -/
def evenOutLitP0N28 : ℕ := precomputed% 6400 0x76a9127552c20207
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP0) (slot (80 * 1257) 57 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N28 : oddOut 0 28 = oddOutLitP0N28 ∧
    evenOut 0 28 = evenOutLitP0N28 := by
  have h0 := oddGramNodesP0_spec 56
  have h1 := oddGramNodesP0_spec 57
  have h2 := evenGramNodesP0_spec 56
  have h3 := evenGramNodesP0_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N28 : slot 128 (25 * (25 + 1)) (oddOut 0 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 28) = 1 := by
  rw [gramOutP0N28.1, gramOutP0N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `0`, odd sector. -/
def oddOutLitP0N29 : ℕ := precomputed% 10816 0x7d5dc8b732e03dfe
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP0) (slot (80 * 1260) 59 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `0`, even sector. -/
def evenOutLitP0N29 : ℕ := precomputed% 6400 0xc9c759c6ad36f3e3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP0) (slot (80 * 1257) 59 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N29 : oddOut 0 29 = oddOutLitP0N29 ∧
    evenOut 0 29 = evenOutLitP0N29 := by
  have h0 := oddGramNodesP0_spec 58
  have h1 := oddGramNodesP0_spec 59
  have h2 := evenGramNodesP0_spec 58
  have h3 := evenGramNodesP0_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N29 : slot 128 (25 * (25 + 1)) (oddOut 0 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 29) = 1 := by
  rw [gramOutP0N29.1, gramOutP0N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `0`, odd sector. -/
def oddOutLitP0N30 : ℕ := precomputed% 10816 0xe0a4219f90e05cb6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP0) (slot (80 * 1260) 61 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `0`, even sector. -/
def evenOutLitP0N30 : ℕ := precomputed% 6400 0x6e2d430365d5e38c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP0) (slot (80 * 1257) 61 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N30 : oddOut 0 30 = oddOutLitP0N30 ∧
    evenOut 0 30 = evenOutLitP0N30 := by
  have h0 := oddGramNodesP0_spec 60
  have h1 := oddGramNodesP0_spec 61
  have h2 := evenGramNodesP0_spec 60
  have h3 := evenGramNodesP0_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N30 : slot 128 (25 * (25 + 1)) (oddOut 0 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 30) = 1 := by
  rw [gramOutP0N30.1, gramOutP0N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `0`, odd sector. -/
def oddOutLitP0N31 : ℕ := precomputed% 10816 0x20e84c8bec014d09
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP0) (slot (80 * 1260) 63 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `0`, even sector. -/
def evenOutLitP0N31 : ℕ := precomputed% 6400 0x1067394bf6f4d507
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP0) (slot (80 * 1257) 63 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N31 : oddOut 0 31 = oddOutLitP0N31 ∧
    evenOut 0 31 = evenOutLitP0N31 := by
  have h0 := oddGramNodesP0_spec 62
  have h1 := oddGramNodesP0_spec 63
  have h2 := evenGramNodesP0_spec 62
  have h3 := evenGramNodesP0_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N31 : slot 128 (25 * (25 + 1)) (oddOut 0 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 31) = 1 := by
  rw [gramOutP0N31.1, gramOutP0N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B7 : ℕ := precomputed% 20800 0x03eb2e541fb8eb49
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 28 : ℤ) * pairsWide 650 oddOutLitP0N28)
      ((gramNodeWeight 0 29 : ℤ) * pairsWide 650 oddOutLitP0N29))
      ((gramNodeWeight 0 30 : ℤ) * pairsWide 650 oddOutLitP0N30))
      ((gramNodeWeight 0 31 : ℤ) * pairsWide 650 oddOutLitP0N31))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B7 : (oddSumLitP0B7 : ℤ) =
    (gramNodeWeight 0 28 : ℤ) * pairsWide 650 (oddOut 0 28) +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 650 (oddOut 0 29) +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 650 (oddOut 0 30) +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 650 (oddOut 0 31) + zBias 256 650 := by
  rw [gramOutP0N28.1, gramOutP0N29.1, gramOutP0N30.1, gramOutP0N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B7 : ℕ := precomputed% 12160 0xa3b54c84d17dc2f2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 28 : ℤ) * pairsWide 380 evenOutLitP0N28)
      ((gramNodeWeight 0 29 : ℤ) * pairsWide 380 evenOutLitP0N29))
      ((gramNodeWeight 0 30 : ℤ) * pairsWide 380 evenOutLitP0N30))
      ((gramNodeWeight 0 31 : ℤ) * pairsWide 380 evenOutLitP0N31))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B7 : (evenSumLitP0B7 : ℤ) =
    (gramNodeWeight 0 28 : ℤ) * pairsWide 380 (evenOut 0 28) +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 380 (evenOut 0 29) +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 380 (evenOut 0 30) +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 380 (evenOut 0 31) + zBias 256 380 := by
  rw [gramOutP0N28.2, gramOutP0N29.2, gramOutP0N30.2, gramOutP0N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
