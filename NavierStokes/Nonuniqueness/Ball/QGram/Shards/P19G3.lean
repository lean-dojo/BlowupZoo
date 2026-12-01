/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `19`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `19`, odd sector. -/
def oddOutLitP19N24 : ℕ := precomputed% 10816 0xcaca4675e743e3cc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP19) (slot (80 * 1260) 49 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `19`, even sector. -/
def evenOutLitP19N24 : ℕ := precomputed% 6400 0x3a5777d5c5e4703d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP19) (slot (80 * 1257) 49 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N24 : oddOut 19 24 = oddOutLitP19N24 ∧
    evenOut 19 24 = evenOutLitP19N24 := by
  have h0 := oddGramNodesP19_spec 48
  have h1 := oddGramNodesP19_spec 49
  have h2 := evenGramNodesP19_spec 48
  have h3 := evenGramNodesP19_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N24 : slot 128 (25 * (25 + 1)) (oddOut 19 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 24) = 1 := by
  rw [gramOutP19N24.1, gramOutP19N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `19`, odd sector. -/
def oddOutLitP19N25 : ℕ := precomputed% 10816 0xbd9e8b0f33b1504a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP19) (slot (80 * 1260) 51 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `19`, even sector. -/
def evenOutLitP19N25 : ℕ := precomputed% 6400 0xf805fb79fd1cd9eb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP19) (slot (80 * 1257) 51 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N25 : oddOut 19 25 = oddOutLitP19N25 ∧
    evenOut 19 25 = evenOutLitP19N25 := by
  have h0 := oddGramNodesP19_spec 50
  have h1 := oddGramNodesP19_spec 51
  have h2 := evenGramNodesP19_spec 50
  have h3 := evenGramNodesP19_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N25 : slot 128 (25 * (25 + 1)) (oddOut 19 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 25) = 1 := by
  rw [gramOutP19N25.1, gramOutP19N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `19`, odd sector. -/
def oddOutLitP19N26 : ℕ := precomputed% 10816 0xb4136ad4e1afcf0c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP19) (slot (80 * 1260) 53 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `19`, even sector. -/
def evenOutLitP19N26 : ℕ := precomputed% 6400 0x74be711051707826
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP19) (slot (80 * 1257) 53 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N26 : oddOut 19 26 = oddOutLitP19N26 ∧
    evenOut 19 26 = evenOutLitP19N26 := by
  have h0 := oddGramNodesP19_spec 52
  have h1 := oddGramNodesP19_spec 53
  have h2 := evenGramNodesP19_spec 52
  have h3 := evenGramNodesP19_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N26 : slot 128 (25 * (25 + 1)) (oddOut 19 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 26) = 1 := by
  rw [gramOutP19N26.1, gramOutP19N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `19`, odd sector. -/
def oddOutLitP19N27 : ℕ := precomputed% 10816 0x651ab46bb1c0751e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP19) (slot (80 * 1260) 55 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `19`, even sector. -/
def evenOutLitP19N27 : ℕ := precomputed% 6400 0x04a1d1342d70bc29
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP19) (slot (80 * 1257) 55 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N27 : oddOut 19 27 = oddOutLitP19N27 ∧
    evenOut 19 27 = evenOutLitP19N27 := by
  have h0 := oddGramNodesP19_spec 54
  have h1 := oddGramNodesP19_spec 55
  have h2 := evenGramNodesP19_spec 54
  have h3 := evenGramNodesP19_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N27 : slot 128 (25 * (25 + 1)) (oddOut 19 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 27) = 1 := by
  rw [gramOutP19N27.1, gramOutP19N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B6 : ℕ := precomputed% 20800 0x78a400846f01367f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 24 : ℤ) * pairsWide 650 oddOutLitP19N24)
      ((gramNodeWeight 19 25 : ℤ) * pairsWide 650 oddOutLitP19N25))
      ((gramNodeWeight 19 26 : ℤ) * pairsWide 650 oddOutLitP19N26))
      ((gramNodeWeight 19 27 : ℤ) * pairsWide 650 oddOutLitP19N27))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B6 : (oddSumLitP19B6 : ℤ) =
    (gramNodeWeight 19 24 : ℤ) * pairsWide 650 (oddOut 19 24) +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 650 (oddOut 19 25) +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 650 (oddOut 19 26) +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 650 (oddOut 19 27) + zBias 256 650 := by
  rw [gramOutP19N24.1, gramOutP19N25.1, gramOutP19N26.1, gramOutP19N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B6 : ℕ := precomputed% 12160 0xf1946141a5ff6569
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 24 : ℤ) * pairsWide 380 evenOutLitP19N24)
      ((gramNodeWeight 19 25 : ℤ) * pairsWide 380 evenOutLitP19N25))
      ((gramNodeWeight 19 26 : ℤ) * pairsWide 380 evenOutLitP19N26))
      ((gramNodeWeight 19 27 : ℤ) * pairsWide 380 evenOutLitP19N27))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B6 : (evenSumLitP19B6 : ℤ) =
    (gramNodeWeight 19 24 : ℤ) * pairsWide 380 (evenOut 19 24) +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 380 (evenOut 19 25) +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 380 (evenOut 19 26) +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 380 (evenOut 19 27) + zBias 256 380 := by
  rw [gramOutP19N24.2, gramOutP19N25.2, gramOutP19N26.2, gramOutP19N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `19`, odd sector. -/
def oddOutLitP19N28 : ℕ := precomputed% 10816 0x6e3c35025ea20ee3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP19) (slot (80 * 1260) 57 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `19`, even sector. -/
def evenOutLitP19N28 : ℕ := precomputed% 6400 0x001b719beaf497c1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP19) (slot (80 * 1257) 57 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N28 : oddOut 19 28 = oddOutLitP19N28 ∧
    evenOut 19 28 = evenOutLitP19N28 := by
  have h0 := oddGramNodesP19_spec 56
  have h1 := oddGramNodesP19_spec 57
  have h2 := evenGramNodesP19_spec 56
  have h3 := evenGramNodesP19_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N28 : slot 128 (25 * (25 + 1)) (oddOut 19 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 28) = 1 := by
  rw [gramOutP19N28.1, gramOutP19N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `19`, odd sector. -/
def oddOutLitP19N29 : ℕ := precomputed% 10816 0x8753688d6b555e8d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP19) (slot (80 * 1260) 59 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `19`, even sector. -/
def evenOutLitP19N29 : ℕ := precomputed% 6400 0xa83f09f6cfa83227
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP19) (slot (80 * 1257) 59 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N29 : oddOut 19 29 = oddOutLitP19N29 ∧
    evenOut 19 29 = evenOutLitP19N29 := by
  have h0 := oddGramNodesP19_spec 58
  have h1 := oddGramNodesP19_spec 59
  have h2 := evenGramNodesP19_spec 58
  have h3 := evenGramNodesP19_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N29 : slot 128 (25 * (25 + 1)) (oddOut 19 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 29) = 1 := by
  rw [gramOutP19N29.1, gramOutP19N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `19`, odd sector. -/
def oddOutLitP19N30 : ℕ := precomputed% 10816 0xd659283e5680b508
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP19) (slot (80 * 1260) 61 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `19`, even sector. -/
def evenOutLitP19N30 : ℕ := precomputed% 6400 0x0d6d304f62253a67
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP19) (slot (80 * 1257) 61 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N30 : oddOut 19 30 = oddOutLitP19N30 ∧
    evenOut 19 30 = evenOutLitP19N30 := by
  have h0 := oddGramNodesP19_spec 60
  have h1 := oddGramNodesP19_spec 61
  have h2 := evenGramNodesP19_spec 60
  have h3 := evenGramNodesP19_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N30 : slot 128 (25 * (25 + 1)) (oddOut 19 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 30) = 1 := by
  rw [gramOutP19N30.1, gramOutP19N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `19`, odd sector. -/
def oddOutLitP19N31 : ℕ := precomputed% 10816 0x27f756522733325c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP19) (slot (80 * 1260) 63 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `19`, even sector. -/
def evenOutLitP19N31 : ℕ := precomputed% 6400 0x728c69312c789f63
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP19) (slot (80 * 1257) 63 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N31 : oddOut 19 31 = oddOutLitP19N31 ∧
    evenOut 19 31 = evenOutLitP19N31 := by
  have h0 := oddGramNodesP19_spec 62
  have h1 := oddGramNodesP19_spec 63
  have h2 := evenGramNodesP19_spec 62
  have h3 := evenGramNodesP19_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N31 : slot 128 (25 * (25 + 1)) (oddOut 19 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 31) = 1 := by
  rw [gramOutP19N31.1, gramOutP19N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B7 : ℕ := precomputed% 20800 0x9a29a7bb527aafb1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 28 : ℤ) * pairsWide 650 oddOutLitP19N28)
      ((gramNodeWeight 19 29 : ℤ) * pairsWide 650 oddOutLitP19N29))
      ((gramNodeWeight 19 30 : ℤ) * pairsWide 650 oddOutLitP19N30))
      ((gramNodeWeight 19 31 : ℤ) * pairsWide 650 oddOutLitP19N31))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B7 : (oddSumLitP19B7 : ℤ) =
    (gramNodeWeight 19 28 : ℤ) * pairsWide 650 (oddOut 19 28) +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 650 (oddOut 19 29) +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 650 (oddOut 19 30) +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 650 (oddOut 19 31) + zBias 256 650 := by
  rw [gramOutP19N28.1, gramOutP19N29.1, gramOutP19N30.1, gramOutP19N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B7 : ℕ := precomputed% 12160 0x2bf7d7c59beafdbb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 28 : ℤ) * pairsWide 380 evenOutLitP19N28)
      ((gramNodeWeight 19 29 : ℤ) * pairsWide 380 evenOutLitP19N29))
      ((gramNodeWeight 19 30 : ℤ) * pairsWide 380 evenOutLitP19N30))
      ((gramNodeWeight 19 31 : ℤ) * pairsWide 380 evenOutLitP19N31))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B7 : (evenSumLitP19B7 : ℤ) =
    (gramNodeWeight 19 28 : ℤ) * pairsWide 380 (evenOut 19 28) +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 380 (evenOut 19 29) +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 380 (evenOut 19 30) +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 380 (evenOut 19 31) + zBias 256 380 := by
  rw [gramOutP19N28.2, gramOutP19N29.2, gramOutP19N30.2, gramOutP19N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
