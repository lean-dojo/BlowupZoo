/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `2`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `2`, odd sector. -/
def oddOutLitP2N24 : ℕ := precomputed% 10816 0x43caf40b48249514
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP2) (slot (80 * 1260) 49 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `2`, even sector. -/
def evenOutLitP2N24 : ℕ := precomputed% 6400 0x69065a2bd59774e0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP2) (slot (80 * 1257) 49 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N24 : oddOut 2 24 = oddOutLitP2N24 ∧
    evenOut 2 24 = evenOutLitP2N24 := by
  have h0 := oddGramNodesP2_spec 48
  have h1 := oddGramNodesP2_spec 49
  have h2 := evenGramNodesP2_spec 48
  have h3 := evenGramNodesP2_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N24 : slot 128 (25 * (25 + 1)) (oddOut 2 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 24) = 1 := by
  rw [gramOutP2N24.1, gramOutP2N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `2`, odd sector. -/
def oddOutLitP2N25 : ℕ := precomputed% 10816 0x1ee4be5d75eb3cf5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP2) (slot (80 * 1260) 51 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `2`, even sector. -/
def evenOutLitP2N25 : ℕ := precomputed% 6400 0xa297c6cc73a226b1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP2) (slot (80 * 1257) 51 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N25 : oddOut 2 25 = oddOutLitP2N25 ∧
    evenOut 2 25 = evenOutLitP2N25 := by
  have h0 := oddGramNodesP2_spec 50
  have h1 := oddGramNodesP2_spec 51
  have h2 := evenGramNodesP2_spec 50
  have h3 := evenGramNodesP2_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N25 : slot 128 (25 * (25 + 1)) (oddOut 2 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 25) = 1 := by
  rw [gramOutP2N25.1, gramOutP2N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `2`, odd sector. -/
def oddOutLitP2N26 : ℕ := precomputed% 10816 0x1b217b5bd16e8574
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP2) (slot (80 * 1260) 53 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `2`, even sector. -/
def evenOutLitP2N26 : ℕ := precomputed% 6400 0xd313641fafc5d774
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP2) (slot (80 * 1257) 53 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N26 : oddOut 2 26 = oddOutLitP2N26 ∧
    evenOut 2 26 = evenOutLitP2N26 := by
  have h0 := oddGramNodesP2_spec 52
  have h1 := oddGramNodesP2_spec 53
  have h2 := evenGramNodesP2_spec 52
  have h3 := evenGramNodesP2_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N26 : slot 128 (25 * (25 + 1)) (oddOut 2 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 26) = 1 := by
  rw [gramOutP2N26.1, gramOutP2N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `2`, odd sector. -/
def oddOutLitP2N27 : ℕ := precomputed% 10816 0x0d6fb727bfe84195
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP2) (slot (80 * 1260) 55 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `2`, even sector. -/
def evenOutLitP2N27 : ℕ := precomputed% 6400 0x443ff0d17de3a657
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP2) (slot (80 * 1257) 55 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N27 : oddOut 2 27 = oddOutLitP2N27 ∧
    evenOut 2 27 = evenOutLitP2N27 := by
  have h0 := oddGramNodesP2_spec 54
  have h1 := oddGramNodesP2_spec 55
  have h2 := evenGramNodesP2_spec 54
  have h3 := evenGramNodesP2_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N27 : slot 128 (25 * (25 + 1)) (oddOut 2 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 27) = 1 := by
  rw [gramOutP2N27.1, gramOutP2N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `2`, odd sector, plus the
bias. -/
def oddSumLitP2B6 : ℕ := precomputed% 20800 0xaa0c9316884e2016
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 24 : ℤ) * pairsWide 650 oddOutLitP2N24)
      ((gramNodeWeight 2 25 : ℤ) * pairsWide 650 oddOutLitP2N25))
      ((gramNodeWeight 2 26 : ℤ) * pairsWide 650 oddOutLitP2N26))
      ((gramNodeWeight 2 27 : ℤ) * pairsWide 650 oddOutLitP2N27))
    (zBias 256 650)))

/-- On panel `2`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP2B6 : (oddSumLitP2B6 : ℤ) =
    (gramNodeWeight 2 24 : ℤ) * pairsWide 650 (oddOut 2 24) +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 650 (oddOut 2 25) +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 650 (oddOut 2 26) +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 650 (oddOut 2 27) + zBias 256 650 := by
  rw [gramOutP2N24.1, gramOutP2N25.1, gramOutP2N26.1, gramOutP2N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `2`, even sector, plus the
bias. -/
def evenSumLitP2B6 : ℕ := precomputed% 12160 0x848ba74cf7d4efa8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 24 : ℤ) * pairsWide 380 evenOutLitP2N24)
      ((gramNodeWeight 2 25 : ℤ) * pairsWide 380 evenOutLitP2N25))
      ((gramNodeWeight 2 26 : ℤ) * pairsWide 380 evenOutLitP2N26))
      ((gramNodeWeight 2 27 : ℤ) * pairsWide 380 evenOutLitP2N27))
    (zBias 256 380)))

/-- On panel `2`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP2B6 : (evenSumLitP2B6 : ℤ) =
    (gramNodeWeight 2 24 : ℤ) * pairsWide 380 (evenOut 2 24) +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 380 (evenOut 2 25) +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 380 (evenOut 2 26) +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 380 (evenOut 2 27) + zBias 256 380 := by
  rw [gramOutP2N24.2, gramOutP2N25.2, gramOutP2N26.2, gramOutP2N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `2`, odd sector. -/
def oddOutLitP2N28 : ℕ := precomputed% 10816 0x0247db935a1c1b2c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP2) (slot (80 * 1260) 57 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `2`, even sector. -/
def evenOutLitP2N28 : ℕ := precomputed% 6400 0x36bcdeacc48684c2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP2) (slot (80 * 1257) 57 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N28 : oddOut 2 28 = oddOutLitP2N28 ∧
    evenOut 2 28 = evenOutLitP2N28 := by
  have h0 := oddGramNodesP2_spec 56
  have h1 := oddGramNodesP2_spec 57
  have h2 := evenGramNodesP2_spec 56
  have h3 := evenGramNodesP2_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N28 : slot 128 (25 * (25 + 1)) (oddOut 2 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 28) = 1 := by
  rw [gramOutP2N28.1, gramOutP2N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `2`, odd sector. -/
def oddOutLitP2N29 : ℕ := precomputed% 10816 0x4c1073f8ec0cd4e9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP2) (slot (80 * 1260) 59 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `2`, even sector. -/
def evenOutLitP2N29 : ℕ := precomputed% 6400 0x3a5eb520a6e70c13
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP2) (slot (80 * 1257) 59 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N29 : oddOut 2 29 = oddOutLitP2N29 ∧
    evenOut 2 29 = evenOutLitP2N29 := by
  have h0 := oddGramNodesP2_spec 58
  have h1 := oddGramNodesP2_spec 59
  have h2 := evenGramNodesP2_spec 58
  have h3 := evenGramNodesP2_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N29 : slot 128 (25 * (25 + 1)) (oddOut 2 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 29) = 1 := by
  rw [gramOutP2N29.1, gramOutP2N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `2`, odd sector. -/
def oddOutLitP2N30 : ℕ := precomputed% 10816 0x3dbb89e9859b4112
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP2) (slot (80 * 1260) 61 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `2`, even sector. -/
def evenOutLitP2N30 : ℕ := precomputed% 6400 0x2d5da515e50452ad
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP2) (slot (80 * 1257) 61 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N30 : oddOut 2 30 = oddOutLitP2N30 ∧
    evenOut 2 30 = evenOutLitP2N30 := by
  have h0 := oddGramNodesP2_spec 60
  have h1 := oddGramNodesP2_spec 61
  have h2 := evenGramNodesP2_spec 60
  have h3 := evenGramNodesP2_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N30 : slot 128 (25 * (25 + 1)) (oddOut 2 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 30) = 1 := by
  rw [gramOutP2N30.1, gramOutP2N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `2`, odd sector. -/
def oddOutLitP2N31 : ℕ := precomputed% 10816 0x0df2865155b278c1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP2) (slot (80 * 1260) 63 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `2`, even sector. -/
def evenOutLitP2N31 : ℕ := precomputed% 6400 0x07d7a6db448304f2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP2) (slot (80 * 1257) 63 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N31 : oddOut 2 31 = oddOutLitP2N31 ∧
    evenOut 2 31 = evenOutLitP2N31 := by
  have h0 := oddGramNodesP2_spec 62
  have h1 := oddGramNodesP2_spec 63
  have h2 := evenGramNodesP2_spec 62
  have h3 := evenGramNodesP2_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N31 : slot 128 (25 * (25 + 1)) (oddOut 2 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 31) = 1 := by
  rw [gramOutP2N31.1, gramOutP2N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `2`, odd sector, plus the
bias. -/
def oddSumLitP2B7 : ℕ := precomputed% 20800 0x0d2fbdc7fd1d275f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 28 : ℤ) * pairsWide 650 oddOutLitP2N28)
      ((gramNodeWeight 2 29 : ℤ) * pairsWide 650 oddOutLitP2N29))
      ((gramNodeWeight 2 30 : ℤ) * pairsWide 650 oddOutLitP2N30))
      ((gramNodeWeight 2 31 : ℤ) * pairsWide 650 oddOutLitP2N31))
    (zBias 256 650)))

/-- On panel `2`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP2B7 : (oddSumLitP2B7 : ℤ) =
    (gramNodeWeight 2 28 : ℤ) * pairsWide 650 (oddOut 2 28) +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 650 (oddOut 2 29) +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 650 (oddOut 2 30) +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 650 (oddOut 2 31) + zBias 256 650 := by
  rw [gramOutP2N28.1, gramOutP2N29.1, gramOutP2N30.1, gramOutP2N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `2`, even sector, plus the
bias. -/
def evenSumLitP2B7 : ℕ := precomputed% 12160 0xf3ffb5da91319069
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 28 : ℤ) * pairsWide 380 evenOutLitP2N28)
      ((gramNodeWeight 2 29 : ℤ) * pairsWide 380 evenOutLitP2N29))
      ((gramNodeWeight 2 30 : ℤ) * pairsWide 380 evenOutLitP2N30))
      ((gramNodeWeight 2 31 : ℤ) * pairsWide 380 evenOutLitP2N31))
    (zBias 256 380)))

/-- On panel `2`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP2B7 : (evenSumLitP2B7 : ℤ) =
    (gramNodeWeight 2 28 : ℤ) * pairsWide 380 (evenOut 2 28) +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 380 (evenOut 2 29) +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 380 (evenOut 2 30) +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 380 (evenOut 2 31) + zBias 256 380 := by
  rw [gramOutP2N28.2, gramOutP2N29.2, gramOutP2N30.2, gramOutP2N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
