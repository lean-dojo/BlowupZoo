/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `36`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `36`, odd sector. -/
def oddOutLitP36N24 : ℕ := precomputed% 10816 0xbf91246ab5517102
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP36) (slot (80 * 1260) 49 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `36`, even sector. -/
def evenOutLitP36N24 : ℕ := precomputed% 6400 0x5107cb3a0cc6f58d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP36) (slot (80 * 1257) 49 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N24 : oddOut 36 24 = oddOutLitP36N24 ∧
    evenOut 36 24 = evenOutLitP36N24 := by
  have h0 := oddGramNodesP36_spec 48
  have h1 := oddGramNodesP36_spec 49
  have h2 := evenGramNodesP36_spec 48
  have h3 := evenGramNodesP36_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N24 : slot 128 (25 * (25 + 1)) (oddOut 36 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 24) = 1 := by
  rw [gramOutP36N24.1, gramOutP36N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `36`, odd sector. -/
def oddOutLitP36N25 : ℕ := precomputed% 10816 0x6b89104161da0e4b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP36) (slot (80 * 1260) 51 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `36`, even sector. -/
def evenOutLitP36N25 : ℕ := precomputed% 6400 0xe467ca7362bcf722
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP36) (slot (80 * 1257) 51 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N25 : oddOut 36 25 = oddOutLitP36N25 ∧
    evenOut 36 25 = evenOutLitP36N25 := by
  have h0 := oddGramNodesP36_spec 50
  have h1 := oddGramNodesP36_spec 51
  have h2 := evenGramNodesP36_spec 50
  have h3 := evenGramNodesP36_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N25 : slot 128 (25 * (25 + 1)) (oddOut 36 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 25) = 1 := by
  rw [gramOutP36N25.1, gramOutP36N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `36`, odd sector. -/
def oddOutLitP36N26 : ℕ := precomputed% 10816 0x718cf78d77656d20
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP36) (slot (80 * 1260) 53 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `36`, even sector. -/
def evenOutLitP36N26 : ℕ := precomputed% 6400 0xd1672b54e8b05fb2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP36) (slot (80 * 1257) 53 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N26 : oddOut 36 26 = oddOutLitP36N26 ∧
    evenOut 36 26 = evenOutLitP36N26 := by
  have h0 := oddGramNodesP36_spec 52
  have h1 := oddGramNodesP36_spec 53
  have h2 := evenGramNodesP36_spec 52
  have h3 := evenGramNodesP36_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N26 : slot 128 (25 * (25 + 1)) (oddOut 36 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 26) = 1 := by
  rw [gramOutP36N26.1, gramOutP36N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `36`, odd sector. -/
def oddOutLitP36N27 : ℕ := precomputed% 10816 0x1a84fb887a06f35d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP36) (slot (80 * 1260) 55 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `36`, even sector. -/
def evenOutLitP36N27 : ℕ := precomputed% 6400 0x0d6323176f452276
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP36) (slot (80 * 1257) 55 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N27 : oddOut 36 27 = oddOutLitP36N27 ∧
    evenOut 36 27 = evenOutLitP36N27 := by
  have h0 := oddGramNodesP36_spec 54
  have h1 := oddGramNodesP36_spec 55
  have h2 := evenGramNodesP36_spec 54
  have h3 := evenGramNodesP36_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N27 : slot 128 (25 * (25 + 1)) (oddOut 36 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 27) = 1 := by
  rw [gramOutP36N27.1, gramOutP36N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B6 : ℕ := precomputed% 20800 0xcb00fce0ef4defeb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 24 : ℤ) * pairsWide 650 oddOutLitP36N24)
      ((gramNodeWeight 36 25 : ℤ) * pairsWide 650 oddOutLitP36N25))
      ((gramNodeWeight 36 26 : ℤ) * pairsWide 650 oddOutLitP36N26))
      ((gramNodeWeight 36 27 : ℤ) * pairsWide 650 oddOutLitP36N27))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B6 : (oddSumLitP36B6 : ℤ) =
    (gramNodeWeight 36 24 : ℤ) * pairsWide 650 (oddOut 36 24) +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 650 (oddOut 36 25) +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 650 (oddOut 36 26) +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 650 (oddOut 36 27) + zBias 256 650 := by
  rw [gramOutP36N24.1, gramOutP36N25.1, gramOutP36N26.1, gramOutP36N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B6 : ℕ := precomputed% 12160 0x29614424f366b2bb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 24 : ℤ) * pairsWide 380 evenOutLitP36N24)
      ((gramNodeWeight 36 25 : ℤ) * pairsWide 380 evenOutLitP36N25))
      ((gramNodeWeight 36 26 : ℤ) * pairsWide 380 evenOutLitP36N26))
      ((gramNodeWeight 36 27 : ℤ) * pairsWide 380 evenOutLitP36N27))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B6 : (evenSumLitP36B6 : ℤ) =
    (gramNodeWeight 36 24 : ℤ) * pairsWide 380 (evenOut 36 24) +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 380 (evenOut 36 25) +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 380 (evenOut 36 26) +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 380 (evenOut 36 27) + zBias 256 380 := by
  rw [gramOutP36N24.2, gramOutP36N25.2, gramOutP36N26.2, gramOutP36N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `36`, odd sector. -/
def oddOutLitP36N28 : ℕ := precomputed% 10816 0xea772c7875d8f777
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP36) (slot (80 * 1260) 57 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `36`, even sector. -/
def evenOutLitP36N28 : ℕ := precomputed% 6400 0xe6d2624bf3b6053e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP36) (slot (80 * 1257) 57 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N28 : oddOut 36 28 = oddOutLitP36N28 ∧
    evenOut 36 28 = evenOutLitP36N28 := by
  have h0 := oddGramNodesP36_spec 56
  have h1 := oddGramNodesP36_spec 57
  have h2 := evenGramNodesP36_spec 56
  have h3 := evenGramNodesP36_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N28 : slot 128 (25 * (25 + 1)) (oddOut 36 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 28) = 1 := by
  rw [gramOutP36N28.1, gramOutP36N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `36`, odd sector. -/
def oddOutLitP36N29 : ℕ := precomputed% 10816 0x6708c5f8154ff08b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP36) (slot (80 * 1260) 59 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `36`, even sector. -/
def evenOutLitP36N29 : ℕ := precomputed% 6400 0x52f0b33e769601de
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP36) (slot (80 * 1257) 59 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N29 : oddOut 36 29 = oddOutLitP36N29 ∧
    evenOut 36 29 = evenOutLitP36N29 := by
  have h0 := oddGramNodesP36_spec 58
  have h1 := oddGramNodesP36_spec 59
  have h2 := evenGramNodesP36_spec 58
  have h3 := evenGramNodesP36_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N29 : slot 128 (25 * (25 + 1)) (oddOut 36 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 29) = 1 := by
  rw [gramOutP36N29.1, gramOutP36N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `36`, odd sector. -/
def oddOutLitP36N30 : ℕ := precomputed% 10816 0xd749b6faafc01c3b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP36) (slot (80 * 1260) 61 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `36`, even sector. -/
def evenOutLitP36N30 : ℕ := precomputed% 6400 0xca2bf89ce24e8468
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP36) (slot (80 * 1257) 61 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N30 : oddOut 36 30 = oddOutLitP36N30 ∧
    evenOut 36 30 = evenOutLitP36N30 := by
  have h0 := oddGramNodesP36_spec 60
  have h1 := oddGramNodesP36_spec 61
  have h2 := evenGramNodesP36_spec 60
  have h3 := evenGramNodesP36_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N30 : slot 128 (25 * (25 + 1)) (oddOut 36 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 30) = 1 := by
  rw [gramOutP36N30.1, gramOutP36N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `36`, odd sector. -/
def oddOutLitP36N31 : ℕ := precomputed% 10816 0x67c7d60581eb8aa7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP36) (slot (80 * 1260) 63 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `36`, even sector. -/
def evenOutLitP36N31 : ℕ := precomputed% 6400 0x7b88098eb6c69a09
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP36) (slot (80 * 1257) 63 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N31 : oddOut 36 31 = oddOutLitP36N31 ∧
    evenOut 36 31 = evenOutLitP36N31 := by
  have h0 := oddGramNodesP36_spec 62
  have h1 := oddGramNodesP36_spec 63
  have h2 := evenGramNodesP36_spec 62
  have h3 := evenGramNodesP36_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N31 : slot 128 (25 * (25 + 1)) (oddOut 36 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 31) = 1 := by
  rw [gramOutP36N31.1, gramOutP36N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B7 : ℕ := precomputed% 20800 0x720a007aeb19278b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 28 : ℤ) * pairsWide 650 oddOutLitP36N28)
      ((gramNodeWeight 36 29 : ℤ) * pairsWide 650 oddOutLitP36N29))
      ((gramNodeWeight 36 30 : ℤ) * pairsWide 650 oddOutLitP36N30))
      ((gramNodeWeight 36 31 : ℤ) * pairsWide 650 oddOutLitP36N31))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B7 : (oddSumLitP36B7 : ℤ) =
    (gramNodeWeight 36 28 : ℤ) * pairsWide 650 (oddOut 36 28) +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 650 (oddOut 36 29) +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 650 (oddOut 36 30) +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 650 (oddOut 36 31) + zBias 256 650 := by
  rw [gramOutP36N28.1, gramOutP36N29.1, gramOutP36N30.1, gramOutP36N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B7 : ℕ := precomputed% 12160 0x81f02e9c6f946f03
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 28 : ℤ) * pairsWide 380 evenOutLitP36N28)
      ((gramNodeWeight 36 29 : ℤ) * pairsWide 380 evenOutLitP36N29))
      ((gramNodeWeight 36 30 : ℤ) * pairsWide 380 evenOutLitP36N30))
      ((gramNodeWeight 36 31 : ℤ) * pairsWide 380 evenOutLitP36N31))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B7 : (evenSumLitP36B7 : ℤ) =
    (gramNodeWeight 36 28 : ℤ) * pairsWide 380 (evenOut 36 28) +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 380 (evenOut 36 29) +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 380 (evenOut 36 30) +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 380 (evenOut 36 31) + zBias 256 380 := by
  rw [gramOutP36N28.2, gramOutP36N29.2, gramOutP36N30.2, gramOutP36N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
