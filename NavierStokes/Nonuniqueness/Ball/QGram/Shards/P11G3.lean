/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `11`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `11`, odd sector. -/
def oddOutLitP11N24 : ℕ := precomputed% 10816 0xa9b926d45f52e235
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP11) (slot (80 * 1260) 49 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `11`, even sector. -/
def evenOutLitP11N24 : ℕ := precomputed% 6400 0x4ce9cc281f05c6c6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP11) (slot (80 * 1257) 49 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N24 : oddOut 11 24 = oddOutLitP11N24 ∧
    evenOut 11 24 = evenOutLitP11N24 := by
  have h0 := oddGramNodesP11_spec 48
  have h1 := oddGramNodesP11_spec 49
  have h2 := evenGramNodesP11_spec 48
  have h3 := evenGramNodesP11_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N24 : slot 128 (25 * (25 + 1)) (oddOut 11 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 24) = 1 := by
  rw [gramOutP11N24.1, gramOutP11N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `11`, odd sector. -/
def oddOutLitP11N25 : ℕ := precomputed% 10816 0xd0baaa80d4b54fae
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP11) (slot (80 * 1260) 51 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `11`, even sector. -/
def evenOutLitP11N25 : ℕ := precomputed% 6400 0x6d124b70b707aa95
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP11) (slot (80 * 1257) 51 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N25 : oddOut 11 25 = oddOutLitP11N25 ∧
    evenOut 11 25 = evenOutLitP11N25 := by
  have h0 := oddGramNodesP11_spec 50
  have h1 := oddGramNodesP11_spec 51
  have h2 := evenGramNodesP11_spec 50
  have h3 := evenGramNodesP11_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N25 : slot 128 (25 * (25 + 1)) (oddOut 11 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 25) = 1 := by
  rw [gramOutP11N25.1, gramOutP11N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `11`, odd sector. -/
def oddOutLitP11N26 : ℕ := precomputed% 10816 0x2a99b5002923a33b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP11) (slot (80 * 1260) 53 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `11`, even sector. -/
def evenOutLitP11N26 : ℕ := precomputed% 6400 0xd4f0fa8581aa4a1b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP11) (slot (80 * 1257) 53 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N26 : oddOut 11 26 = oddOutLitP11N26 ∧
    evenOut 11 26 = evenOutLitP11N26 := by
  have h0 := oddGramNodesP11_spec 52
  have h1 := oddGramNodesP11_spec 53
  have h2 := evenGramNodesP11_spec 52
  have h3 := evenGramNodesP11_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N26 : slot 128 (25 * (25 + 1)) (oddOut 11 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 26) = 1 := by
  rw [gramOutP11N26.1, gramOutP11N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `11`, odd sector. -/
def oddOutLitP11N27 : ℕ := precomputed% 10816 0x5bb1d2650c1b49dc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP11) (slot (80 * 1260) 55 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `11`, even sector. -/
def evenOutLitP11N27 : ℕ := precomputed% 6400 0xd2467d425c2b4c54
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP11) (slot (80 * 1257) 55 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N27 : oddOut 11 27 = oddOutLitP11N27 ∧
    evenOut 11 27 = evenOutLitP11N27 := by
  have h0 := oddGramNodesP11_spec 54
  have h1 := oddGramNodesP11_spec 55
  have h2 := evenGramNodesP11_spec 54
  have h3 := evenGramNodesP11_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N27 : slot 128 (25 * (25 + 1)) (oddOut 11 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 27) = 1 := by
  rw [gramOutP11N27.1, gramOutP11N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B6 : ℕ := precomputed% 20800 0x86ef9e2f2e523c8f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 24 : ℤ) * pairsWide 650 oddOutLitP11N24)
      ((gramNodeWeight 11 25 : ℤ) * pairsWide 650 oddOutLitP11N25))
      ((gramNodeWeight 11 26 : ℤ) * pairsWide 650 oddOutLitP11N26))
      ((gramNodeWeight 11 27 : ℤ) * pairsWide 650 oddOutLitP11N27))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B6 : (oddSumLitP11B6 : ℤ) =
    (gramNodeWeight 11 24 : ℤ) * pairsWide 650 (oddOut 11 24) +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 650 (oddOut 11 25) +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 650 (oddOut 11 26) +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 650 (oddOut 11 27) + zBias 256 650 := by
  rw [gramOutP11N24.1, gramOutP11N25.1, gramOutP11N26.1, gramOutP11N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B6 : ℕ := precomputed% 12160 0x68ecdff58d8f03b0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 24 : ℤ) * pairsWide 380 evenOutLitP11N24)
      ((gramNodeWeight 11 25 : ℤ) * pairsWide 380 evenOutLitP11N25))
      ((gramNodeWeight 11 26 : ℤ) * pairsWide 380 evenOutLitP11N26))
      ((gramNodeWeight 11 27 : ℤ) * pairsWide 380 evenOutLitP11N27))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B6 : (evenSumLitP11B6 : ℤ) =
    (gramNodeWeight 11 24 : ℤ) * pairsWide 380 (evenOut 11 24) +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 380 (evenOut 11 25) +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 380 (evenOut 11 26) +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 380 (evenOut 11 27) + zBias 256 380 := by
  rw [gramOutP11N24.2, gramOutP11N25.2, gramOutP11N26.2, gramOutP11N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `11`, odd sector. -/
def oddOutLitP11N28 : ℕ := precomputed% 10816 0x57ef82ba7ff2a976
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP11) (slot (80 * 1260) 57 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `11`, even sector. -/
def evenOutLitP11N28 : ℕ := precomputed% 6400 0xbba461f0eff5b90e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP11) (slot (80 * 1257) 57 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N28 : oddOut 11 28 = oddOutLitP11N28 ∧
    evenOut 11 28 = evenOutLitP11N28 := by
  have h0 := oddGramNodesP11_spec 56
  have h1 := oddGramNodesP11_spec 57
  have h2 := evenGramNodesP11_spec 56
  have h3 := evenGramNodesP11_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N28 : slot 128 (25 * (25 + 1)) (oddOut 11 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 28) = 1 := by
  rw [gramOutP11N28.1, gramOutP11N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `11`, odd sector. -/
def oddOutLitP11N29 : ℕ := precomputed% 10816 0xd3674ab3258e7e39
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP11) (slot (80 * 1260) 59 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `11`, even sector. -/
def evenOutLitP11N29 : ℕ := precomputed% 6400 0x7db9517ace1c43e4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP11) (slot (80 * 1257) 59 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N29 : oddOut 11 29 = oddOutLitP11N29 ∧
    evenOut 11 29 = evenOutLitP11N29 := by
  have h0 := oddGramNodesP11_spec 58
  have h1 := oddGramNodesP11_spec 59
  have h2 := evenGramNodesP11_spec 58
  have h3 := evenGramNodesP11_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N29 : slot 128 (25 * (25 + 1)) (oddOut 11 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 29) = 1 := by
  rw [gramOutP11N29.1, gramOutP11N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `11`, odd sector. -/
def oddOutLitP11N30 : ℕ := precomputed% 10816 0xb01bfee916a8876d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP11) (slot (80 * 1260) 61 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `11`, even sector. -/
def evenOutLitP11N30 : ℕ := precomputed% 6400 0xaa7c5ce25565dc3f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP11) (slot (80 * 1257) 61 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N30 : oddOut 11 30 = oddOutLitP11N30 ∧
    evenOut 11 30 = evenOutLitP11N30 := by
  have h0 := oddGramNodesP11_spec 60
  have h1 := oddGramNodesP11_spec 61
  have h2 := evenGramNodesP11_spec 60
  have h3 := evenGramNodesP11_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N30 : slot 128 (25 * (25 + 1)) (oddOut 11 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 30) = 1 := by
  rw [gramOutP11N30.1, gramOutP11N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `11`, odd sector. -/
def oddOutLitP11N31 : ℕ := precomputed% 10816 0xd3a08f20ddeb6db0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP11) (slot (80 * 1260) 63 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `11`, even sector. -/
def evenOutLitP11N31 : ℕ := precomputed% 6400 0x3359a0d9a05b67a4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP11) (slot (80 * 1257) 63 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N31 : oddOut 11 31 = oddOutLitP11N31 ∧
    evenOut 11 31 = evenOutLitP11N31 := by
  have h0 := oddGramNodesP11_spec 62
  have h1 := oddGramNodesP11_spec 63
  have h2 := evenGramNodesP11_spec 62
  have h3 := evenGramNodesP11_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N31 : slot 128 (25 * (25 + 1)) (oddOut 11 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 31) = 1 := by
  rw [gramOutP11N31.1, gramOutP11N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B7 : ℕ := precomputed% 20800 0x0df9f25b76fd229e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 28 : ℤ) * pairsWide 650 oddOutLitP11N28)
      ((gramNodeWeight 11 29 : ℤ) * pairsWide 650 oddOutLitP11N29))
      ((gramNodeWeight 11 30 : ℤ) * pairsWide 650 oddOutLitP11N30))
      ((gramNodeWeight 11 31 : ℤ) * pairsWide 650 oddOutLitP11N31))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B7 : (oddSumLitP11B7 : ℤ) =
    (gramNodeWeight 11 28 : ℤ) * pairsWide 650 (oddOut 11 28) +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 650 (oddOut 11 29) +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 650 (oddOut 11 30) +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 650 (oddOut 11 31) + zBias 256 650 := by
  rw [gramOutP11N28.1, gramOutP11N29.1, gramOutP11N30.1, gramOutP11N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B7 : ℕ := precomputed% 12160 0x61045f8fe94daa03
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 28 : ℤ) * pairsWide 380 evenOutLitP11N28)
      ((gramNodeWeight 11 29 : ℤ) * pairsWide 380 evenOutLitP11N29))
      ((gramNodeWeight 11 30 : ℤ) * pairsWide 380 evenOutLitP11N30))
      ((gramNodeWeight 11 31 : ℤ) * pairsWide 380 evenOutLitP11N31))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B7 : (evenSumLitP11B7 : ℤ) =
    (gramNodeWeight 11 28 : ℤ) * pairsWide 380 (evenOut 11 28) +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 380 (evenOut 11 29) +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 380 (evenOut 11 30) +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 380 (evenOut 11 31) + zBias 256 380 := by
  rw [gramOutP11N28.2, gramOutP11N29.2, gramOutP11N30.2, gramOutP11N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
