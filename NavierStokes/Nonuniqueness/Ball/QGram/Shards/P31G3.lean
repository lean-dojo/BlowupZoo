/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `31`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `31`, odd sector. -/
def oddOutLitP31N24 : ℕ := precomputed% 10816 0x3807fc28f32bf4f7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP31) (slot (80 * 1260) 49 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `31`, even sector. -/
def evenOutLitP31N24 : ℕ := precomputed% 6400 0x6265351d1858cda2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP31) (slot (80 * 1257) 49 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N24 : oddOut 31 24 = oddOutLitP31N24 ∧
    evenOut 31 24 = evenOutLitP31N24 := by
  have h0 := oddGramNodesP31_spec 48
  have h1 := oddGramNodesP31_spec 49
  have h2 := evenGramNodesP31_spec 48
  have h3 := evenGramNodesP31_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N24 : slot 128 (25 * (25 + 1)) (oddOut 31 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 24) = 1 := by
  rw [gramOutP31N24.1, gramOutP31N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `31`, odd sector. -/
def oddOutLitP31N25 : ℕ := precomputed% 10816 0x0be6c9fc01c70082
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP31) (slot (80 * 1260) 51 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `31`, even sector. -/
def evenOutLitP31N25 : ℕ := precomputed% 6400 0xb9961a50aff7359b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP31) (slot (80 * 1257) 51 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N25 : oddOut 31 25 = oddOutLitP31N25 ∧
    evenOut 31 25 = evenOutLitP31N25 := by
  have h0 := oddGramNodesP31_spec 50
  have h1 := oddGramNodesP31_spec 51
  have h2 := evenGramNodesP31_spec 50
  have h3 := evenGramNodesP31_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N25 : slot 128 (25 * (25 + 1)) (oddOut 31 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 25) = 1 := by
  rw [gramOutP31N25.1, gramOutP31N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `31`, odd sector. -/
def oddOutLitP31N26 : ℕ := precomputed% 10816 0xde7a100960b89ef5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP31) (slot (80 * 1260) 53 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `31`, even sector. -/
def evenOutLitP31N26 : ℕ := precomputed% 6400 0xa20e789bea651d36
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP31) (slot (80 * 1257) 53 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N26 : oddOut 31 26 = oddOutLitP31N26 ∧
    evenOut 31 26 = evenOutLitP31N26 := by
  have h0 := oddGramNodesP31_spec 52
  have h1 := oddGramNodesP31_spec 53
  have h2 := evenGramNodesP31_spec 52
  have h3 := evenGramNodesP31_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N26 : slot 128 (25 * (25 + 1)) (oddOut 31 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 26) = 1 := by
  rw [gramOutP31N26.1, gramOutP31N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `31`, odd sector. -/
def oddOutLitP31N27 : ℕ := precomputed% 10816 0x47b77a92b0d3ee59
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP31) (slot (80 * 1260) 55 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `31`, even sector. -/
def evenOutLitP31N27 : ℕ := precomputed% 6400 0x618e40fd21c9a3b2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP31) (slot (80 * 1257) 55 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N27 : oddOut 31 27 = oddOutLitP31N27 ∧
    evenOut 31 27 = evenOutLitP31N27 := by
  have h0 := oddGramNodesP31_spec 54
  have h1 := oddGramNodesP31_spec 55
  have h2 := evenGramNodesP31_spec 54
  have h3 := evenGramNodesP31_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N27 : slot 128 (25 * (25 + 1)) (oddOut 31 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 27) = 1 := by
  rw [gramOutP31N27.1, gramOutP31N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B6 : ℕ := precomputed% 20800 0xc5a8dde8e719bcbe
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 24 : ℤ) * pairsWide 650 oddOutLitP31N24)
      ((gramNodeWeight 31 25 : ℤ) * pairsWide 650 oddOutLitP31N25))
      ((gramNodeWeight 31 26 : ℤ) * pairsWide 650 oddOutLitP31N26))
      ((gramNodeWeight 31 27 : ℤ) * pairsWide 650 oddOutLitP31N27))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B6 : (oddSumLitP31B6 : ℤ) =
    (gramNodeWeight 31 24 : ℤ) * pairsWide 650 (oddOut 31 24) +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 650 (oddOut 31 25) +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 650 (oddOut 31 26) +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 650 (oddOut 31 27) + zBias 256 650 := by
  rw [gramOutP31N24.1, gramOutP31N25.1, gramOutP31N26.1, gramOutP31N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B6 : ℕ := precomputed% 12160 0xf3a326b2caca4cb4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 24 : ℤ) * pairsWide 380 evenOutLitP31N24)
      ((gramNodeWeight 31 25 : ℤ) * pairsWide 380 evenOutLitP31N25))
      ((gramNodeWeight 31 26 : ℤ) * pairsWide 380 evenOutLitP31N26))
      ((gramNodeWeight 31 27 : ℤ) * pairsWide 380 evenOutLitP31N27))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B6 : (evenSumLitP31B6 : ℤ) =
    (gramNodeWeight 31 24 : ℤ) * pairsWide 380 (evenOut 31 24) +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 380 (evenOut 31 25) +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 380 (evenOut 31 26) +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 380 (evenOut 31 27) + zBias 256 380 := by
  rw [gramOutP31N24.2, gramOutP31N25.2, gramOutP31N26.2, gramOutP31N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `31`, odd sector. -/
def oddOutLitP31N28 : ℕ := precomputed% 10816 0x2811c41663def9fd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP31) (slot (80 * 1260) 57 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `31`, even sector. -/
def evenOutLitP31N28 : ℕ := precomputed% 6400 0x63d102c09b947caf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP31) (slot (80 * 1257) 57 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N28 : oddOut 31 28 = oddOutLitP31N28 ∧
    evenOut 31 28 = evenOutLitP31N28 := by
  have h0 := oddGramNodesP31_spec 56
  have h1 := oddGramNodesP31_spec 57
  have h2 := evenGramNodesP31_spec 56
  have h3 := evenGramNodesP31_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N28 : slot 128 (25 * (25 + 1)) (oddOut 31 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 28) = 1 := by
  rw [gramOutP31N28.1, gramOutP31N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `31`, odd sector. -/
def oddOutLitP31N29 : ℕ := precomputed% 10816 0xb77fcd5f0ce50e48
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP31) (slot (80 * 1260) 59 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `31`, even sector. -/
def evenOutLitP31N29 : ℕ := precomputed% 6400 0x51a04be372880fef
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP31) (slot (80 * 1257) 59 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N29 : oddOut 31 29 = oddOutLitP31N29 ∧
    evenOut 31 29 = evenOutLitP31N29 := by
  have h0 := oddGramNodesP31_spec 58
  have h1 := oddGramNodesP31_spec 59
  have h2 := evenGramNodesP31_spec 58
  have h3 := evenGramNodesP31_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N29 : slot 128 (25 * (25 + 1)) (oddOut 31 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 29) = 1 := by
  rw [gramOutP31N29.1, gramOutP31N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `31`, odd sector. -/
def oddOutLitP31N30 : ℕ := precomputed% 10816 0xd1aaa5ae1d7bc9ac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP31) (slot (80 * 1260) 61 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `31`, even sector. -/
def evenOutLitP31N30 : ℕ := precomputed% 6400 0x5bdb020df89d5b21
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP31) (slot (80 * 1257) 61 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N30 : oddOut 31 30 = oddOutLitP31N30 ∧
    evenOut 31 30 = evenOutLitP31N30 := by
  have h0 := oddGramNodesP31_spec 60
  have h1 := oddGramNodesP31_spec 61
  have h2 := evenGramNodesP31_spec 60
  have h3 := evenGramNodesP31_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N30 : slot 128 (25 * (25 + 1)) (oddOut 31 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 30) = 1 := by
  rw [gramOutP31N30.1, gramOutP31N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `31`, odd sector. -/
def oddOutLitP31N31 : ℕ := precomputed% 10816 0xd80e9082e68103bb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP31) (slot (80 * 1260) 63 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `31`, even sector. -/
def evenOutLitP31N31 : ℕ := precomputed% 6400 0x1a72e4ef36a8aa83
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP31) (slot (80 * 1257) 63 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N31 : oddOut 31 31 = oddOutLitP31N31 ∧
    evenOut 31 31 = evenOutLitP31N31 := by
  have h0 := oddGramNodesP31_spec 62
  have h1 := oddGramNodesP31_spec 63
  have h2 := evenGramNodesP31_spec 62
  have h3 := evenGramNodesP31_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N31 : slot 128 (25 * (25 + 1)) (oddOut 31 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 31) = 1 := by
  rw [gramOutP31N31.1, gramOutP31N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B7 : ℕ := precomputed% 20800 0x10f5b00fb89affa9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 28 : ℤ) * pairsWide 650 oddOutLitP31N28)
      ((gramNodeWeight 31 29 : ℤ) * pairsWide 650 oddOutLitP31N29))
      ((gramNodeWeight 31 30 : ℤ) * pairsWide 650 oddOutLitP31N30))
      ((gramNodeWeight 31 31 : ℤ) * pairsWide 650 oddOutLitP31N31))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B7 : (oddSumLitP31B7 : ℤ) =
    (gramNodeWeight 31 28 : ℤ) * pairsWide 650 (oddOut 31 28) +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 650 (oddOut 31 29) +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 650 (oddOut 31 30) +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 650 (oddOut 31 31) + zBias 256 650 := by
  rw [gramOutP31N28.1, gramOutP31N29.1, gramOutP31N30.1, gramOutP31N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B7 : ℕ := precomputed% 12160 0x065584535977d196
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 28 : ℤ) * pairsWide 380 evenOutLitP31N28)
      ((gramNodeWeight 31 29 : ℤ) * pairsWide 380 evenOutLitP31N29))
      ((gramNodeWeight 31 30 : ℤ) * pairsWide 380 evenOutLitP31N30))
      ((gramNodeWeight 31 31 : ℤ) * pairsWide 380 evenOutLitP31N31))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B7 : (evenSumLitP31B7 : ℤ) =
    (gramNodeWeight 31 28 : ℤ) * pairsWide 380 (evenOut 31 28) +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 380 (evenOut 31 29) +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 380 (evenOut 31 30) +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 380 (evenOut 31 31) + zBias 256 380 := by
  rw [gramOutP31N28.2, gramOutP31N29.2, gramOutP31N30.2, gramOutP31N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
