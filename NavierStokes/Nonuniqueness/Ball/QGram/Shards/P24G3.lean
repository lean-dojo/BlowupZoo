/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `24`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `24`, odd sector. -/
def oddOutLitP24N24 : ℕ := precomputed% 10816 0xeb670e32f181ea64
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP24) (slot (80 * 1260) 49 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `24`, even sector. -/
def evenOutLitP24N24 : ℕ := precomputed% 6400 0xd120c0200cc5020e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP24) (slot (80 * 1257) 49 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N24 : oddOut 24 24 = oddOutLitP24N24 ∧
    evenOut 24 24 = evenOutLitP24N24 := by
  have h0 := oddGramNodesP24_spec 48
  have h1 := oddGramNodesP24_spec 49
  have h2 := evenGramNodesP24_spec 48
  have h3 := evenGramNodesP24_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N24 : slot 128 (25 * (25 + 1)) (oddOut 24 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 24) = 1 := by
  rw [gramOutP24N24.1, gramOutP24N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `24`, odd sector. -/
def oddOutLitP24N25 : ℕ := precomputed% 10816 0xa7afff132bd815d5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP24) (slot (80 * 1260) 51 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `24`, even sector. -/
def evenOutLitP24N25 : ℕ := precomputed% 6400 0xaa683a9424ff0f48
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP24) (slot (80 * 1257) 51 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N25 : oddOut 24 25 = oddOutLitP24N25 ∧
    evenOut 24 25 = evenOutLitP24N25 := by
  have h0 := oddGramNodesP24_spec 50
  have h1 := oddGramNodesP24_spec 51
  have h2 := evenGramNodesP24_spec 50
  have h3 := evenGramNodesP24_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N25 : slot 128 (25 * (25 + 1)) (oddOut 24 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 25) = 1 := by
  rw [gramOutP24N25.1, gramOutP24N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `24`, odd sector. -/
def oddOutLitP24N26 : ℕ := precomputed% 10816 0x0e512ced281369fe
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP24) (slot (80 * 1260) 53 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `24`, even sector. -/
def evenOutLitP24N26 : ℕ := precomputed% 6400 0xcbbf55800c551215
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP24) (slot (80 * 1257) 53 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N26 : oddOut 24 26 = oddOutLitP24N26 ∧
    evenOut 24 26 = evenOutLitP24N26 := by
  have h0 := oddGramNodesP24_spec 52
  have h1 := oddGramNodesP24_spec 53
  have h2 := evenGramNodesP24_spec 52
  have h3 := evenGramNodesP24_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N26 : slot 128 (25 * (25 + 1)) (oddOut 24 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 26) = 1 := by
  rw [gramOutP24N26.1, gramOutP24N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `24`, odd sector. -/
def oddOutLitP24N27 : ℕ := precomputed% 10816 0x1fae3eed149b6584
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP24) (slot (80 * 1260) 55 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `24`, even sector. -/
def evenOutLitP24N27 : ℕ := precomputed% 6400 0x92464405dd3800b0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP24) (slot (80 * 1257) 55 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N27 : oddOut 24 27 = oddOutLitP24N27 ∧
    evenOut 24 27 = evenOutLitP24N27 := by
  have h0 := oddGramNodesP24_spec 54
  have h1 := oddGramNodesP24_spec 55
  have h2 := evenGramNodesP24_spec 54
  have h3 := evenGramNodesP24_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N27 : slot 128 (25 * (25 + 1)) (oddOut 24 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 27) = 1 := by
  rw [gramOutP24N27.1, gramOutP24N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B6 : ℕ := precomputed% 20800 0x183a75d71752404e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 24 : ℤ) * pairsWide 650 oddOutLitP24N24)
      ((gramNodeWeight 24 25 : ℤ) * pairsWide 650 oddOutLitP24N25))
      ((gramNodeWeight 24 26 : ℤ) * pairsWide 650 oddOutLitP24N26))
      ((gramNodeWeight 24 27 : ℤ) * pairsWide 650 oddOutLitP24N27))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B6 : (oddSumLitP24B6 : ℤ) =
    (gramNodeWeight 24 24 : ℤ) * pairsWide 650 (oddOut 24 24) +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 650 (oddOut 24 25) +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 650 (oddOut 24 26) +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 650 (oddOut 24 27) + zBias 256 650 := by
  rw [gramOutP24N24.1, gramOutP24N25.1, gramOutP24N26.1, gramOutP24N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B6 : ℕ := precomputed% 12160 0x7b6f63c8f637ec4b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 24 : ℤ) * pairsWide 380 evenOutLitP24N24)
      ((gramNodeWeight 24 25 : ℤ) * pairsWide 380 evenOutLitP24N25))
      ((gramNodeWeight 24 26 : ℤ) * pairsWide 380 evenOutLitP24N26))
      ((gramNodeWeight 24 27 : ℤ) * pairsWide 380 evenOutLitP24N27))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B6 : (evenSumLitP24B6 : ℤ) =
    (gramNodeWeight 24 24 : ℤ) * pairsWide 380 (evenOut 24 24) +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 380 (evenOut 24 25) +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 380 (evenOut 24 26) +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 380 (evenOut 24 27) + zBias 256 380 := by
  rw [gramOutP24N24.2, gramOutP24N25.2, gramOutP24N26.2, gramOutP24N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `24`, odd sector. -/
def oddOutLitP24N28 : ℕ := precomputed% 10816 0x65997c619560ac05
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP24) (slot (80 * 1260) 57 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `24`, even sector. -/
def evenOutLitP24N28 : ℕ := precomputed% 6400 0x1d7ae28f55f05307
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP24) (slot (80 * 1257) 57 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N28 : oddOut 24 28 = oddOutLitP24N28 ∧
    evenOut 24 28 = evenOutLitP24N28 := by
  have h0 := oddGramNodesP24_spec 56
  have h1 := oddGramNodesP24_spec 57
  have h2 := evenGramNodesP24_spec 56
  have h3 := evenGramNodesP24_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N28 : slot 128 (25 * (25 + 1)) (oddOut 24 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 28) = 1 := by
  rw [gramOutP24N28.1, gramOutP24N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `24`, odd sector. -/
def oddOutLitP24N29 : ℕ := precomputed% 10816 0xb55438cc8a86c5e9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP24) (slot (80 * 1260) 59 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `24`, even sector. -/
def evenOutLitP24N29 : ℕ := precomputed% 6400 0x9a79e20380bcdaed
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP24) (slot (80 * 1257) 59 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N29 : oddOut 24 29 = oddOutLitP24N29 ∧
    evenOut 24 29 = evenOutLitP24N29 := by
  have h0 := oddGramNodesP24_spec 58
  have h1 := oddGramNodesP24_spec 59
  have h2 := evenGramNodesP24_spec 58
  have h3 := evenGramNodesP24_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N29 : slot 128 (25 * (25 + 1)) (oddOut 24 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 29) = 1 := by
  rw [gramOutP24N29.1, gramOutP24N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `24`, odd sector. -/
def oddOutLitP24N30 : ℕ := precomputed% 10816 0xb3cd688d586571bf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP24) (slot (80 * 1260) 61 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `24`, even sector. -/
def evenOutLitP24N30 : ℕ := precomputed% 6400 0x3ad18f0cfbab3343
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP24) (slot (80 * 1257) 61 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N30 : oddOut 24 30 = oddOutLitP24N30 ∧
    evenOut 24 30 = evenOutLitP24N30 := by
  have h0 := oddGramNodesP24_spec 60
  have h1 := oddGramNodesP24_spec 61
  have h2 := evenGramNodesP24_spec 60
  have h3 := evenGramNodesP24_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N30 : slot 128 (25 * (25 + 1)) (oddOut 24 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 30) = 1 := by
  rw [gramOutP24N30.1, gramOutP24N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `24`, odd sector. -/
def oddOutLitP24N31 : ℕ := precomputed% 10816 0xd7b60994fe752b33
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP24) (slot (80 * 1260) 63 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `24`, even sector. -/
def evenOutLitP24N31 : ℕ := precomputed% 6400 0x2376e0befb0210b8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP24) (slot (80 * 1257) 63 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N31 : oddOut 24 31 = oddOutLitP24N31 ∧
    evenOut 24 31 = evenOutLitP24N31 := by
  have h0 := oddGramNodesP24_spec 62
  have h1 := oddGramNodesP24_spec 63
  have h2 := evenGramNodesP24_spec 62
  have h3 := evenGramNodesP24_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N31 : slot 128 (25 * (25 + 1)) (oddOut 24 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 31) = 1 := by
  rw [gramOutP24N31.1, gramOutP24N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B7 : ℕ := precomputed% 20800 0xd74b2dccd5753d6f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 28 : ℤ) * pairsWide 650 oddOutLitP24N28)
      ((gramNodeWeight 24 29 : ℤ) * pairsWide 650 oddOutLitP24N29))
      ((gramNodeWeight 24 30 : ℤ) * pairsWide 650 oddOutLitP24N30))
      ((gramNodeWeight 24 31 : ℤ) * pairsWide 650 oddOutLitP24N31))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B7 : (oddSumLitP24B7 : ℤ) =
    (gramNodeWeight 24 28 : ℤ) * pairsWide 650 (oddOut 24 28) +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 650 (oddOut 24 29) +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 650 (oddOut 24 30) +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 650 (oddOut 24 31) + zBias 256 650 := by
  rw [gramOutP24N28.1, gramOutP24N29.1, gramOutP24N30.1, gramOutP24N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B7 : ℕ := precomputed% 12160 0xe44acd42ba065300
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 28 : ℤ) * pairsWide 380 evenOutLitP24N28)
      ((gramNodeWeight 24 29 : ℤ) * pairsWide 380 evenOutLitP24N29))
      ((gramNodeWeight 24 30 : ℤ) * pairsWide 380 evenOutLitP24N30))
      ((gramNodeWeight 24 31 : ℤ) * pairsWide 380 evenOutLitP24N31))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B7 : (evenSumLitP24B7 : ℤ) =
    (gramNodeWeight 24 28 : ℤ) * pairsWide 380 (evenOut 24 28) +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 380 (evenOut 24 29) +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 380 (evenOut 24 30) +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 380 (evenOut 24 31) + zBias 256 380 := by
  rw [gramOutP24N28.2, gramOutP24N29.2, gramOutP24N30.2, gramOutP24N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
