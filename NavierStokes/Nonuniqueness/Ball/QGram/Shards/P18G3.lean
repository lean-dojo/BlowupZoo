/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `18`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `18`, odd sector. -/
def oddOutLitP18N24 : ℕ := precomputed% 10816 0x260158c5a56d6076
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP18) (slot (80 * 1260) 49 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `18`, even sector. -/
def evenOutLitP18N24 : ℕ := precomputed% 6400 0x9966173b013b6e50
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP18) (slot (80 * 1257) 49 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N24 : oddOut 18 24 = oddOutLitP18N24 ∧
    evenOut 18 24 = evenOutLitP18N24 := by
  have h0 := oddGramNodesP18_spec 48
  have h1 := oddGramNodesP18_spec 49
  have h2 := evenGramNodesP18_spec 48
  have h3 := evenGramNodesP18_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N24 : slot 128 (25 * (25 + 1)) (oddOut 18 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 24) = 1 := by
  rw [gramOutP18N24.1, gramOutP18N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `18`, odd sector. -/
def oddOutLitP18N25 : ℕ := precomputed% 10816 0xfb4df8c7248bd221
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP18) (slot (80 * 1260) 51 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `18`, even sector. -/
def evenOutLitP18N25 : ℕ := precomputed% 6400 0xc39706c0ca81f13f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP18) (slot (80 * 1257) 51 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N25 : oddOut 18 25 = oddOutLitP18N25 ∧
    evenOut 18 25 = evenOutLitP18N25 := by
  have h0 := oddGramNodesP18_spec 50
  have h1 := oddGramNodesP18_spec 51
  have h2 := evenGramNodesP18_spec 50
  have h3 := evenGramNodesP18_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N25 : slot 128 (25 * (25 + 1)) (oddOut 18 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 25) = 1 := by
  rw [gramOutP18N25.1, gramOutP18N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `18`, odd sector. -/
def oddOutLitP18N26 : ℕ := precomputed% 10816 0x9d87ba46b43da6ab
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP18) (slot (80 * 1260) 53 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `18`, even sector. -/
def evenOutLitP18N26 : ℕ := precomputed% 6400 0x1f253ae53eac5449
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP18) (slot (80 * 1257) 53 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N26 : oddOut 18 26 = oddOutLitP18N26 ∧
    evenOut 18 26 = evenOutLitP18N26 := by
  have h0 := oddGramNodesP18_spec 52
  have h1 := oddGramNodesP18_spec 53
  have h2 := evenGramNodesP18_spec 52
  have h3 := evenGramNodesP18_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N26 : slot 128 (25 * (25 + 1)) (oddOut 18 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 26) = 1 := by
  rw [gramOutP18N26.1, gramOutP18N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `18`, odd sector. -/
def oddOutLitP18N27 : ℕ := precomputed% 10816 0xa68772292de39f83
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP18) (slot (80 * 1260) 55 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `18`, even sector. -/
def evenOutLitP18N27 : ℕ := precomputed% 6400 0x326a160bce2088fe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP18) (slot (80 * 1257) 55 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N27 : oddOut 18 27 = oddOutLitP18N27 ∧
    evenOut 18 27 = evenOutLitP18N27 := by
  have h0 := oddGramNodesP18_spec 54
  have h1 := oddGramNodesP18_spec 55
  have h2 := evenGramNodesP18_spec 54
  have h3 := evenGramNodesP18_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N27 : slot 128 (25 * (25 + 1)) (oddOut 18 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 27) = 1 := by
  rw [gramOutP18N27.1, gramOutP18N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B6 : ℕ := precomputed% 20800 0xcf5c2d5aa766219e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 24 : ℤ) * pairsWide 650 oddOutLitP18N24)
      ((gramNodeWeight 18 25 : ℤ) * pairsWide 650 oddOutLitP18N25))
      ((gramNodeWeight 18 26 : ℤ) * pairsWide 650 oddOutLitP18N26))
      ((gramNodeWeight 18 27 : ℤ) * pairsWide 650 oddOutLitP18N27))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B6 : (oddSumLitP18B6 : ℤ) =
    (gramNodeWeight 18 24 : ℤ) * pairsWide 650 (oddOut 18 24) +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 650 (oddOut 18 25) +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 650 (oddOut 18 26) +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 650 (oddOut 18 27) + zBias 256 650 := by
  rw [gramOutP18N24.1, gramOutP18N25.1, gramOutP18N26.1, gramOutP18N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B6 : ℕ := precomputed% 12160 0x390e78d8e08a5c93
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 24 : ℤ) * pairsWide 380 evenOutLitP18N24)
      ((gramNodeWeight 18 25 : ℤ) * pairsWide 380 evenOutLitP18N25))
      ((gramNodeWeight 18 26 : ℤ) * pairsWide 380 evenOutLitP18N26))
      ((gramNodeWeight 18 27 : ℤ) * pairsWide 380 evenOutLitP18N27))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B6 : (evenSumLitP18B6 : ℤ) =
    (gramNodeWeight 18 24 : ℤ) * pairsWide 380 (evenOut 18 24) +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 380 (evenOut 18 25) +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 380 (evenOut 18 26) +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 380 (evenOut 18 27) + zBias 256 380 := by
  rw [gramOutP18N24.2, gramOutP18N25.2, gramOutP18N26.2, gramOutP18N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `18`, odd sector. -/
def oddOutLitP18N28 : ℕ := precomputed% 10816 0xa42ea10068252ffc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP18) (slot (80 * 1260) 57 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `18`, even sector. -/
def evenOutLitP18N28 : ℕ := precomputed% 6400 0x8ac2bee46aa74afa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP18) (slot (80 * 1257) 57 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N28 : oddOut 18 28 = oddOutLitP18N28 ∧
    evenOut 18 28 = evenOutLitP18N28 := by
  have h0 := oddGramNodesP18_spec 56
  have h1 := oddGramNodesP18_spec 57
  have h2 := evenGramNodesP18_spec 56
  have h3 := evenGramNodesP18_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N28 : slot 128 (25 * (25 + 1)) (oddOut 18 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 28) = 1 := by
  rw [gramOutP18N28.1, gramOutP18N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `18`, odd sector. -/
def oddOutLitP18N29 : ℕ := precomputed% 10816 0xb8ccc966ea495274
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP18) (slot (80 * 1260) 59 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `18`, even sector. -/
def evenOutLitP18N29 : ℕ := precomputed% 6400 0xf8d617a659eb179a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP18) (slot (80 * 1257) 59 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N29 : oddOut 18 29 = oddOutLitP18N29 ∧
    evenOut 18 29 = evenOutLitP18N29 := by
  have h0 := oddGramNodesP18_spec 58
  have h1 := oddGramNodesP18_spec 59
  have h2 := evenGramNodesP18_spec 58
  have h3 := evenGramNodesP18_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N29 : slot 128 (25 * (25 + 1)) (oddOut 18 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 29) = 1 := by
  rw [gramOutP18N29.1, gramOutP18N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `18`, odd sector. -/
def oddOutLitP18N30 : ℕ := precomputed% 10816 0xbc6cd67b734e615b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP18) (slot (80 * 1260) 61 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `18`, even sector. -/
def evenOutLitP18N30 : ℕ := precomputed% 6400 0x2f7eb51506aa19fc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP18) (slot (80 * 1257) 61 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N30 : oddOut 18 30 = oddOutLitP18N30 ∧
    evenOut 18 30 = evenOutLitP18N30 := by
  have h0 := oddGramNodesP18_spec 60
  have h1 := oddGramNodesP18_spec 61
  have h2 := evenGramNodesP18_spec 60
  have h3 := evenGramNodesP18_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N30 : slot 128 (25 * (25 + 1)) (oddOut 18 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 30) = 1 := by
  rw [gramOutP18N30.1, gramOutP18N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `18`, odd sector. -/
def oddOutLitP18N31 : ℕ := precomputed% 10816 0x82499e34b3d585c8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP18) (slot (80 * 1260) 63 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `18`, even sector. -/
def evenOutLitP18N31 : ℕ := precomputed% 6400 0xa912942ea6298916
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP18) (slot (80 * 1257) 63 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N31 : oddOut 18 31 = oddOutLitP18N31 ∧
    evenOut 18 31 = evenOutLitP18N31 := by
  have h0 := oddGramNodesP18_spec 62
  have h1 := oddGramNodesP18_spec 63
  have h2 := evenGramNodesP18_spec 62
  have h3 := evenGramNodesP18_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N31 : slot 128 (25 * (25 + 1)) (oddOut 18 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 31) = 1 := by
  rw [gramOutP18N31.1, gramOutP18N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B7 : ℕ := precomputed% 20800 0xea63a625f3ffaa03
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 28 : ℤ) * pairsWide 650 oddOutLitP18N28)
      ((gramNodeWeight 18 29 : ℤ) * pairsWide 650 oddOutLitP18N29))
      ((gramNodeWeight 18 30 : ℤ) * pairsWide 650 oddOutLitP18N30))
      ((gramNodeWeight 18 31 : ℤ) * pairsWide 650 oddOutLitP18N31))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B7 : (oddSumLitP18B7 : ℤ) =
    (gramNodeWeight 18 28 : ℤ) * pairsWide 650 (oddOut 18 28) +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 650 (oddOut 18 29) +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 650 (oddOut 18 30) +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 650 (oddOut 18 31) + zBias 256 650 := by
  rw [gramOutP18N28.1, gramOutP18N29.1, gramOutP18N30.1, gramOutP18N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B7 : ℕ := precomputed% 12160 0xc2c478444d044ae5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 28 : ℤ) * pairsWide 380 evenOutLitP18N28)
      ((gramNodeWeight 18 29 : ℤ) * pairsWide 380 evenOutLitP18N29))
      ((gramNodeWeight 18 30 : ℤ) * pairsWide 380 evenOutLitP18N30))
      ((gramNodeWeight 18 31 : ℤ) * pairsWide 380 evenOutLitP18N31))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B7 : (evenSumLitP18B7 : ℤ) =
    (gramNodeWeight 18 28 : ℤ) * pairsWide 380 (evenOut 18 28) +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 380 (evenOut 18 29) +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 380 (evenOut 18 30) +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 380 (evenOut 18 31) + zBias 256 380 := by
  rw [gramOutP18N28.2, gramOutP18N29.2, gramOutP18N30.2, gramOutP18N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
