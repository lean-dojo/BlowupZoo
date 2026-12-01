/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `30`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `30`, odd sector. -/
def oddOutLitP30N24 : ℕ := precomputed% 10816 0xa868f926ff118bda
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP30) (slot (80 * 1260) 49 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `30`, even sector. -/
def evenOutLitP30N24 : ℕ := precomputed% 6400 0xef1172c22bdc198f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP30) (slot (80 * 1257) 49 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N24 : oddOut 30 24 = oddOutLitP30N24 ∧
    evenOut 30 24 = evenOutLitP30N24 := by
  have h0 := oddGramNodesP30_spec 48
  have h1 := oddGramNodesP30_spec 49
  have h2 := evenGramNodesP30_spec 48
  have h3 := evenGramNodesP30_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N24 : slot 128 (25 * (25 + 1)) (oddOut 30 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 24) = 1 := by
  rw [gramOutP30N24.1, gramOutP30N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `30`, odd sector. -/
def oddOutLitP30N25 : ℕ := precomputed% 10816 0x99a52f70fe11b04c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP30) (slot (80 * 1260) 51 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `30`, even sector. -/
def evenOutLitP30N25 : ℕ := precomputed% 6400 0x1ec243417f97f559
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP30) (slot (80 * 1257) 51 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N25 : oddOut 30 25 = oddOutLitP30N25 ∧
    evenOut 30 25 = evenOutLitP30N25 := by
  have h0 := oddGramNodesP30_spec 50
  have h1 := oddGramNodesP30_spec 51
  have h2 := evenGramNodesP30_spec 50
  have h3 := evenGramNodesP30_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N25 : slot 128 (25 * (25 + 1)) (oddOut 30 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 25) = 1 := by
  rw [gramOutP30N25.1, gramOutP30N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `30`, odd sector. -/
def oddOutLitP30N26 : ℕ := precomputed% 10816 0x763aa506e7cbda31
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP30) (slot (80 * 1260) 53 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `30`, even sector. -/
def evenOutLitP30N26 : ℕ := precomputed% 6400 0xa6d235bc7da62625
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP30) (slot (80 * 1257) 53 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N26 : oddOut 30 26 = oddOutLitP30N26 ∧
    evenOut 30 26 = evenOutLitP30N26 := by
  have h0 := oddGramNodesP30_spec 52
  have h1 := oddGramNodesP30_spec 53
  have h2 := evenGramNodesP30_spec 52
  have h3 := evenGramNodesP30_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N26 : slot 128 (25 * (25 + 1)) (oddOut 30 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 26) = 1 := by
  rw [gramOutP30N26.1, gramOutP30N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `30`, odd sector. -/
def oddOutLitP30N27 : ℕ := precomputed% 10816 0x87ded57a7311fd6b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP30) (slot (80 * 1260) 55 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `30`, even sector. -/
def evenOutLitP30N27 : ℕ := precomputed% 6400 0xea0851cd2529aec0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP30) (slot (80 * 1257) 55 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N27 : oddOut 30 27 = oddOutLitP30N27 ∧
    evenOut 30 27 = evenOutLitP30N27 := by
  have h0 := oddGramNodesP30_spec 54
  have h1 := oddGramNodesP30_spec 55
  have h2 := evenGramNodesP30_spec 54
  have h3 := evenGramNodesP30_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N27 : slot 128 (25 * (25 + 1)) (oddOut 30 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 27) = 1 := by
  rw [gramOutP30N27.1, gramOutP30N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B6 : ℕ := precomputed% 20800 0xcd147f6a13526bc6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 24 : ℤ) * pairsWide 650 oddOutLitP30N24)
      ((gramNodeWeight 30 25 : ℤ) * pairsWide 650 oddOutLitP30N25))
      ((gramNodeWeight 30 26 : ℤ) * pairsWide 650 oddOutLitP30N26))
      ((gramNodeWeight 30 27 : ℤ) * pairsWide 650 oddOutLitP30N27))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B6 : (oddSumLitP30B6 : ℤ) =
    (gramNodeWeight 30 24 : ℤ) * pairsWide 650 (oddOut 30 24) +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 650 (oddOut 30 25) +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 650 (oddOut 30 26) +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 650 (oddOut 30 27) + zBias 256 650 := by
  rw [gramOutP30N24.1, gramOutP30N25.1, gramOutP30N26.1, gramOutP30N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B6 : ℕ := precomputed% 12160 0xdf1c0b3c0ca9ce30
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 24 : ℤ) * pairsWide 380 evenOutLitP30N24)
      ((gramNodeWeight 30 25 : ℤ) * pairsWide 380 evenOutLitP30N25))
      ((gramNodeWeight 30 26 : ℤ) * pairsWide 380 evenOutLitP30N26))
      ((gramNodeWeight 30 27 : ℤ) * pairsWide 380 evenOutLitP30N27))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B6 : (evenSumLitP30B6 : ℤ) =
    (gramNodeWeight 30 24 : ℤ) * pairsWide 380 (evenOut 30 24) +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 380 (evenOut 30 25) +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 380 (evenOut 30 26) +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 380 (evenOut 30 27) + zBias 256 380 := by
  rw [gramOutP30N24.2, gramOutP30N25.2, gramOutP30N26.2, gramOutP30N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `30`, odd sector. -/
def oddOutLitP30N28 : ℕ := precomputed% 10816 0x5228956b80044fd6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP30) (slot (80 * 1260) 57 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `30`, even sector. -/
def evenOutLitP30N28 : ℕ := precomputed% 6400 0x22fb738e3e394f49
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP30) (slot (80 * 1257) 57 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N28 : oddOut 30 28 = oddOutLitP30N28 ∧
    evenOut 30 28 = evenOutLitP30N28 := by
  have h0 := oddGramNodesP30_spec 56
  have h1 := oddGramNodesP30_spec 57
  have h2 := evenGramNodesP30_spec 56
  have h3 := evenGramNodesP30_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N28 : slot 128 (25 * (25 + 1)) (oddOut 30 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 28) = 1 := by
  rw [gramOutP30N28.1, gramOutP30N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `30`, odd sector. -/
def oddOutLitP30N29 : ℕ := precomputed% 10816 0x2079433289d07f07
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP30) (slot (80 * 1260) 59 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `30`, even sector. -/
def evenOutLitP30N29 : ℕ := precomputed% 6400 0xb52e52b11cf9b2f9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP30) (slot (80 * 1257) 59 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N29 : oddOut 30 29 = oddOutLitP30N29 ∧
    evenOut 30 29 = evenOutLitP30N29 := by
  have h0 := oddGramNodesP30_spec 58
  have h1 := oddGramNodesP30_spec 59
  have h2 := evenGramNodesP30_spec 58
  have h3 := evenGramNodesP30_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N29 : slot 128 (25 * (25 + 1)) (oddOut 30 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 29) = 1 := by
  rw [gramOutP30N29.1, gramOutP30N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `30`, odd sector. -/
def oddOutLitP30N30 : ℕ := precomputed% 10816 0x86b6bf67230c845b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP30) (slot (80 * 1260) 61 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `30`, even sector. -/
def evenOutLitP30N30 : ℕ := precomputed% 6400 0x35a47db9144bbd7d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP30) (slot (80 * 1257) 61 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N30 : oddOut 30 30 = oddOutLitP30N30 ∧
    evenOut 30 30 = evenOutLitP30N30 := by
  have h0 := oddGramNodesP30_spec 60
  have h1 := oddGramNodesP30_spec 61
  have h2 := evenGramNodesP30_spec 60
  have h3 := evenGramNodesP30_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N30 : slot 128 (25 * (25 + 1)) (oddOut 30 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 30) = 1 := by
  rw [gramOutP30N30.1, gramOutP30N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `30`, odd sector. -/
def oddOutLitP30N31 : ℕ := precomputed% 10816 0xd448bfed3051f554
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP30) (slot (80 * 1260) 63 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `30`, even sector. -/
def evenOutLitP30N31 : ℕ := precomputed% 6400 0x2685e03f0f76d52b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP30) (slot (80 * 1257) 63 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N31 : oddOut 30 31 = oddOutLitP30N31 ∧
    evenOut 30 31 = evenOutLitP30N31 := by
  have h0 := oddGramNodesP30_spec 62
  have h1 := oddGramNodesP30_spec 63
  have h2 := evenGramNodesP30_spec 62
  have h3 := evenGramNodesP30_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N31 : slot 128 (25 * (25 + 1)) (oddOut 30 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 31) = 1 := by
  rw [gramOutP30N31.1, gramOutP30N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B7 : ℕ := precomputed% 20800 0x4d5dadce7ed7317b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 28 : ℤ) * pairsWide 650 oddOutLitP30N28)
      ((gramNodeWeight 30 29 : ℤ) * pairsWide 650 oddOutLitP30N29))
      ((gramNodeWeight 30 30 : ℤ) * pairsWide 650 oddOutLitP30N30))
      ((gramNodeWeight 30 31 : ℤ) * pairsWide 650 oddOutLitP30N31))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B7 : (oddSumLitP30B7 : ℤ) =
    (gramNodeWeight 30 28 : ℤ) * pairsWide 650 (oddOut 30 28) +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 650 (oddOut 30 29) +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 650 (oddOut 30 30) +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 650 (oddOut 30 31) + zBias 256 650 := by
  rw [gramOutP30N28.1, gramOutP30N29.1, gramOutP30N30.1, gramOutP30N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B7 : ℕ := precomputed% 12160 0x20f995405f668505
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 28 : ℤ) * pairsWide 380 evenOutLitP30N28)
      ((gramNodeWeight 30 29 : ℤ) * pairsWide 380 evenOutLitP30N29))
      ((gramNodeWeight 30 30 : ℤ) * pairsWide 380 evenOutLitP30N30))
      ((gramNodeWeight 30 31 : ℤ) * pairsWide 380 evenOutLitP30N31))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B7 : (evenSumLitP30B7 : ℤ) =
    (gramNodeWeight 30 28 : ℤ) * pairsWide 380 (evenOut 30 28) +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 380 (evenOut 30 29) +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 380 (evenOut 30 30) +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 380 (evenOut 30 31) + zBias 256 380 := by
  rw [gramOutP30N28.2, gramOutP30N29.2, gramOutP30N30.2, gramOutP30N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
