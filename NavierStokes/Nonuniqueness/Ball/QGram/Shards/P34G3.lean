/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `34`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `34`, odd sector. -/
def oddOutLitP34N24 : ℕ := precomputed% 10816 0x5c4d51437ffd0768
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP34) (slot (80 * 1260) 49 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `34`, even sector. -/
def evenOutLitP34N24 : ℕ := precomputed% 6400 0x5365b1a0923c78c6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP34) (slot (80 * 1257) 49 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N24 : oddOut 34 24 = oddOutLitP34N24 ∧
    evenOut 34 24 = evenOutLitP34N24 := by
  have h0 := oddGramNodesP34_spec 48
  have h1 := oddGramNodesP34_spec 49
  have h2 := evenGramNodesP34_spec 48
  have h3 := evenGramNodesP34_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N24 : slot 128 (25 * (25 + 1)) (oddOut 34 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 24) = 1 := by
  rw [gramOutP34N24.1, gramOutP34N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `34`, odd sector. -/
def oddOutLitP34N25 : ℕ := precomputed% 10816 0x1d9d9239794ef4ec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP34) (slot (80 * 1260) 51 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `34`, even sector. -/
def evenOutLitP34N25 : ℕ := precomputed% 6400 0xdb4212d01ba01850
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP34) (slot (80 * 1257) 51 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N25 : oddOut 34 25 = oddOutLitP34N25 ∧
    evenOut 34 25 = evenOutLitP34N25 := by
  have h0 := oddGramNodesP34_spec 50
  have h1 := oddGramNodesP34_spec 51
  have h2 := evenGramNodesP34_spec 50
  have h3 := evenGramNodesP34_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N25 : slot 128 (25 * (25 + 1)) (oddOut 34 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 25) = 1 := by
  rw [gramOutP34N25.1, gramOutP34N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `34`, odd sector. -/
def oddOutLitP34N26 : ℕ := precomputed% 10816 0xbb219bc244093c48
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP34) (slot (80 * 1260) 53 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `34`, even sector. -/
def evenOutLitP34N26 : ℕ := precomputed% 6400 0x14776c2ed080ff83
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP34) (slot (80 * 1257) 53 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N26 : oddOut 34 26 = oddOutLitP34N26 ∧
    evenOut 34 26 = evenOutLitP34N26 := by
  have h0 := oddGramNodesP34_spec 52
  have h1 := oddGramNodesP34_spec 53
  have h2 := evenGramNodesP34_spec 52
  have h3 := evenGramNodesP34_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N26 : slot 128 (25 * (25 + 1)) (oddOut 34 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 26) = 1 := by
  rw [gramOutP34N26.1, gramOutP34N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `34`, odd sector. -/
def oddOutLitP34N27 : ℕ := precomputed% 10816 0xbd642e3d82d23176
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP34) (slot (80 * 1260) 55 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `34`, even sector. -/
def evenOutLitP34N27 : ℕ := precomputed% 6400 0xc523fdfee17e83b0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP34) (slot (80 * 1257) 55 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N27 : oddOut 34 27 = oddOutLitP34N27 ∧
    evenOut 34 27 = evenOutLitP34N27 := by
  have h0 := oddGramNodesP34_spec 54
  have h1 := oddGramNodesP34_spec 55
  have h2 := evenGramNodesP34_spec 54
  have h3 := evenGramNodesP34_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N27 : slot 128 (25 * (25 + 1)) (oddOut 34 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 27) = 1 := by
  rw [gramOutP34N27.1, gramOutP34N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B6 : ℕ := precomputed% 20800 0xc281f1215040b2ec
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 24 : ℤ) * pairsWide 650 oddOutLitP34N24)
      ((gramNodeWeight 34 25 : ℤ) * pairsWide 650 oddOutLitP34N25))
      ((gramNodeWeight 34 26 : ℤ) * pairsWide 650 oddOutLitP34N26))
      ((gramNodeWeight 34 27 : ℤ) * pairsWide 650 oddOutLitP34N27))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B6 : (oddSumLitP34B6 : ℤ) =
    (gramNodeWeight 34 24 : ℤ) * pairsWide 650 (oddOut 34 24) +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 650 (oddOut 34 25) +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 650 (oddOut 34 26) +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 650 (oddOut 34 27) + zBias 256 650 := by
  rw [gramOutP34N24.1, gramOutP34N25.1, gramOutP34N26.1, gramOutP34N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B6 : ℕ := precomputed% 12160 0x51883ddb33277dfe
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 24 : ℤ) * pairsWide 380 evenOutLitP34N24)
      ((gramNodeWeight 34 25 : ℤ) * pairsWide 380 evenOutLitP34N25))
      ((gramNodeWeight 34 26 : ℤ) * pairsWide 380 evenOutLitP34N26))
      ((gramNodeWeight 34 27 : ℤ) * pairsWide 380 evenOutLitP34N27))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B6 : (evenSumLitP34B6 : ℤ) =
    (gramNodeWeight 34 24 : ℤ) * pairsWide 380 (evenOut 34 24) +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 380 (evenOut 34 25) +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 380 (evenOut 34 26) +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 380 (evenOut 34 27) + zBias 256 380 := by
  rw [gramOutP34N24.2, gramOutP34N25.2, gramOutP34N26.2, gramOutP34N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `34`, odd sector. -/
def oddOutLitP34N28 : ℕ := precomputed% 10816 0x3a7cfc2fd098988a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP34) (slot (80 * 1260) 57 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `34`, even sector. -/
def evenOutLitP34N28 : ℕ := precomputed% 6400 0xd59e60004e6afb33
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP34) (slot (80 * 1257) 57 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N28 : oddOut 34 28 = oddOutLitP34N28 ∧
    evenOut 34 28 = evenOutLitP34N28 := by
  have h0 := oddGramNodesP34_spec 56
  have h1 := oddGramNodesP34_spec 57
  have h2 := evenGramNodesP34_spec 56
  have h3 := evenGramNodesP34_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N28 : slot 128 (25 * (25 + 1)) (oddOut 34 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 28) = 1 := by
  rw [gramOutP34N28.1, gramOutP34N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `34`, odd sector. -/
def oddOutLitP34N29 : ℕ := precomputed% 10816 0x5f3fd286386d7ff3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP34) (slot (80 * 1260) 59 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `34`, even sector. -/
def evenOutLitP34N29 : ℕ := precomputed% 6400 0xd76af246a694c1af
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP34) (slot (80 * 1257) 59 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N29 : oddOut 34 29 = oddOutLitP34N29 ∧
    evenOut 34 29 = evenOutLitP34N29 := by
  have h0 := oddGramNodesP34_spec 58
  have h1 := oddGramNodesP34_spec 59
  have h2 := evenGramNodesP34_spec 58
  have h3 := evenGramNodesP34_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N29 : slot 128 (25 * (25 + 1)) (oddOut 34 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 29) = 1 := by
  rw [gramOutP34N29.1, gramOutP34N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `34`, odd sector. -/
def oddOutLitP34N30 : ℕ := precomputed% 10816 0x2014320aec58a83a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP34) (slot (80 * 1260) 61 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `34`, even sector. -/
def evenOutLitP34N30 : ℕ := precomputed% 6400 0x86cb3a80179d7e11
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP34) (slot (80 * 1257) 61 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N30 : oddOut 34 30 = oddOutLitP34N30 ∧
    evenOut 34 30 = evenOutLitP34N30 := by
  have h0 := oddGramNodesP34_spec 60
  have h1 := oddGramNodesP34_spec 61
  have h2 := evenGramNodesP34_spec 60
  have h3 := evenGramNodesP34_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N30 : slot 128 (25 * (25 + 1)) (oddOut 34 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 30) = 1 := by
  rw [gramOutP34N30.1, gramOutP34N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `34`, odd sector. -/
def oddOutLitP34N31 : ℕ := precomputed% 10816 0x91625c7d402723f1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP34) (slot (80 * 1260) 63 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `34`, even sector. -/
def evenOutLitP34N31 : ℕ := precomputed% 6400 0xe7cd843b743b8a6d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP34) (slot (80 * 1257) 63 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N31 : oddOut 34 31 = oddOutLitP34N31 ∧
    evenOut 34 31 = evenOutLitP34N31 := by
  have h0 := oddGramNodesP34_spec 62
  have h1 := oddGramNodesP34_spec 63
  have h2 := evenGramNodesP34_spec 62
  have h3 := evenGramNodesP34_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N31 : slot 128 (25 * (25 + 1)) (oddOut 34 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 31) = 1 := by
  rw [gramOutP34N31.1, gramOutP34N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B7 : ℕ := precomputed% 20800 0x05f753569f944934
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 28 : ℤ) * pairsWide 650 oddOutLitP34N28)
      ((gramNodeWeight 34 29 : ℤ) * pairsWide 650 oddOutLitP34N29))
      ((gramNodeWeight 34 30 : ℤ) * pairsWide 650 oddOutLitP34N30))
      ((gramNodeWeight 34 31 : ℤ) * pairsWide 650 oddOutLitP34N31))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B7 : (oddSumLitP34B7 : ℤ) =
    (gramNodeWeight 34 28 : ℤ) * pairsWide 650 (oddOut 34 28) +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 650 (oddOut 34 29) +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 650 (oddOut 34 30) +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 650 (oddOut 34 31) + zBias 256 650 := by
  rw [gramOutP34N28.1, gramOutP34N29.1, gramOutP34N30.1, gramOutP34N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B7 : ℕ := precomputed% 12160 0xe8392e4a08554b28
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 28 : ℤ) * pairsWide 380 evenOutLitP34N28)
      ((gramNodeWeight 34 29 : ℤ) * pairsWide 380 evenOutLitP34N29))
      ((gramNodeWeight 34 30 : ℤ) * pairsWide 380 evenOutLitP34N30))
      ((gramNodeWeight 34 31 : ℤ) * pairsWide 380 evenOutLitP34N31))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B7 : (evenSumLitP34B7 : ℤ) =
    (gramNodeWeight 34 28 : ℤ) * pairsWide 380 (evenOut 34 28) +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 380 (evenOut 34 29) +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 380 (evenOut 34 30) +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 380 (evenOut 34 31) + zBias 256 380 := by
  rw [gramOutP34N28.2, gramOutP34N29.2, gramOutP34N30.2, gramOutP34N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
