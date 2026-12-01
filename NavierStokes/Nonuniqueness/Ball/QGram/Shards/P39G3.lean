/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `39`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `39`, odd sector. -/
def oddOutLitP39N24 : ℕ := precomputed% 10816 0x8c4dd5664a0be92b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP39) (slot (80 * 1260) 49 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `39`, even sector. -/
def evenOutLitP39N24 : ℕ := precomputed% 6400 0x82b521b8fed61f00
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP39) (slot (80 * 1257) 49 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N24 : oddOut 39 24 = oddOutLitP39N24 ∧
    evenOut 39 24 = evenOutLitP39N24 := by
  have h0 := oddGramNodesP39_spec 48
  have h1 := oddGramNodesP39_spec 49
  have h2 := evenGramNodesP39_spec 48
  have h3 := evenGramNodesP39_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N24 : slot 128 (25 * (25 + 1)) (oddOut 39 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 24) = 1 := by
  rw [gramOutP39N24.1, gramOutP39N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `39`, odd sector. -/
def oddOutLitP39N25 : ℕ := precomputed% 10816 0x80ab7575d6891ba7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP39) (slot (80 * 1260) 51 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `39`, even sector. -/
def evenOutLitP39N25 : ℕ := precomputed% 6400 0xaf50eac20b7b1e43
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP39) (slot (80 * 1257) 51 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N25 : oddOut 39 25 = oddOutLitP39N25 ∧
    evenOut 39 25 = evenOutLitP39N25 := by
  have h0 := oddGramNodesP39_spec 50
  have h1 := oddGramNodesP39_spec 51
  have h2 := evenGramNodesP39_spec 50
  have h3 := evenGramNodesP39_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N25 : slot 128 (25 * (25 + 1)) (oddOut 39 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 25) = 1 := by
  rw [gramOutP39N25.1, gramOutP39N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `39`, odd sector. -/
def oddOutLitP39N26 : ℕ := precomputed% 10816 0xd1a1af363179b127
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP39) (slot (80 * 1260) 53 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `39`, even sector. -/
def evenOutLitP39N26 : ℕ := precomputed% 6400 0xeaee509064c56cee
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP39) (slot (80 * 1257) 53 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N26 : oddOut 39 26 = oddOutLitP39N26 ∧
    evenOut 39 26 = evenOutLitP39N26 := by
  have h0 := oddGramNodesP39_spec 52
  have h1 := oddGramNodesP39_spec 53
  have h2 := evenGramNodesP39_spec 52
  have h3 := evenGramNodesP39_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N26 : slot 128 (25 * (25 + 1)) (oddOut 39 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 26) = 1 := by
  rw [gramOutP39N26.1, gramOutP39N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `39`, odd sector. -/
def oddOutLitP39N27 : ℕ := precomputed% 10816 0x91140e96f2c643a7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP39) (slot (80 * 1260) 55 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `39`, even sector. -/
def evenOutLitP39N27 : ℕ := precomputed% 6400 0x45b53adead466de3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP39) (slot (80 * 1257) 55 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N27 : oddOut 39 27 = oddOutLitP39N27 ∧
    evenOut 39 27 = evenOutLitP39N27 := by
  have h0 := oddGramNodesP39_spec 54
  have h1 := oddGramNodesP39_spec 55
  have h2 := evenGramNodesP39_spec 54
  have h3 := evenGramNodesP39_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N27 : slot 128 (25 * (25 + 1)) (oddOut 39 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 27) = 1 := by
  rw [gramOutP39N27.1, gramOutP39N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B6 : ℕ := precomputed% 20800 0xde5624ea584f36ca
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 24 : ℤ) * pairsWide 650 oddOutLitP39N24)
      ((gramNodeWeight 39 25 : ℤ) * pairsWide 650 oddOutLitP39N25))
      ((gramNodeWeight 39 26 : ℤ) * pairsWide 650 oddOutLitP39N26))
      ((gramNodeWeight 39 27 : ℤ) * pairsWide 650 oddOutLitP39N27))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B6 : (oddSumLitP39B6 : ℤ) =
    (gramNodeWeight 39 24 : ℤ) * pairsWide 650 (oddOut 39 24) +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 650 (oddOut 39 25) +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 650 (oddOut 39 26) +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 650 (oddOut 39 27) + zBias 256 650 := by
  rw [gramOutP39N24.1, gramOutP39N25.1, gramOutP39N26.1, gramOutP39N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B6 : ℕ := precomputed% 12160 0x948a6b8e3d4531eb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 24 : ℤ) * pairsWide 380 evenOutLitP39N24)
      ((gramNodeWeight 39 25 : ℤ) * pairsWide 380 evenOutLitP39N25))
      ((gramNodeWeight 39 26 : ℤ) * pairsWide 380 evenOutLitP39N26))
      ((gramNodeWeight 39 27 : ℤ) * pairsWide 380 evenOutLitP39N27))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B6 : (evenSumLitP39B6 : ℤ) =
    (gramNodeWeight 39 24 : ℤ) * pairsWide 380 (evenOut 39 24) +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 380 (evenOut 39 25) +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 380 (evenOut 39 26) +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 380 (evenOut 39 27) + zBias 256 380 := by
  rw [gramOutP39N24.2, gramOutP39N25.2, gramOutP39N26.2, gramOutP39N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `39`, odd sector. -/
def oddOutLitP39N28 : ℕ := precomputed% 10816 0xb2fc2c7caffde8e2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP39) (slot (80 * 1260) 57 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `39`, even sector. -/
def evenOutLitP39N28 : ℕ := precomputed% 6400 0x7a1e91e5fbd08145
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP39) (slot (80 * 1257) 57 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N28 : oddOut 39 28 = oddOutLitP39N28 ∧
    evenOut 39 28 = evenOutLitP39N28 := by
  have h0 := oddGramNodesP39_spec 56
  have h1 := oddGramNodesP39_spec 57
  have h2 := evenGramNodesP39_spec 56
  have h3 := evenGramNodesP39_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N28 : slot 128 (25 * (25 + 1)) (oddOut 39 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 28) = 1 := by
  rw [gramOutP39N28.1, gramOutP39N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `39`, odd sector. -/
def oddOutLitP39N29 : ℕ := precomputed% 10816 0x1ea2cc7ce91c5beb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP39) (slot (80 * 1260) 59 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `39`, even sector. -/
def evenOutLitP39N29 : ℕ := precomputed% 6400 0x21387b8c3bbe3afd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP39) (slot (80 * 1257) 59 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N29 : oddOut 39 29 = oddOutLitP39N29 ∧
    evenOut 39 29 = evenOutLitP39N29 := by
  have h0 := oddGramNodesP39_spec 58
  have h1 := oddGramNodesP39_spec 59
  have h2 := evenGramNodesP39_spec 58
  have h3 := evenGramNodesP39_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N29 : slot 128 (25 * (25 + 1)) (oddOut 39 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 29) = 1 := by
  rw [gramOutP39N29.1, gramOutP39N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `39`, odd sector. -/
def oddOutLitP39N30 : ℕ := precomputed% 10816 0x1263c94406ac3606
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP39) (slot (80 * 1260) 61 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `39`, even sector. -/
def evenOutLitP39N30 : ℕ := precomputed% 6400 0x01e8a4c23e6c245a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP39) (slot (80 * 1257) 61 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N30 : oddOut 39 30 = oddOutLitP39N30 ∧
    evenOut 39 30 = evenOutLitP39N30 := by
  have h0 := oddGramNodesP39_spec 60
  have h1 := oddGramNodesP39_spec 61
  have h2 := evenGramNodesP39_spec 60
  have h3 := evenGramNodesP39_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N30 : slot 128 (25 * (25 + 1)) (oddOut 39 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 30) = 1 := by
  rw [gramOutP39N30.1, gramOutP39N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `39`, odd sector. -/
def oddOutLitP39N31 : ℕ := precomputed% 10816 0x8628e73d1360e87e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP39) (slot (80 * 1260) 63 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `39`, even sector. -/
def evenOutLitP39N31 : ℕ := precomputed% 6400 0xb7f442c579b1275e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP39) (slot (80 * 1257) 63 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N31 : oddOut 39 31 = oddOutLitP39N31 ∧
    evenOut 39 31 = evenOutLitP39N31 := by
  have h0 := oddGramNodesP39_spec 62
  have h1 := oddGramNodesP39_spec 63
  have h2 := evenGramNodesP39_spec 62
  have h3 := evenGramNodesP39_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N31 : slot 128 (25 * (25 + 1)) (oddOut 39 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 31) = 1 := by
  rw [gramOutP39N31.1, gramOutP39N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B7 : ℕ := precomputed% 20800 0x9c6e2500793633d8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 28 : ℤ) * pairsWide 650 oddOutLitP39N28)
      ((gramNodeWeight 39 29 : ℤ) * pairsWide 650 oddOutLitP39N29))
      ((gramNodeWeight 39 30 : ℤ) * pairsWide 650 oddOutLitP39N30))
      ((gramNodeWeight 39 31 : ℤ) * pairsWide 650 oddOutLitP39N31))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B7 : (oddSumLitP39B7 : ℤ) =
    (gramNodeWeight 39 28 : ℤ) * pairsWide 650 (oddOut 39 28) +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 650 (oddOut 39 29) +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 650 (oddOut 39 30) +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 650 (oddOut 39 31) + zBias 256 650 := by
  rw [gramOutP39N28.1, gramOutP39N29.1, gramOutP39N30.1, gramOutP39N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B7 : ℕ := precomputed% 12160 0x6748cef05b08c066
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 28 : ℤ) * pairsWide 380 evenOutLitP39N28)
      ((gramNodeWeight 39 29 : ℤ) * pairsWide 380 evenOutLitP39N29))
      ((gramNodeWeight 39 30 : ℤ) * pairsWide 380 evenOutLitP39N30))
      ((gramNodeWeight 39 31 : ℤ) * pairsWide 380 evenOutLitP39N31))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B7 : (evenSumLitP39B7 : ℤ) =
    (gramNodeWeight 39 28 : ℤ) * pairsWide 380 (evenOut 39 28) +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 380 (evenOut 39 29) +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 380 (evenOut 39 30) +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 380 (evenOut 39 31) + zBias 256 380 := by
  rw [gramOutP39N28.2, gramOutP39N29.2, gramOutP39N30.2, gramOutP39N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
