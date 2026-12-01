/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `14`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `14`, odd sector. -/
def oddOutLitP14N24 : ℕ := precomputed% 10816 0x4e04b719a0de43ba
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP14) (slot (80 * 1260) 49 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `14`, even sector. -/
def evenOutLitP14N24 : ℕ := precomputed% 6400 0x34417c47d62cdb49
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP14) (slot (80 * 1257) 49 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N24 : oddOut 14 24 = oddOutLitP14N24 ∧
    evenOut 14 24 = evenOutLitP14N24 := by
  have h0 := oddGramNodesP14_spec 48
  have h1 := oddGramNodesP14_spec 49
  have h2 := evenGramNodesP14_spec 48
  have h3 := evenGramNodesP14_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N24 : slot 128 (25 * (25 + 1)) (oddOut 14 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 24) = 1 := by
  rw [gramOutP14N24.1, gramOutP14N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `14`, odd sector. -/
def oddOutLitP14N25 : ℕ := precomputed% 10816 0xbc3cdea89810188e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP14) (slot (80 * 1260) 51 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `14`, even sector. -/
def evenOutLitP14N25 : ℕ := precomputed% 6400 0x9f7e18d9bc5be0a3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP14) (slot (80 * 1257) 51 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N25 : oddOut 14 25 = oddOutLitP14N25 ∧
    evenOut 14 25 = evenOutLitP14N25 := by
  have h0 := oddGramNodesP14_spec 50
  have h1 := oddGramNodesP14_spec 51
  have h2 := evenGramNodesP14_spec 50
  have h3 := evenGramNodesP14_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N25 : slot 128 (25 * (25 + 1)) (oddOut 14 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 25) = 1 := by
  rw [gramOutP14N25.1, gramOutP14N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `14`, odd sector. -/
def oddOutLitP14N26 : ℕ := precomputed% 10816 0xedef642a49e201ab
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP14) (slot (80 * 1260) 53 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `14`, even sector. -/
def evenOutLitP14N26 : ℕ := precomputed% 6400 0xc1be2360eb67f718
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP14) (slot (80 * 1257) 53 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N26 : oddOut 14 26 = oddOutLitP14N26 ∧
    evenOut 14 26 = evenOutLitP14N26 := by
  have h0 := oddGramNodesP14_spec 52
  have h1 := oddGramNodesP14_spec 53
  have h2 := evenGramNodesP14_spec 52
  have h3 := evenGramNodesP14_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N26 : slot 128 (25 * (25 + 1)) (oddOut 14 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 26) = 1 := by
  rw [gramOutP14N26.1, gramOutP14N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `14`, odd sector. -/
def oddOutLitP14N27 : ℕ := precomputed% 10816 0x2c3a2d99a023ee4a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP14) (slot (80 * 1260) 55 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `14`, even sector. -/
def evenOutLitP14N27 : ℕ := precomputed% 6400 0xc6546595bdc59dad
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP14) (slot (80 * 1257) 55 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N27 : oddOut 14 27 = oddOutLitP14N27 ∧
    evenOut 14 27 = evenOutLitP14N27 := by
  have h0 := oddGramNodesP14_spec 54
  have h1 := oddGramNodesP14_spec 55
  have h2 := evenGramNodesP14_spec 54
  have h3 := evenGramNodesP14_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N27 : slot 128 (25 * (25 + 1)) (oddOut 14 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 27) = 1 := by
  rw [gramOutP14N27.1, gramOutP14N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `14`, odd sector, plus the
bias. -/
def oddSumLitP14B6 : ℕ := precomputed% 20800 0x93f1d1b4298557af
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 24 : ℤ) * pairsWide 650 oddOutLitP14N24)
      ((gramNodeWeight 14 25 : ℤ) * pairsWide 650 oddOutLitP14N25))
      ((gramNodeWeight 14 26 : ℤ) * pairsWide 650 oddOutLitP14N26))
      ((gramNodeWeight 14 27 : ℤ) * pairsWide 650 oddOutLitP14N27))
    (zBias 256 650)))

/-- On panel `14`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP14B6 : (oddSumLitP14B6 : ℤ) =
    (gramNodeWeight 14 24 : ℤ) * pairsWide 650 (oddOut 14 24) +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 650 (oddOut 14 25) +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 650 (oddOut 14 26) +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 650 (oddOut 14 27) + zBias 256 650 := by
  rw [gramOutP14N24.1, gramOutP14N25.1, gramOutP14N26.1, gramOutP14N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `14`, even sector, plus the
bias. -/
def evenSumLitP14B6 : ℕ := precomputed% 12160 0x738e1ed7857dc14d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 24 : ℤ) * pairsWide 380 evenOutLitP14N24)
      ((gramNodeWeight 14 25 : ℤ) * pairsWide 380 evenOutLitP14N25))
      ((gramNodeWeight 14 26 : ℤ) * pairsWide 380 evenOutLitP14N26))
      ((gramNodeWeight 14 27 : ℤ) * pairsWide 380 evenOutLitP14N27))
    (zBias 256 380)))

/-- On panel `14`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP14B6 : (evenSumLitP14B6 : ℤ) =
    (gramNodeWeight 14 24 : ℤ) * pairsWide 380 (evenOut 14 24) +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 380 (evenOut 14 25) +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 380 (evenOut 14 26) +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 380 (evenOut 14 27) + zBias 256 380 := by
  rw [gramOutP14N24.2, gramOutP14N25.2, gramOutP14N26.2, gramOutP14N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `14`, odd sector. -/
def oddOutLitP14N28 : ℕ := precomputed% 10816 0xd58ff424e07859d4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP14) (slot (80 * 1260) 57 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `14`, even sector. -/
def evenOutLitP14N28 : ℕ := precomputed% 6400 0xaf5268eba95b96a9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP14) (slot (80 * 1257) 57 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N28 : oddOut 14 28 = oddOutLitP14N28 ∧
    evenOut 14 28 = evenOutLitP14N28 := by
  have h0 := oddGramNodesP14_spec 56
  have h1 := oddGramNodesP14_spec 57
  have h2 := evenGramNodesP14_spec 56
  have h3 := evenGramNodesP14_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N28 : slot 128 (25 * (25 + 1)) (oddOut 14 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 28) = 1 := by
  rw [gramOutP14N28.1, gramOutP14N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `14`, odd sector. -/
def oddOutLitP14N29 : ℕ := precomputed% 10816 0x3d66811541e683a6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP14) (slot (80 * 1260) 59 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `14`, even sector. -/
def evenOutLitP14N29 : ℕ := precomputed% 6400 0x9bb6aa2b706d4412
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP14) (slot (80 * 1257) 59 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N29 : oddOut 14 29 = oddOutLitP14N29 ∧
    evenOut 14 29 = evenOutLitP14N29 := by
  have h0 := oddGramNodesP14_spec 58
  have h1 := oddGramNodesP14_spec 59
  have h2 := evenGramNodesP14_spec 58
  have h3 := evenGramNodesP14_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N29 : slot 128 (25 * (25 + 1)) (oddOut 14 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 29) = 1 := by
  rw [gramOutP14N29.1, gramOutP14N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `14`, odd sector. -/
def oddOutLitP14N30 : ℕ := precomputed% 10816 0x57214e02440e5d8c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP14) (slot (80 * 1260) 61 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `14`, even sector. -/
def evenOutLitP14N30 : ℕ := precomputed% 6400 0x6f94574bae0fe004
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP14) (slot (80 * 1257) 61 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N30 : oddOut 14 30 = oddOutLitP14N30 ∧
    evenOut 14 30 = evenOutLitP14N30 := by
  have h0 := oddGramNodesP14_spec 60
  have h1 := oddGramNodesP14_spec 61
  have h2 := evenGramNodesP14_spec 60
  have h3 := evenGramNodesP14_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N30 : slot 128 (25 * (25 + 1)) (oddOut 14 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 30) = 1 := by
  rw [gramOutP14N30.1, gramOutP14N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `14`, odd sector. -/
def oddOutLitP14N31 : ℕ := precomputed% 10816 0xad377f57d7252e73
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 14 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP14) (slot (80 * 1260) 63 oddGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `14`, even sector. -/
def evenOutLitP14N31 : ℕ := precomputed% 6400 0x790472fcf829cce1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 14 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP14) (slot (80 * 1257) 63 evenGramNodesP14)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `14` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 14 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP14N31 : oddOut 14 31 = oddOutLitP14N31 ∧
    evenOut 14 31 = evenOutLitP14N31 := by
  have h0 := oddGramNodesP14_spec 62
  have h1 := oddGramNodesP14_spec 63
  have h2 := evenGramNodesP14_spec 62
  have h3 := evenGramNodesP14_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `14`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP14N31 : slot 128 (25 * (25 + 1)) (oddOut 14 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 14 31) = 1 := by
  rw [gramOutP14N31.1, gramOutP14N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `14`, odd sector, plus the
bias. -/
def oddSumLitP14B7 : ℕ := precomputed% 20800 0x52be3512dc476348
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 28 : ℤ) * pairsWide 650 oddOutLitP14N28)
      ((gramNodeWeight 14 29 : ℤ) * pairsWide 650 oddOutLitP14N29))
      ((gramNodeWeight 14 30 : ℤ) * pairsWide 650 oddOutLitP14N30))
      ((gramNodeWeight 14 31 : ℤ) * pairsWide 650 oddOutLitP14N31))
    (zBias 256 650)))

/-- On panel `14`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP14B7 : (oddSumLitP14B7 : ℤ) =
    (gramNodeWeight 14 28 : ℤ) * pairsWide 650 (oddOut 14 28) +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 650 (oddOut 14 29) +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 650 (oddOut 14 30) +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 650 (oddOut 14 31) + zBias 256 650 := by
  rw [gramOutP14N28.1, gramOutP14N29.1, gramOutP14N30.1, gramOutP14N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `14`, even sector, plus the
bias. -/
def evenSumLitP14B7 : ℕ := precomputed% 12160 0x632a1fbb538b4784
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 14 28 : ℤ) * pairsWide 380 evenOutLitP14N28)
      ((gramNodeWeight 14 29 : ℤ) * pairsWide 380 evenOutLitP14N29))
      ((gramNodeWeight 14 30 : ℤ) * pairsWide 380 evenOutLitP14N30))
      ((gramNodeWeight 14 31 : ℤ) * pairsWide 380 evenOutLitP14N31))
    (zBias 256 380)))

/-- On panel `14`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP14B7 : (evenSumLitP14B7 : ℤ) =
    (gramNodeWeight 14 28 : ℤ) * pairsWide 380 (evenOut 14 28) +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 380 (evenOut 14 29) +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 380 (evenOut 14 30) +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 380 (evenOut 14 31) + zBias 256 380 := by
  rw [gramOutP14N28.2, gramOutP14N29.2, gramOutP14N30.2, gramOutP14N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
