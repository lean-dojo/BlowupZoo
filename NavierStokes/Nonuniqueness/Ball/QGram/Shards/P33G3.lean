/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `33`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `33`, odd sector. -/
def oddOutLitP33N24 : ℕ := precomputed% 10816 0x0078173fbb176429
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP33) (slot (80 * 1260) 49 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `33`, even sector. -/
def evenOutLitP33N24 : ℕ := precomputed% 6400 0x65828c8bbe8f5b70
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP33) (slot (80 * 1257) 49 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N24 : oddOut 33 24 = oddOutLitP33N24 ∧
    evenOut 33 24 = evenOutLitP33N24 := by
  have h0 := oddGramNodesP33_spec 48
  have h1 := oddGramNodesP33_spec 49
  have h2 := evenGramNodesP33_spec 48
  have h3 := evenGramNodesP33_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N24 : slot 128 (25 * (25 + 1)) (oddOut 33 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 24) = 1 := by
  rw [gramOutP33N24.1, gramOutP33N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `33`, odd sector. -/
def oddOutLitP33N25 : ℕ := precomputed% 10816 0x06fca2e32d748cc3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP33) (slot (80 * 1260) 51 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `33`, even sector. -/
def evenOutLitP33N25 : ℕ := precomputed% 6400 0xa01074ca0e2558d3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP33) (slot (80 * 1257) 51 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N25 : oddOut 33 25 = oddOutLitP33N25 ∧
    evenOut 33 25 = evenOutLitP33N25 := by
  have h0 := oddGramNodesP33_spec 50
  have h1 := oddGramNodesP33_spec 51
  have h2 := evenGramNodesP33_spec 50
  have h3 := evenGramNodesP33_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N25 : slot 128 (25 * (25 + 1)) (oddOut 33 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 25) = 1 := by
  rw [gramOutP33N25.1, gramOutP33N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `33`, odd sector. -/
def oddOutLitP33N26 : ℕ := precomputed% 10816 0x10d64c5806cab71f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP33) (slot (80 * 1260) 53 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `33`, even sector. -/
def evenOutLitP33N26 : ℕ := precomputed% 6400 0x922d4c9edd92df93
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP33) (slot (80 * 1257) 53 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N26 : oddOut 33 26 = oddOutLitP33N26 ∧
    evenOut 33 26 = evenOutLitP33N26 := by
  have h0 := oddGramNodesP33_spec 52
  have h1 := oddGramNodesP33_spec 53
  have h2 := evenGramNodesP33_spec 52
  have h3 := evenGramNodesP33_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N26 : slot 128 (25 * (25 + 1)) (oddOut 33 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 26) = 1 := by
  rw [gramOutP33N26.1, gramOutP33N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `33`, odd sector. -/
def oddOutLitP33N27 : ℕ := precomputed% 10816 0x5c5a24f5362c461c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP33) (slot (80 * 1260) 55 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `33`, even sector. -/
def evenOutLitP33N27 : ℕ := precomputed% 6400 0xf26dda4b2e471ef5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP33) (slot (80 * 1257) 55 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N27 : oddOut 33 27 = oddOutLitP33N27 ∧
    evenOut 33 27 = evenOutLitP33N27 := by
  have h0 := oddGramNodesP33_spec 54
  have h1 := oddGramNodesP33_spec 55
  have h2 := evenGramNodesP33_spec 54
  have h3 := evenGramNodesP33_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N27 : slot 128 (25 * (25 + 1)) (oddOut 33 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 27) = 1 := by
  rw [gramOutP33N27.1, gramOutP33N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B6 : ℕ := precomputed% 20800 0xaec7085b58abfea8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 24 : ℤ) * pairsWide 650 oddOutLitP33N24)
      ((gramNodeWeight 33 25 : ℤ) * pairsWide 650 oddOutLitP33N25))
      ((gramNodeWeight 33 26 : ℤ) * pairsWide 650 oddOutLitP33N26))
      ((gramNodeWeight 33 27 : ℤ) * pairsWide 650 oddOutLitP33N27))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B6 : (oddSumLitP33B6 : ℤ) =
    (gramNodeWeight 33 24 : ℤ) * pairsWide 650 (oddOut 33 24) +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 650 (oddOut 33 25) +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 650 (oddOut 33 26) +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 650 (oddOut 33 27) + zBias 256 650 := by
  rw [gramOutP33N24.1, gramOutP33N25.1, gramOutP33N26.1, gramOutP33N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B6 : ℕ := precomputed% 12160 0x11de7fcc8be32aaa
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 24 : ℤ) * pairsWide 380 evenOutLitP33N24)
      ((gramNodeWeight 33 25 : ℤ) * pairsWide 380 evenOutLitP33N25))
      ((gramNodeWeight 33 26 : ℤ) * pairsWide 380 evenOutLitP33N26))
      ((gramNodeWeight 33 27 : ℤ) * pairsWide 380 evenOutLitP33N27))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B6 : (evenSumLitP33B6 : ℤ) =
    (gramNodeWeight 33 24 : ℤ) * pairsWide 380 (evenOut 33 24) +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 380 (evenOut 33 25) +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 380 (evenOut 33 26) +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 380 (evenOut 33 27) + zBias 256 380 := by
  rw [gramOutP33N24.2, gramOutP33N25.2, gramOutP33N26.2, gramOutP33N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `33`, odd sector. -/
def oddOutLitP33N28 : ℕ := precomputed% 10816 0xb05b647a6dfbd984
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP33) (slot (80 * 1260) 57 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `33`, even sector. -/
def evenOutLitP33N28 : ℕ := precomputed% 6400 0xae282cf6bc2f0cd1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP33) (slot (80 * 1257) 57 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N28 : oddOut 33 28 = oddOutLitP33N28 ∧
    evenOut 33 28 = evenOutLitP33N28 := by
  have h0 := oddGramNodesP33_spec 56
  have h1 := oddGramNodesP33_spec 57
  have h2 := evenGramNodesP33_spec 56
  have h3 := evenGramNodesP33_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N28 : slot 128 (25 * (25 + 1)) (oddOut 33 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 28) = 1 := by
  rw [gramOutP33N28.1, gramOutP33N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `33`, odd sector. -/
def oddOutLitP33N29 : ℕ := precomputed% 10816 0xb7af1535a8eb73c4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP33) (slot (80 * 1260) 59 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `33`, even sector. -/
def evenOutLitP33N29 : ℕ := precomputed% 6400 0x1fd5a95c5b65e947
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP33) (slot (80 * 1257) 59 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N29 : oddOut 33 29 = oddOutLitP33N29 ∧
    evenOut 33 29 = evenOutLitP33N29 := by
  have h0 := oddGramNodesP33_spec 58
  have h1 := oddGramNodesP33_spec 59
  have h2 := evenGramNodesP33_spec 58
  have h3 := evenGramNodesP33_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N29 : slot 128 (25 * (25 + 1)) (oddOut 33 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 29) = 1 := by
  rw [gramOutP33N29.1, gramOutP33N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `33`, odd sector. -/
def oddOutLitP33N30 : ℕ := precomputed% 10816 0x274373cc1fdfd2b7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP33) (slot (80 * 1260) 61 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `33`, even sector. -/
def evenOutLitP33N30 : ℕ := precomputed% 6400 0x8da13b0a782caf7a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP33) (slot (80 * 1257) 61 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N30 : oddOut 33 30 = oddOutLitP33N30 ∧
    evenOut 33 30 = evenOutLitP33N30 := by
  have h0 := oddGramNodesP33_spec 60
  have h1 := oddGramNodesP33_spec 61
  have h2 := evenGramNodesP33_spec 60
  have h3 := evenGramNodesP33_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N30 : slot 128 (25 * (25 + 1)) (oddOut 33 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 30) = 1 := by
  rw [gramOutP33N30.1, gramOutP33N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `33`, odd sector. -/
def oddOutLitP33N31 : ℕ := precomputed% 10816 0x80941c375f10c6c2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP33) (slot (80 * 1260) 63 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `33`, even sector. -/
def evenOutLitP33N31 : ℕ := precomputed% 6400 0xc349eef58d52e83e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP33) (slot (80 * 1257) 63 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N31 : oddOut 33 31 = oddOutLitP33N31 ∧
    evenOut 33 31 = evenOutLitP33N31 := by
  have h0 := oddGramNodesP33_spec 62
  have h1 := oddGramNodesP33_spec 63
  have h2 := evenGramNodesP33_spec 62
  have h3 := evenGramNodesP33_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N31 : slot 128 (25 * (25 + 1)) (oddOut 33 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 31) = 1 := by
  rw [gramOutP33N31.1, gramOutP33N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B7 : ℕ := precomputed% 20800 0x110af5e5cf422910
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 28 : ℤ) * pairsWide 650 oddOutLitP33N28)
      ((gramNodeWeight 33 29 : ℤ) * pairsWide 650 oddOutLitP33N29))
      ((gramNodeWeight 33 30 : ℤ) * pairsWide 650 oddOutLitP33N30))
      ((gramNodeWeight 33 31 : ℤ) * pairsWide 650 oddOutLitP33N31))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B7 : (oddSumLitP33B7 : ℤ) =
    (gramNodeWeight 33 28 : ℤ) * pairsWide 650 (oddOut 33 28) +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 650 (oddOut 33 29) +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 650 (oddOut 33 30) +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 650 (oddOut 33 31) + zBias 256 650 := by
  rw [gramOutP33N28.1, gramOutP33N29.1, gramOutP33N30.1, gramOutP33N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B7 : ℕ := precomputed% 12160 0x2a9190a5c6bb6a85
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 28 : ℤ) * pairsWide 380 evenOutLitP33N28)
      ((gramNodeWeight 33 29 : ℤ) * pairsWide 380 evenOutLitP33N29))
      ((gramNodeWeight 33 30 : ℤ) * pairsWide 380 evenOutLitP33N30))
      ((gramNodeWeight 33 31 : ℤ) * pairsWide 380 evenOutLitP33N31))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B7 : (evenSumLitP33B7 : ℤ) =
    (gramNodeWeight 33 28 : ℤ) * pairsWide 380 (evenOut 33 28) +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 380 (evenOut 33 29) +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 380 (evenOut 33 30) +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 380 (evenOut 33 31) + zBias 256 380 := by
  rw [gramOutP33N28.2, gramOutP33N29.2, gramOutP33N30.2, gramOutP33N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
