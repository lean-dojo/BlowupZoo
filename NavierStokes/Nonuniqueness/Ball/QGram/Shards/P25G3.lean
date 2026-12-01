/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `25`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `25`, odd sector. -/
def oddOutLitP25N24 : ℕ := precomputed% 10816 0x25035fbf477bb786
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP25) (slot (80 * 1260) 49 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `25`, even sector. -/
def evenOutLitP25N24 : ℕ := precomputed% 6400 0x5c8e4806c8e04a47
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP25) (slot (80 * 1257) 49 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N24 : oddOut 25 24 = oddOutLitP25N24 ∧
    evenOut 25 24 = evenOutLitP25N24 := by
  have h0 := oddGramNodesP25_spec 48
  have h1 := oddGramNodesP25_spec 49
  have h2 := evenGramNodesP25_spec 48
  have h3 := evenGramNodesP25_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N24 : slot 128 (25 * (25 + 1)) (oddOut 25 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 24) = 1 := by
  rw [gramOutP25N24.1, gramOutP25N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `25`, odd sector. -/
def oddOutLitP25N25 : ℕ := precomputed% 10816 0x3f2a2e7e11a9e3fe
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP25) (slot (80 * 1260) 51 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `25`, even sector. -/
def evenOutLitP25N25 : ℕ := precomputed% 6400 0x8a96d392d4f9ea2a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP25) (slot (80 * 1257) 51 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N25 : oddOut 25 25 = oddOutLitP25N25 ∧
    evenOut 25 25 = evenOutLitP25N25 := by
  have h0 := oddGramNodesP25_spec 50
  have h1 := oddGramNodesP25_spec 51
  have h2 := evenGramNodesP25_spec 50
  have h3 := evenGramNodesP25_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N25 : slot 128 (25 * (25 + 1)) (oddOut 25 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 25) = 1 := by
  rw [gramOutP25N25.1, gramOutP25N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `25`, odd sector. -/
def oddOutLitP25N26 : ℕ := precomputed% 10816 0x1fd46b00ed54ffc1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP25) (slot (80 * 1260) 53 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `25`, even sector. -/
def evenOutLitP25N26 : ℕ := precomputed% 6400 0x46373af9b6b68d07
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP25) (slot (80 * 1257) 53 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N26 : oddOut 25 26 = oddOutLitP25N26 ∧
    evenOut 25 26 = evenOutLitP25N26 := by
  have h0 := oddGramNodesP25_spec 52
  have h1 := oddGramNodesP25_spec 53
  have h2 := evenGramNodesP25_spec 52
  have h3 := evenGramNodesP25_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N26 : slot 128 (25 * (25 + 1)) (oddOut 25 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 26) = 1 := by
  rw [gramOutP25N26.1, gramOutP25N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `25`, odd sector. -/
def oddOutLitP25N27 : ℕ := precomputed% 10816 0x84c0b24e557c2631
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP25) (slot (80 * 1260) 55 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `25`, even sector. -/
def evenOutLitP25N27 : ℕ := precomputed% 6400 0xda407e28e64307f1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP25) (slot (80 * 1257) 55 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N27 : oddOut 25 27 = oddOutLitP25N27 ∧
    evenOut 25 27 = evenOutLitP25N27 := by
  have h0 := oddGramNodesP25_spec 54
  have h1 := oddGramNodesP25_spec 55
  have h2 := evenGramNodesP25_spec 54
  have h3 := evenGramNodesP25_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N27 : slot 128 (25 * (25 + 1)) (oddOut 25 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 27) = 1 := by
  rw [gramOutP25N27.1, gramOutP25N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B6 : ℕ := precomputed% 20800 0x93e7276ad02dd33e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 24 : ℤ) * pairsWide 650 oddOutLitP25N24)
      ((gramNodeWeight 25 25 : ℤ) * pairsWide 650 oddOutLitP25N25))
      ((gramNodeWeight 25 26 : ℤ) * pairsWide 650 oddOutLitP25N26))
      ((gramNodeWeight 25 27 : ℤ) * pairsWide 650 oddOutLitP25N27))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B6 : (oddSumLitP25B6 : ℤ) =
    (gramNodeWeight 25 24 : ℤ) * pairsWide 650 (oddOut 25 24) +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 650 (oddOut 25 25) +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 650 (oddOut 25 26) +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 650 (oddOut 25 27) + zBias 256 650 := by
  rw [gramOutP25N24.1, gramOutP25N25.1, gramOutP25N26.1, gramOutP25N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B6 : ℕ := precomputed% 12160 0xcac3932977b4d83d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 24 : ℤ) * pairsWide 380 evenOutLitP25N24)
      ((gramNodeWeight 25 25 : ℤ) * pairsWide 380 evenOutLitP25N25))
      ((gramNodeWeight 25 26 : ℤ) * pairsWide 380 evenOutLitP25N26))
      ((gramNodeWeight 25 27 : ℤ) * pairsWide 380 evenOutLitP25N27))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B6 : (evenSumLitP25B6 : ℤ) =
    (gramNodeWeight 25 24 : ℤ) * pairsWide 380 (evenOut 25 24) +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 380 (evenOut 25 25) +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 380 (evenOut 25 26) +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 380 (evenOut 25 27) + zBias 256 380 := by
  rw [gramOutP25N24.2, gramOutP25N25.2, gramOutP25N26.2, gramOutP25N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `25`, odd sector. -/
def oddOutLitP25N28 : ℕ := precomputed% 10816 0x9f6c86ed0c6e3562
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP25) (slot (80 * 1260) 57 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `25`, even sector. -/
def evenOutLitP25N28 : ℕ := precomputed% 6400 0x385928122cec278f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP25) (slot (80 * 1257) 57 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N28 : oddOut 25 28 = oddOutLitP25N28 ∧
    evenOut 25 28 = evenOutLitP25N28 := by
  have h0 := oddGramNodesP25_spec 56
  have h1 := oddGramNodesP25_spec 57
  have h2 := evenGramNodesP25_spec 56
  have h3 := evenGramNodesP25_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N28 : slot 128 (25 * (25 + 1)) (oddOut 25 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 28) = 1 := by
  rw [gramOutP25N28.1, gramOutP25N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `25`, odd sector. -/
def oddOutLitP25N29 : ℕ := precomputed% 10816 0x5148805d20b0a8bf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP25) (slot (80 * 1260) 59 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `25`, even sector. -/
def evenOutLitP25N29 : ℕ := precomputed% 6400 0xd59cb34fe0b52fad
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP25) (slot (80 * 1257) 59 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N29 : oddOut 25 29 = oddOutLitP25N29 ∧
    evenOut 25 29 = evenOutLitP25N29 := by
  have h0 := oddGramNodesP25_spec 58
  have h1 := oddGramNodesP25_spec 59
  have h2 := evenGramNodesP25_spec 58
  have h3 := evenGramNodesP25_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N29 : slot 128 (25 * (25 + 1)) (oddOut 25 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 29) = 1 := by
  rw [gramOutP25N29.1, gramOutP25N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `25`, odd sector. -/
def oddOutLitP25N30 : ℕ := precomputed% 10816 0x967e348492ea0161
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP25) (slot (80 * 1260) 61 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `25`, even sector. -/
def evenOutLitP25N30 : ℕ := precomputed% 6400 0xddef02f5381fd1e5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP25) (slot (80 * 1257) 61 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N30 : oddOut 25 30 = oddOutLitP25N30 ∧
    evenOut 25 30 = evenOutLitP25N30 := by
  have h0 := oddGramNodesP25_spec 60
  have h1 := oddGramNodesP25_spec 61
  have h2 := evenGramNodesP25_spec 60
  have h3 := evenGramNodesP25_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N30 : slot 128 (25 * (25 + 1)) (oddOut 25 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 30) = 1 := by
  rw [gramOutP25N30.1, gramOutP25N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `25`, odd sector. -/
def oddOutLitP25N31 : ℕ := precomputed% 10816 0xb922ce78a6b7d29b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP25) (slot (80 * 1260) 63 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `25`, even sector. -/
def evenOutLitP25N31 : ℕ := precomputed% 6400 0x341538d070b73fe7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP25) (slot (80 * 1257) 63 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N31 : oddOut 25 31 = oddOutLitP25N31 ∧
    evenOut 25 31 = evenOutLitP25N31 := by
  have h0 := oddGramNodesP25_spec 62
  have h1 := oddGramNodesP25_spec 63
  have h2 := evenGramNodesP25_spec 62
  have h3 := evenGramNodesP25_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N31 : slot 128 (25 * (25 + 1)) (oddOut 25 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 31) = 1 := by
  rw [gramOutP25N31.1, gramOutP25N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B7 : ℕ := precomputed% 20800 0x512a8a52c74ab8d5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 28 : ℤ) * pairsWide 650 oddOutLitP25N28)
      ((gramNodeWeight 25 29 : ℤ) * pairsWide 650 oddOutLitP25N29))
      ((gramNodeWeight 25 30 : ℤ) * pairsWide 650 oddOutLitP25N30))
      ((gramNodeWeight 25 31 : ℤ) * pairsWide 650 oddOutLitP25N31))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B7 : (oddSumLitP25B7 : ℤ) =
    (gramNodeWeight 25 28 : ℤ) * pairsWide 650 (oddOut 25 28) +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 650 (oddOut 25 29) +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 650 (oddOut 25 30) +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 650 (oddOut 25 31) + zBias 256 650 := by
  rw [gramOutP25N28.1, gramOutP25N29.1, gramOutP25N30.1, gramOutP25N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B7 : ℕ := precomputed% 12160 0xbb728f17623429a8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 28 : ℤ) * pairsWide 380 evenOutLitP25N28)
      ((gramNodeWeight 25 29 : ℤ) * pairsWide 380 evenOutLitP25N29))
      ((gramNodeWeight 25 30 : ℤ) * pairsWide 380 evenOutLitP25N30))
      ((gramNodeWeight 25 31 : ℤ) * pairsWide 380 evenOutLitP25N31))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B7 : (evenSumLitP25B7 : ℤ) =
    (gramNodeWeight 25 28 : ℤ) * pairsWide 380 (evenOut 25 28) +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 380 (evenOut 25 29) +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 380 (evenOut 25 30) +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 380 (evenOut 25 31) + zBias 256 380 := by
  rw [gramOutP25N28.2, gramOutP25N29.2, gramOutP25N30.2, gramOutP25N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
