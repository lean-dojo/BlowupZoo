/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `26`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `26`, odd sector. -/
def oddOutLitP26N24 : ℕ := precomputed% 10816 0x16c0eeae6da2a50c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP26) (slot (80 * 1260) 49 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `26`, even sector. -/
def evenOutLitP26N24 : ℕ := precomputed% 6400 0x621a5d4276e6bbb8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP26) (slot (80 * 1257) 49 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N24 : oddOut 26 24 = oddOutLitP26N24 ∧
    evenOut 26 24 = evenOutLitP26N24 := by
  have h0 := oddGramNodesP26_spec 48
  have h1 := oddGramNodesP26_spec 49
  have h2 := evenGramNodesP26_spec 48
  have h3 := evenGramNodesP26_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N24 : slot 128 (25 * (25 + 1)) (oddOut 26 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 24) = 1 := by
  rw [gramOutP26N24.1, gramOutP26N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `26`, odd sector. -/
def oddOutLitP26N25 : ℕ := precomputed% 10816 0xa5d939f9e88d5174
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP26) (slot (80 * 1260) 51 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `26`, even sector. -/
def evenOutLitP26N25 : ℕ := precomputed% 6400 0xd3450cf9e77e8be2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP26) (slot (80 * 1257) 51 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N25 : oddOut 26 25 = oddOutLitP26N25 ∧
    evenOut 26 25 = evenOutLitP26N25 := by
  have h0 := oddGramNodesP26_spec 50
  have h1 := oddGramNodesP26_spec 51
  have h2 := evenGramNodesP26_spec 50
  have h3 := evenGramNodesP26_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N25 : slot 128 (25 * (25 + 1)) (oddOut 26 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 25) = 1 := by
  rw [gramOutP26N25.1, gramOutP26N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `26`, odd sector. -/
def oddOutLitP26N26 : ℕ := precomputed% 10816 0xa53a0804a0fd240c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP26) (slot (80 * 1260) 53 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `26`, even sector. -/
def evenOutLitP26N26 : ℕ := precomputed% 6400 0x61913c883bc05394
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP26) (slot (80 * 1257) 53 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N26 : oddOut 26 26 = oddOutLitP26N26 ∧
    evenOut 26 26 = evenOutLitP26N26 := by
  have h0 := oddGramNodesP26_spec 52
  have h1 := oddGramNodesP26_spec 53
  have h2 := evenGramNodesP26_spec 52
  have h3 := evenGramNodesP26_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N26 : slot 128 (25 * (25 + 1)) (oddOut 26 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 26) = 1 := by
  rw [gramOutP26N26.1, gramOutP26N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `26`, odd sector. -/
def oddOutLitP26N27 : ℕ := precomputed% 10816 0x13a8030b4d4e2867
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP26) (slot (80 * 1260) 55 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `26`, even sector. -/
def evenOutLitP26N27 : ℕ := precomputed% 6400 0x7db47576acc00be1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP26) (slot (80 * 1257) 55 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N27 : oddOut 26 27 = oddOutLitP26N27 ∧
    evenOut 26 27 = evenOutLitP26N27 := by
  have h0 := oddGramNodesP26_spec 54
  have h1 := oddGramNodesP26_spec 55
  have h2 := evenGramNodesP26_spec 54
  have h3 := evenGramNodesP26_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N27 : slot 128 (25 * (25 + 1)) (oddOut 26 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 27) = 1 := by
  rw [gramOutP26N27.1, gramOutP26N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `26`, odd sector, plus the
bias. -/
def oddSumLitP26B6 : ℕ := precomputed% 20800 0x5944ac754d35c49b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 24 : ℤ) * pairsWide 650 oddOutLitP26N24)
      ((gramNodeWeight 26 25 : ℤ) * pairsWide 650 oddOutLitP26N25))
      ((gramNodeWeight 26 26 : ℤ) * pairsWide 650 oddOutLitP26N26))
      ((gramNodeWeight 26 27 : ℤ) * pairsWide 650 oddOutLitP26N27))
    (zBias 256 650)))

/-- On panel `26`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP26B6 : (oddSumLitP26B6 : ℤ) =
    (gramNodeWeight 26 24 : ℤ) * pairsWide 650 (oddOut 26 24) +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 650 (oddOut 26 25) +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 650 (oddOut 26 26) +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 650 (oddOut 26 27) + zBias 256 650 := by
  rw [gramOutP26N24.1, gramOutP26N25.1, gramOutP26N26.1, gramOutP26N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `26`, even sector, plus the
bias. -/
def evenSumLitP26B6 : ℕ := precomputed% 12160 0x0db23da3237dcdd7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 24 : ℤ) * pairsWide 380 evenOutLitP26N24)
      ((gramNodeWeight 26 25 : ℤ) * pairsWide 380 evenOutLitP26N25))
      ((gramNodeWeight 26 26 : ℤ) * pairsWide 380 evenOutLitP26N26))
      ((gramNodeWeight 26 27 : ℤ) * pairsWide 380 evenOutLitP26N27))
    (zBias 256 380)))

/-- On panel `26`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP26B6 : (evenSumLitP26B6 : ℤ) =
    (gramNodeWeight 26 24 : ℤ) * pairsWide 380 (evenOut 26 24) +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 380 (evenOut 26 25) +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 380 (evenOut 26 26) +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 380 (evenOut 26 27) + zBias 256 380 := by
  rw [gramOutP26N24.2, gramOutP26N25.2, gramOutP26N26.2, gramOutP26N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `26`, odd sector. -/
def oddOutLitP26N28 : ℕ := precomputed% 10816 0xf99a4e3ca3d68944
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP26) (slot (80 * 1260) 57 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `26`, even sector. -/
def evenOutLitP26N28 : ℕ := precomputed% 6400 0xe055c44d3ae03022
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP26) (slot (80 * 1257) 57 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N28 : oddOut 26 28 = oddOutLitP26N28 ∧
    evenOut 26 28 = evenOutLitP26N28 := by
  have h0 := oddGramNodesP26_spec 56
  have h1 := oddGramNodesP26_spec 57
  have h2 := evenGramNodesP26_spec 56
  have h3 := evenGramNodesP26_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N28 : slot 128 (25 * (25 + 1)) (oddOut 26 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 28) = 1 := by
  rw [gramOutP26N28.1, gramOutP26N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `26`, odd sector. -/
def oddOutLitP26N29 : ℕ := precomputed% 10816 0x6b11832d82a8ffce
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP26) (slot (80 * 1260) 59 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `26`, even sector. -/
def evenOutLitP26N29 : ℕ := precomputed% 6400 0x3f616b4607bc2d51
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP26) (slot (80 * 1257) 59 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N29 : oddOut 26 29 = oddOutLitP26N29 ∧
    evenOut 26 29 = evenOutLitP26N29 := by
  have h0 := oddGramNodesP26_spec 58
  have h1 := oddGramNodesP26_spec 59
  have h2 := evenGramNodesP26_spec 58
  have h3 := evenGramNodesP26_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N29 : slot 128 (25 * (25 + 1)) (oddOut 26 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 29) = 1 := by
  rw [gramOutP26N29.1, gramOutP26N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `26`, odd sector. -/
def oddOutLitP26N30 : ℕ := precomputed% 10816 0xca9c44b58dbdd362
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP26) (slot (80 * 1260) 61 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `26`, even sector. -/
def evenOutLitP26N30 : ℕ := precomputed% 6400 0x6a8f518479e8b412
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP26) (slot (80 * 1257) 61 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N30 : oddOut 26 30 = oddOutLitP26N30 ∧
    evenOut 26 30 = evenOutLitP26N30 := by
  have h0 := oddGramNodesP26_spec 60
  have h1 := oddGramNodesP26_spec 61
  have h2 := evenGramNodesP26_spec 60
  have h3 := evenGramNodesP26_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N30 : slot 128 (25 * (25 + 1)) (oddOut 26 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 30) = 1 := by
  rw [gramOutP26N30.1, gramOutP26N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `26`, odd sector. -/
def oddOutLitP26N31 : ℕ := precomputed% 10816 0x93191498e6053164
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP26) (slot (80 * 1260) 63 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `26`, even sector. -/
def evenOutLitP26N31 : ℕ := precomputed% 6400 0xca7c86122cf946f3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP26) (slot (80 * 1257) 63 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N31 : oddOut 26 31 = oddOutLitP26N31 ∧
    evenOut 26 31 = evenOutLitP26N31 := by
  have h0 := oddGramNodesP26_spec 62
  have h1 := oddGramNodesP26_spec 63
  have h2 := evenGramNodesP26_spec 62
  have h3 := evenGramNodesP26_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N31 : slot 128 (25 * (25 + 1)) (oddOut 26 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 31) = 1 := by
  rw [gramOutP26N31.1, gramOutP26N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `26`, odd sector, plus the
bias. -/
def oddSumLitP26B7 : ℕ := precomputed% 20800 0xda06568e78c7320d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 28 : ℤ) * pairsWide 650 oddOutLitP26N28)
      ((gramNodeWeight 26 29 : ℤ) * pairsWide 650 oddOutLitP26N29))
      ((gramNodeWeight 26 30 : ℤ) * pairsWide 650 oddOutLitP26N30))
      ((gramNodeWeight 26 31 : ℤ) * pairsWide 650 oddOutLitP26N31))
    (zBias 256 650)))

/-- On panel `26`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP26B7 : (oddSumLitP26B7 : ℤ) =
    (gramNodeWeight 26 28 : ℤ) * pairsWide 650 (oddOut 26 28) +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 650 (oddOut 26 29) +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 650 (oddOut 26 30) +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 650 (oddOut 26 31) + zBias 256 650 := by
  rw [gramOutP26N28.1, gramOutP26N29.1, gramOutP26N30.1, gramOutP26N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `26`, even sector, plus the
bias. -/
def evenSumLitP26B7 : ℕ := precomputed% 12160 0xdf7ef1c553bcadf2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 28 : ℤ) * pairsWide 380 evenOutLitP26N28)
      ((gramNodeWeight 26 29 : ℤ) * pairsWide 380 evenOutLitP26N29))
      ((gramNodeWeight 26 30 : ℤ) * pairsWide 380 evenOutLitP26N30))
      ((gramNodeWeight 26 31 : ℤ) * pairsWide 380 evenOutLitP26N31))
    (zBias 256 380)))

/-- On panel `26`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP26B7 : (evenSumLitP26B7 : ℤ) =
    (gramNodeWeight 26 28 : ℤ) * pairsWide 380 (evenOut 26 28) +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 380 (evenOut 26 29) +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 380 (evenOut 26 30) +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 380 (evenOut 26 31) + zBias 256 380 := by
  rw [gramOutP26N28.2, gramOutP26N29.2, gramOutP26N30.2, gramOutP26N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
