/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `8`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `8`, odd sector. -/
def oddOutLitP8N24 : ℕ := precomputed% 10816 0x6bc8edd1374e0cf7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP8) (slot (80 * 1260) 49 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `8`, even sector. -/
def evenOutLitP8N24 : ℕ := precomputed% 6400 0x5160e2c5e9f45174
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP8) (slot (80 * 1257) 49 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N24 : oddOut 8 24 = oddOutLitP8N24 ∧
    evenOut 8 24 = evenOutLitP8N24 := by
  have h0 := oddGramNodesP8_spec 48
  have h1 := oddGramNodesP8_spec 49
  have h2 := evenGramNodesP8_spec 48
  have h3 := evenGramNodesP8_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N24 : slot 128 (25 * (25 + 1)) (oddOut 8 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 24) = 1 := by
  rw [gramOutP8N24.1, gramOutP8N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `8`, odd sector. -/
def oddOutLitP8N25 : ℕ := precomputed% 10816 0xb32ddd90df1f3a85
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP8) (slot (80 * 1260) 51 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `8`, even sector. -/
def evenOutLitP8N25 : ℕ := precomputed% 6400 0xa20f17cbff10dcb6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP8) (slot (80 * 1257) 51 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N25 : oddOut 8 25 = oddOutLitP8N25 ∧
    evenOut 8 25 = evenOutLitP8N25 := by
  have h0 := oddGramNodesP8_spec 50
  have h1 := oddGramNodesP8_spec 51
  have h2 := evenGramNodesP8_spec 50
  have h3 := evenGramNodesP8_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N25 : slot 128 (25 * (25 + 1)) (oddOut 8 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 25) = 1 := by
  rw [gramOutP8N25.1, gramOutP8N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `8`, odd sector. -/
def oddOutLitP8N26 : ℕ := precomputed% 10816 0xe932cfb85b04bfef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP8) (slot (80 * 1260) 53 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `8`, even sector. -/
def evenOutLitP8N26 : ℕ := precomputed% 6400 0x6d638122f03d933b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP8) (slot (80 * 1257) 53 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N26 : oddOut 8 26 = oddOutLitP8N26 ∧
    evenOut 8 26 = evenOutLitP8N26 := by
  have h0 := oddGramNodesP8_spec 52
  have h1 := oddGramNodesP8_spec 53
  have h2 := evenGramNodesP8_spec 52
  have h3 := evenGramNodesP8_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N26 : slot 128 (25 * (25 + 1)) (oddOut 8 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 26) = 1 := by
  rw [gramOutP8N26.1, gramOutP8N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `8`, odd sector. -/
def oddOutLitP8N27 : ℕ := precomputed% 10816 0x48a3ecd2e6697089
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP8) (slot (80 * 1260) 55 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `8`, even sector. -/
def evenOutLitP8N27 : ℕ := precomputed% 6400 0x89aaf2b83c9c72b9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP8) (slot (80 * 1257) 55 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N27 : oddOut 8 27 = oddOutLitP8N27 ∧
    evenOut 8 27 = evenOutLitP8N27 := by
  have h0 := oddGramNodesP8_spec 54
  have h1 := oddGramNodesP8_spec 55
  have h2 := evenGramNodesP8_spec 54
  have h3 := evenGramNodesP8_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N27 : slot 128 (25 * (25 + 1)) (oddOut 8 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 27) = 1 := by
  rw [gramOutP8N27.1, gramOutP8N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B6 : ℕ := precomputed% 20800 0xceabbfc6169f0c28
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 24 : ℤ) * pairsWide 650 oddOutLitP8N24)
      ((gramNodeWeight 8 25 : ℤ) * pairsWide 650 oddOutLitP8N25))
      ((gramNodeWeight 8 26 : ℤ) * pairsWide 650 oddOutLitP8N26))
      ((gramNodeWeight 8 27 : ℤ) * pairsWide 650 oddOutLitP8N27))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B6 : (oddSumLitP8B6 : ℤ) =
    (gramNodeWeight 8 24 : ℤ) * pairsWide 650 (oddOut 8 24) +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 650 (oddOut 8 25) +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 650 (oddOut 8 26) +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 650 (oddOut 8 27) + zBias 256 650 := by
  rw [gramOutP8N24.1, gramOutP8N25.1, gramOutP8N26.1, gramOutP8N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B6 : ℕ := precomputed% 12160 0x5aa55b383c0d7fd1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 24 : ℤ) * pairsWide 380 evenOutLitP8N24)
      ((gramNodeWeight 8 25 : ℤ) * pairsWide 380 evenOutLitP8N25))
      ((gramNodeWeight 8 26 : ℤ) * pairsWide 380 evenOutLitP8N26))
      ((gramNodeWeight 8 27 : ℤ) * pairsWide 380 evenOutLitP8N27))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B6 : (evenSumLitP8B6 : ℤ) =
    (gramNodeWeight 8 24 : ℤ) * pairsWide 380 (evenOut 8 24) +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 380 (evenOut 8 25) +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 380 (evenOut 8 26) +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 380 (evenOut 8 27) + zBias 256 380 := by
  rw [gramOutP8N24.2, gramOutP8N25.2, gramOutP8N26.2, gramOutP8N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `8`, odd sector. -/
def oddOutLitP8N28 : ℕ := precomputed% 10816 0x65dcd61407071f94
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP8) (slot (80 * 1260) 57 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `8`, even sector. -/
def evenOutLitP8N28 : ℕ := precomputed% 6400 0x24a4e32d9da3dc2b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP8) (slot (80 * 1257) 57 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N28 : oddOut 8 28 = oddOutLitP8N28 ∧
    evenOut 8 28 = evenOutLitP8N28 := by
  have h0 := oddGramNodesP8_spec 56
  have h1 := oddGramNodesP8_spec 57
  have h2 := evenGramNodesP8_spec 56
  have h3 := evenGramNodesP8_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N28 : slot 128 (25 * (25 + 1)) (oddOut 8 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 28) = 1 := by
  rw [gramOutP8N28.1, gramOutP8N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `8`, odd sector. -/
def oddOutLitP8N29 : ℕ := precomputed% 10816 0x94de5314c16c7aac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP8) (slot (80 * 1260) 59 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `8`, even sector. -/
def evenOutLitP8N29 : ℕ := precomputed% 6400 0x38eb96935989088c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP8) (slot (80 * 1257) 59 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N29 : oddOut 8 29 = oddOutLitP8N29 ∧
    evenOut 8 29 = evenOutLitP8N29 := by
  have h0 := oddGramNodesP8_spec 58
  have h1 := oddGramNodesP8_spec 59
  have h2 := evenGramNodesP8_spec 58
  have h3 := evenGramNodesP8_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N29 : slot 128 (25 * (25 + 1)) (oddOut 8 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 29) = 1 := by
  rw [gramOutP8N29.1, gramOutP8N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `8`, odd sector. -/
def oddOutLitP8N30 : ℕ := precomputed% 10816 0xa5a44c17bbf53288
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP8) (slot (80 * 1260) 61 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `8`, even sector. -/
def evenOutLitP8N30 : ℕ := precomputed% 6400 0x285a997dbba4edd3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP8) (slot (80 * 1257) 61 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N30 : oddOut 8 30 = oddOutLitP8N30 ∧
    evenOut 8 30 = evenOutLitP8N30 := by
  have h0 := oddGramNodesP8_spec 60
  have h1 := oddGramNodesP8_spec 61
  have h2 := evenGramNodesP8_spec 60
  have h3 := evenGramNodesP8_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N30 : slot 128 (25 * (25 + 1)) (oddOut 8 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 30) = 1 := by
  rw [gramOutP8N30.1, gramOutP8N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `8`, odd sector. -/
def oddOutLitP8N31 : ℕ := precomputed% 10816 0x5938257fd2ad73dc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP8) (slot (80 * 1260) 63 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `8`, even sector. -/
def evenOutLitP8N31 : ℕ := precomputed% 6400 0xfd9b0507c7169a11
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP8) (slot (80 * 1257) 63 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N31 : oddOut 8 31 = oddOutLitP8N31 ∧
    evenOut 8 31 = evenOutLitP8N31 := by
  have h0 := oddGramNodesP8_spec 62
  have h1 := oddGramNodesP8_spec 63
  have h2 := evenGramNodesP8_spec 62
  have h3 := evenGramNodesP8_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N31 : slot 128 (25 * (25 + 1)) (oddOut 8 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 31) = 1 := by
  rw [gramOutP8N31.1, gramOutP8N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B7 : ℕ := precomputed% 20800 0x77052417a292a758
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 28 : ℤ) * pairsWide 650 oddOutLitP8N28)
      ((gramNodeWeight 8 29 : ℤ) * pairsWide 650 oddOutLitP8N29))
      ((gramNodeWeight 8 30 : ℤ) * pairsWide 650 oddOutLitP8N30))
      ((gramNodeWeight 8 31 : ℤ) * pairsWide 650 oddOutLitP8N31))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B7 : (oddSumLitP8B7 : ℤ) =
    (gramNodeWeight 8 28 : ℤ) * pairsWide 650 (oddOut 8 28) +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 650 (oddOut 8 29) +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 650 (oddOut 8 30) +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 650 (oddOut 8 31) + zBias 256 650 := by
  rw [gramOutP8N28.1, gramOutP8N29.1, gramOutP8N30.1, gramOutP8N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B7 : ℕ := precomputed% 12160 0x957f93e8c0b3c98a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 28 : ℤ) * pairsWide 380 evenOutLitP8N28)
      ((gramNodeWeight 8 29 : ℤ) * pairsWide 380 evenOutLitP8N29))
      ((gramNodeWeight 8 30 : ℤ) * pairsWide 380 evenOutLitP8N30))
      ((gramNodeWeight 8 31 : ℤ) * pairsWide 380 evenOutLitP8N31))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B7 : (evenSumLitP8B7 : ℤ) =
    (gramNodeWeight 8 28 : ℤ) * pairsWide 380 (evenOut 8 28) +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 380 (evenOut 8 29) +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 380 (evenOut 8 30) +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 380 (evenOut 8 31) + zBias 256 380 := by
  rw [gramOutP8N28.2, gramOutP8N29.2, gramOutP8N30.2, gramOutP8N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
