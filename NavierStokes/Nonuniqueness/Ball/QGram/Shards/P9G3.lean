/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `9`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `9`, odd sector. -/
def oddOutLitP9N24 : ℕ := precomputed% 10816 0xb774600cb9324a63
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP9) (slot (80 * 1260) 49 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `9`, even sector. -/
def evenOutLitP9N24 : ℕ := precomputed% 6400 0xacc351cc9fc53b28
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP9) (slot (80 * 1257) 49 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N24 : oddOut 9 24 = oddOutLitP9N24 ∧
    evenOut 9 24 = evenOutLitP9N24 := by
  have h0 := oddGramNodesP9_spec 48
  have h1 := oddGramNodesP9_spec 49
  have h2 := evenGramNodesP9_spec 48
  have h3 := evenGramNodesP9_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N24 : slot 128 (25 * (25 + 1)) (oddOut 9 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 24) = 1 := by
  rw [gramOutP9N24.1, gramOutP9N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `9`, odd sector. -/
def oddOutLitP9N25 : ℕ := precomputed% 10816 0xbc635c1e1bbd13bb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP9) (slot (80 * 1260) 51 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `9`, even sector. -/
def evenOutLitP9N25 : ℕ := precomputed% 6400 0xab8aa0b342d8ea33
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP9) (slot (80 * 1257) 51 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N25 : oddOut 9 25 = oddOutLitP9N25 ∧
    evenOut 9 25 = evenOutLitP9N25 := by
  have h0 := oddGramNodesP9_spec 50
  have h1 := oddGramNodesP9_spec 51
  have h2 := evenGramNodesP9_spec 50
  have h3 := evenGramNodesP9_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N25 : slot 128 (25 * (25 + 1)) (oddOut 9 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 25) = 1 := by
  rw [gramOutP9N25.1, gramOutP9N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `9`, odd sector. -/
def oddOutLitP9N26 : ℕ := precomputed% 10816 0x0fa32021cbbe2559
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP9) (slot (80 * 1260) 53 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `9`, even sector. -/
def evenOutLitP9N26 : ℕ := precomputed% 6400 0xc67d196c62ed4a96
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP9) (slot (80 * 1257) 53 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N26 : oddOut 9 26 = oddOutLitP9N26 ∧
    evenOut 9 26 = evenOutLitP9N26 := by
  have h0 := oddGramNodesP9_spec 52
  have h1 := oddGramNodesP9_spec 53
  have h2 := evenGramNodesP9_spec 52
  have h3 := evenGramNodesP9_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N26 : slot 128 (25 * (25 + 1)) (oddOut 9 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 26) = 1 := by
  rw [gramOutP9N26.1, gramOutP9N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `9`, odd sector. -/
def oddOutLitP9N27 : ℕ := precomputed% 10816 0x70f9b4a4a94fb46f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP9) (slot (80 * 1260) 55 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `9`, even sector. -/
def evenOutLitP9N27 : ℕ := precomputed% 6400 0x0401f740a28f03c7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP9) (slot (80 * 1257) 55 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N27 : oddOut 9 27 = oddOutLitP9N27 ∧
    evenOut 9 27 = evenOutLitP9N27 := by
  have h0 := oddGramNodesP9_spec 54
  have h1 := oddGramNodesP9_spec 55
  have h2 := evenGramNodesP9_spec 54
  have h3 := evenGramNodesP9_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N27 : slot 128 (25 * (25 + 1)) (oddOut 9 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 27) = 1 := by
  rw [gramOutP9N27.1, gramOutP9N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `9`, odd sector, plus the
bias. -/
def oddSumLitP9B6 : ℕ := precomputed% 20800 0x6848e6411e91e51b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 24 : ℤ) * pairsWide 650 oddOutLitP9N24)
      ((gramNodeWeight 9 25 : ℤ) * pairsWide 650 oddOutLitP9N25))
      ((gramNodeWeight 9 26 : ℤ) * pairsWide 650 oddOutLitP9N26))
      ((gramNodeWeight 9 27 : ℤ) * pairsWide 650 oddOutLitP9N27))
    (zBias 256 650)))

/-- On panel `9`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP9B6 : (oddSumLitP9B6 : ℤ) =
    (gramNodeWeight 9 24 : ℤ) * pairsWide 650 (oddOut 9 24) +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 650 (oddOut 9 25) +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 650 (oddOut 9 26) +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 650 (oddOut 9 27) + zBias 256 650 := by
  rw [gramOutP9N24.1, gramOutP9N25.1, gramOutP9N26.1, gramOutP9N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `9`, even sector, plus the
bias. -/
def evenSumLitP9B6 : ℕ := precomputed% 12160 0x26131151cfd438fd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 24 : ℤ) * pairsWide 380 evenOutLitP9N24)
      ((gramNodeWeight 9 25 : ℤ) * pairsWide 380 evenOutLitP9N25))
      ((gramNodeWeight 9 26 : ℤ) * pairsWide 380 evenOutLitP9N26))
      ((gramNodeWeight 9 27 : ℤ) * pairsWide 380 evenOutLitP9N27))
    (zBias 256 380)))

/-- On panel `9`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP9B6 : (evenSumLitP9B6 : ℤ) =
    (gramNodeWeight 9 24 : ℤ) * pairsWide 380 (evenOut 9 24) +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 380 (evenOut 9 25) +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 380 (evenOut 9 26) +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 380 (evenOut 9 27) + zBias 256 380 := by
  rw [gramOutP9N24.2, gramOutP9N25.2, gramOutP9N26.2, gramOutP9N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `9`, odd sector. -/
def oddOutLitP9N28 : ℕ := precomputed% 10816 0x6633746d23663e63
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP9) (slot (80 * 1260) 57 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `9`, even sector. -/
def evenOutLitP9N28 : ℕ := precomputed% 6400 0x9d1e6024debd4f1a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP9) (slot (80 * 1257) 57 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N28 : oddOut 9 28 = oddOutLitP9N28 ∧
    evenOut 9 28 = evenOutLitP9N28 := by
  have h0 := oddGramNodesP9_spec 56
  have h1 := oddGramNodesP9_spec 57
  have h2 := evenGramNodesP9_spec 56
  have h3 := evenGramNodesP9_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N28 : slot 128 (25 * (25 + 1)) (oddOut 9 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 28) = 1 := by
  rw [gramOutP9N28.1, gramOutP9N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `9`, odd sector. -/
def oddOutLitP9N29 : ℕ := precomputed% 10816 0x7f9893441fd65cf2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP9) (slot (80 * 1260) 59 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `9`, even sector. -/
def evenOutLitP9N29 : ℕ := precomputed% 6400 0x2f793d8bd6f382a1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP9) (slot (80 * 1257) 59 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N29 : oddOut 9 29 = oddOutLitP9N29 ∧
    evenOut 9 29 = evenOutLitP9N29 := by
  have h0 := oddGramNodesP9_spec 58
  have h1 := oddGramNodesP9_spec 59
  have h2 := evenGramNodesP9_spec 58
  have h3 := evenGramNodesP9_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N29 : slot 128 (25 * (25 + 1)) (oddOut 9 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 29) = 1 := by
  rw [gramOutP9N29.1, gramOutP9N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `9`, odd sector. -/
def oddOutLitP9N30 : ℕ := precomputed% 10816 0xe201a69f7e53918f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP9) (slot (80 * 1260) 61 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `9`, even sector. -/
def evenOutLitP9N30 : ℕ := precomputed% 6400 0x52ae8990e5b61d29
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP9) (slot (80 * 1257) 61 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N30 : oddOut 9 30 = oddOutLitP9N30 ∧
    evenOut 9 30 = evenOutLitP9N30 := by
  have h0 := oddGramNodesP9_spec 60
  have h1 := oddGramNodesP9_spec 61
  have h2 := evenGramNodesP9_spec 60
  have h3 := evenGramNodesP9_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N30 : slot 128 (25 * (25 + 1)) (oddOut 9 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 30) = 1 := by
  rw [gramOutP9N30.1, gramOutP9N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `9`, odd sector. -/
def oddOutLitP9N31 : ℕ := precomputed% 10816 0x130be7979fb4af99
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP9) (slot (80 * 1260) 63 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `9`, even sector. -/
def evenOutLitP9N31 : ℕ := precomputed% 6400 0x89beb5262e288bc9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP9) (slot (80 * 1257) 63 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N31 : oddOut 9 31 = oddOutLitP9N31 ∧
    evenOut 9 31 = evenOutLitP9N31 := by
  have h0 := oddGramNodesP9_spec 62
  have h1 := oddGramNodesP9_spec 63
  have h2 := evenGramNodesP9_spec 62
  have h3 := evenGramNodesP9_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N31 : slot 128 (25 * (25 + 1)) (oddOut 9 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 31) = 1 := by
  rw [gramOutP9N31.1, gramOutP9N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `9`, odd sector, plus the
bias. -/
def oddSumLitP9B7 : ℕ := precomputed% 20800 0x211372a187ae47a0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 28 : ℤ) * pairsWide 650 oddOutLitP9N28)
      ((gramNodeWeight 9 29 : ℤ) * pairsWide 650 oddOutLitP9N29))
      ((gramNodeWeight 9 30 : ℤ) * pairsWide 650 oddOutLitP9N30))
      ((gramNodeWeight 9 31 : ℤ) * pairsWide 650 oddOutLitP9N31))
    (zBias 256 650)))

/-- On panel `9`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP9B7 : (oddSumLitP9B7 : ℤ) =
    (gramNodeWeight 9 28 : ℤ) * pairsWide 650 (oddOut 9 28) +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 650 (oddOut 9 29) +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 650 (oddOut 9 30) +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 650 (oddOut 9 31) + zBias 256 650 := by
  rw [gramOutP9N28.1, gramOutP9N29.1, gramOutP9N30.1, gramOutP9N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `9`, even sector, plus the
bias. -/
def evenSumLitP9B7 : ℕ := precomputed% 12160 0x0c615462193141c9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 28 : ℤ) * pairsWide 380 evenOutLitP9N28)
      ((gramNodeWeight 9 29 : ℤ) * pairsWide 380 evenOutLitP9N29))
      ((gramNodeWeight 9 30 : ℤ) * pairsWide 380 evenOutLitP9N30))
      ((gramNodeWeight 9 31 : ℤ) * pairsWide 380 evenOutLitP9N31))
    (zBias 256 380)))

/-- On panel `9`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP9B7 : (evenSumLitP9B7 : ℤ) =
    (gramNodeWeight 9 28 : ℤ) * pairsWide 380 (evenOut 9 28) +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 380 (evenOut 9 29) +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 380 (evenOut 9 30) +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 380 (evenOut 9 31) + zBias 256 380 := by
  rw [gramOutP9N28.2, gramOutP9N29.2, gramOutP9N30.2, gramOutP9N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
