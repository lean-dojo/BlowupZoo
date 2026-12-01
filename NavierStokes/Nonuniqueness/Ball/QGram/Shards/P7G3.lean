/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `7`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `7`, odd sector. -/
def oddOutLitP7N24 : ℕ := precomputed% 10816 0x5868206c74f49f2c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP7) (slot (80 * 1260) 49 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `7`, even sector. -/
def evenOutLitP7N24 : ℕ := precomputed% 6400 0x7b409a91234361ba
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP7) (slot (80 * 1257) 49 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N24 : oddOut 7 24 = oddOutLitP7N24 ∧
    evenOut 7 24 = evenOutLitP7N24 := by
  have h0 := oddGramNodesP7_spec 48
  have h1 := oddGramNodesP7_spec 49
  have h2 := evenGramNodesP7_spec 48
  have h3 := evenGramNodesP7_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N24 : slot 128 (25 * (25 + 1)) (oddOut 7 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 24) = 1 := by
  rw [gramOutP7N24.1, gramOutP7N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `7`, odd sector. -/
def oddOutLitP7N25 : ℕ := precomputed% 10816 0x799ce944c551fd39
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP7) (slot (80 * 1260) 51 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `7`, even sector. -/
def evenOutLitP7N25 : ℕ := precomputed% 6400 0x33645ee6f6e7e44c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP7) (slot (80 * 1257) 51 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N25 : oddOut 7 25 = oddOutLitP7N25 ∧
    evenOut 7 25 = evenOutLitP7N25 := by
  have h0 := oddGramNodesP7_spec 50
  have h1 := oddGramNodesP7_spec 51
  have h2 := evenGramNodesP7_spec 50
  have h3 := evenGramNodesP7_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N25 : slot 128 (25 * (25 + 1)) (oddOut 7 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 25) = 1 := by
  rw [gramOutP7N25.1, gramOutP7N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `7`, odd sector. -/
def oddOutLitP7N26 : ℕ := precomputed% 10816 0xcf0597ce0fdd2043
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP7) (slot (80 * 1260) 53 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `7`, even sector. -/
def evenOutLitP7N26 : ℕ := precomputed% 6400 0x45dabff5366a2733
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP7) (slot (80 * 1257) 53 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N26 : oddOut 7 26 = oddOutLitP7N26 ∧
    evenOut 7 26 = evenOutLitP7N26 := by
  have h0 := oddGramNodesP7_spec 52
  have h1 := oddGramNodesP7_spec 53
  have h2 := evenGramNodesP7_spec 52
  have h3 := evenGramNodesP7_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N26 : slot 128 (25 * (25 + 1)) (oddOut 7 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 26) = 1 := by
  rw [gramOutP7N26.1, gramOutP7N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `7`, odd sector. -/
def oddOutLitP7N27 : ℕ := precomputed% 10816 0x609266a538fa6b1c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP7) (slot (80 * 1260) 55 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `7`, even sector. -/
def evenOutLitP7N27 : ℕ := precomputed% 6400 0xb6ab037ba0b1e0b6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP7) (slot (80 * 1257) 55 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N27 : oddOut 7 27 = oddOutLitP7N27 ∧
    evenOut 7 27 = evenOutLitP7N27 := by
  have h0 := oddGramNodesP7_spec 54
  have h1 := oddGramNodesP7_spec 55
  have h2 := evenGramNodesP7_spec 54
  have h3 := evenGramNodesP7_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N27 : slot 128 (25 * (25 + 1)) (oddOut 7 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 27) = 1 := by
  rw [gramOutP7N27.1, gramOutP7N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `7`, odd sector, plus the
bias. -/
def oddSumLitP7B6 : ℕ := precomputed% 20800 0xe1e91005ea107086
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 24 : ℤ) * pairsWide 650 oddOutLitP7N24)
      ((gramNodeWeight 7 25 : ℤ) * pairsWide 650 oddOutLitP7N25))
      ((gramNodeWeight 7 26 : ℤ) * pairsWide 650 oddOutLitP7N26))
      ((gramNodeWeight 7 27 : ℤ) * pairsWide 650 oddOutLitP7N27))
    (zBias 256 650)))

/-- On panel `7`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP7B6 : (oddSumLitP7B6 : ℤ) =
    (gramNodeWeight 7 24 : ℤ) * pairsWide 650 (oddOut 7 24) +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 650 (oddOut 7 25) +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 650 (oddOut 7 26) +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 650 (oddOut 7 27) + zBias 256 650 := by
  rw [gramOutP7N24.1, gramOutP7N25.1, gramOutP7N26.1, gramOutP7N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `7`, even sector, plus the
bias. -/
def evenSumLitP7B6 : ℕ := precomputed% 12160 0xc4f3bf6dd4848e5f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 24 : ℤ) * pairsWide 380 evenOutLitP7N24)
      ((gramNodeWeight 7 25 : ℤ) * pairsWide 380 evenOutLitP7N25))
      ((gramNodeWeight 7 26 : ℤ) * pairsWide 380 evenOutLitP7N26))
      ((gramNodeWeight 7 27 : ℤ) * pairsWide 380 evenOutLitP7N27))
    (zBias 256 380)))

/-- On panel `7`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP7B6 : (evenSumLitP7B6 : ℤ) =
    (gramNodeWeight 7 24 : ℤ) * pairsWide 380 (evenOut 7 24) +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 380 (evenOut 7 25) +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 380 (evenOut 7 26) +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 380 (evenOut 7 27) + zBias 256 380 := by
  rw [gramOutP7N24.2, gramOutP7N25.2, gramOutP7N26.2, gramOutP7N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `7`, odd sector. -/
def oddOutLitP7N28 : ℕ := precomputed% 10816 0x724f3bf477c9d870
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP7) (slot (80 * 1260) 57 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `7`, even sector. -/
def evenOutLitP7N28 : ℕ := precomputed% 6400 0xe0aa825642ae30fa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP7) (slot (80 * 1257) 57 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N28 : oddOut 7 28 = oddOutLitP7N28 ∧
    evenOut 7 28 = evenOutLitP7N28 := by
  have h0 := oddGramNodesP7_spec 56
  have h1 := oddGramNodesP7_spec 57
  have h2 := evenGramNodesP7_spec 56
  have h3 := evenGramNodesP7_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N28 : slot 128 (25 * (25 + 1)) (oddOut 7 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 28) = 1 := by
  rw [gramOutP7N28.1, gramOutP7N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `7`, odd sector. -/
def oddOutLitP7N29 : ℕ := precomputed% 10816 0xf4af59cc0b3b1edd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP7) (slot (80 * 1260) 59 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `7`, even sector. -/
def evenOutLitP7N29 : ℕ := precomputed% 6400 0x7236ebd84f51f7c0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP7) (slot (80 * 1257) 59 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N29 : oddOut 7 29 = oddOutLitP7N29 ∧
    evenOut 7 29 = evenOutLitP7N29 := by
  have h0 := oddGramNodesP7_spec 58
  have h1 := oddGramNodesP7_spec 59
  have h2 := evenGramNodesP7_spec 58
  have h3 := evenGramNodesP7_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N29 : slot 128 (25 * (25 + 1)) (oddOut 7 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 29) = 1 := by
  rw [gramOutP7N29.1, gramOutP7N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `7`, odd sector. -/
def oddOutLitP7N30 : ℕ := precomputed% 10816 0xd7469b10f1e6f6de
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP7) (slot (80 * 1260) 61 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `7`, even sector. -/
def evenOutLitP7N30 : ℕ := precomputed% 6400 0x889a3945e211a3f9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP7) (slot (80 * 1257) 61 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N30 : oddOut 7 30 = oddOutLitP7N30 ∧
    evenOut 7 30 = evenOutLitP7N30 := by
  have h0 := oddGramNodesP7_spec 60
  have h1 := oddGramNodesP7_spec 61
  have h2 := evenGramNodesP7_spec 60
  have h3 := evenGramNodesP7_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N30 : slot 128 (25 * (25 + 1)) (oddOut 7 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 30) = 1 := by
  rw [gramOutP7N30.1, gramOutP7N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `7`, odd sector. -/
def oddOutLitP7N31 : ℕ := precomputed% 10816 0x01a8fd57e7abf825
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP7) (slot (80 * 1260) 63 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `7`, even sector. -/
def evenOutLitP7N31 : ℕ := precomputed% 6400 0x53cff39154836cd9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP7) (slot (80 * 1257) 63 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N31 : oddOut 7 31 = oddOutLitP7N31 ∧
    evenOut 7 31 = evenOutLitP7N31 := by
  have h0 := oddGramNodesP7_spec 62
  have h1 := oddGramNodesP7_spec 63
  have h2 := evenGramNodesP7_spec 62
  have h3 := evenGramNodesP7_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N31 : slot 128 (25 * (25 + 1)) (oddOut 7 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 31) = 1 := by
  rw [gramOutP7N31.1, gramOutP7N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `7`, odd sector, plus the
bias. -/
def oddSumLitP7B7 : ℕ := precomputed% 20800 0xfb220aa4a3c68ecf
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 28 : ℤ) * pairsWide 650 oddOutLitP7N28)
      ((gramNodeWeight 7 29 : ℤ) * pairsWide 650 oddOutLitP7N29))
      ((gramNodeWeight 7 30 : ℤ) * pairsWide 650 oddOutLitP7N30))
      ((gramNodeWeight 7 31 : ℤ) * pairsWide 650 oddOutLitP7N31))
    (zBias 256 650)))

/-- On panel `7`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP7B7 : (oddSumLitP7B7 : ℤ) =
    (gramNodeWeight 7 28 : ℤ) * pairsWide 650 (oddOut 7 28) +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 650 (oddOut 7 29) +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 650 (oddOut 7 30) +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 650 (oddOut 7 31) + zBias 256 650 := by
  rw [gramOutP7N28.1, gramOutP7N29.1, gramOutP7N30.1, gramOutP7N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `7`, even sector, plus the
bias. -/
def evenSumLitP7B7 : ℕ := precomputed% 12160 0xa4f76fb7d497c140
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 28 : ℤ) * pairsWide 380 evenOutLitP7N28)
      ((gramNodeWeight 7 29 : ℤ) * pairsWide 380 evenOutLitP7N29))
      ((gramNodeWeight 7 30 : ℤ) * pairsWide 380 evenOutLitP7N30))
      ((gramNodeWeight 7 31 : ℤ) * pairsWide 380 evenOutLitP7N31))
    (zBias 256 380)))

/-- On panel `7`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP7B7 : (evenSumLitP7B7 : ℤ) =
    (gramNodeWeight 7 28 : ℤ) * pairsWide 380 (evenOut 7 28) +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 380 (evenOut 7 29) +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 380 (evenOut 7 30) +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 380 (evenOut 7 31) + zBias 256 380 := by
  rw [gramOutP7N28.2, gramOutP7N29.2, gramOutP7N30.2, gramOutP7N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
