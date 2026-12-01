/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `0`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `0`, odd sector. -/
def oddOutLitP0N16 : ℕ := precomputed% 10816 0xc067ad4344ae1de2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP0) (slot (80 * 1260) 33 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `0`, even sector. -/
def evenOutLitP0N16 : ℕ := precomputed% 6400 0xa35502275d6893f0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP0) (slot (80 * 1257) 33 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N16 : oddOut 0 16 = oddOutLitP0N16 ∧
    evenOut 0 16 = evenOutLitP0N16 := by
  have h0 := oddGramNodesP0_spec 32
  have h1 := oddGramNodesP0_spec 33
  have h2 := evenGramNodesP0_spec 32
  have h3 := evenGramNodesP0_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N16 : slot 128 (25 * (25 + 1)) (oddOut 0 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 16) = 1 := by
  rw [gramOutP0N16.1, gramOutP0N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `0`, odd sector. -/
def oddOutLitP0N17 : ℕ := precomputed% 10816 0xdcbf5ae1ce284259
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP0) (slot (80 * 1260) 35 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `0`, even sector. -/
def evenOutLitP0N17 : ℕ := precomputed% 6400 0x7a0930549c10bde3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP0) (slot (80 * 1257) 35 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N17 : oddOut 0 17 = oddOutLitP0N17 ∧
    evenOut 0 17 = evenOutLitP0N17 := by
  have h0 := oddGramNodesP0_spec 34
  have h1 := oddGramNodesP0_spec 35
  have h2 := evenGramNodesP0_spec 34
  have h3 := evenGramNodesP0_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N17 : slot 128 (25 * (25 + 1)) (oddOut 0 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 17) = 1 := by
  rw [gramOutP0N17.1, gramOutP0N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `0`, odd sector. -/
def oddOutLitP0N18 : ℕ := precomputed% 10816 0xca6d6b453f369185
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP0) (slot (80 * 1260) 37 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `0`, even sector. -/
def evenOutLitP0N18 : ℕ := precomputed% 6400 0x90c3f0a10ec0f0c5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP0) (slot (80 * 1257) 37 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N18 : oddOut 0 18 = oddOutLitP0N18 ∧
    evenOut 0 18 = evenOutLitP0N18 := by
  have h0 := oddGramNodesP0_spec 36
  have h1 := oddGramNodesP0_spec 37
  have h2 := evenGramNodesP0_spec 36
  have h3 := evenGramNodesP0_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N18 : slot 128 (25 * (25 + 1)) (oddOut 0 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 18) = 1 := by
  rw [gramOutP0N18.1, gramOutP0N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `0`, odd sector. -/
def oddOutLitP0N19 : ℕ := precomputed% 10816 0x9984c1b9524cd3d4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP0) (slot (80 * 1260) 39 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `0`, even sector. -/
def evenOutLitP0N19 : ℕ := precomputed% 6400 0xe0001e3b20d60e54
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP0) (slot (80 * 1257) 39 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N19 : oddOut 0 19 = oddOutLitP0N19 ∧
    evenOut 0 19 = evenOutLitP0N19 := by
  have h0 := oddGramNodesP0_spec 38
  have h1 := oddGramNodesP0_spec 39
  have h2 := evenGramNodesP0_spec 38
  have h3 := evenGramNodesP0_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N19 : slot 128 (25 * (25 + 1)) (oddOut 0 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 19) = 1 := by
  rw [gramOutP0N19.1, gramOutP0N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B4 : ℕ := precomputed% 20800 0x06c9187036baae7d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 16 : ℤ) * pairsWide 650 oddOutLitP0N16)
      ((gramNodeWeight 0 17 : ℤ) * pairsWide 650 oddOutLitP0N17))
      ((gramNodeWeight 0 18 : ℤ) * pairsWide 650 oddOutLitP0N18))
      ((gramNodeWeight 0 19 : ℤ) * pairsWide 650 oddOutLitP0N19))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B4 : (oddSumLitP0B4 : ℤ) =
    (gramNodeWeight 0 16 : ℤ) * pairsWide 650 (oddOut 0 16) +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 650 (oddOut 0 17) +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 650 (oddOut 0 18) +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 650 (oddOut 0 19) + zBias 256 650 := by
  rw [gramOutP0N16.1, gramOutP0N17.1, gramOutP0N18.1, gramOutP0N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B4 : ℕ := precomputed% 12160 0xc0ee3b27c3b24a62
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 16 : ℤ) * pairsWide 380 evenOutLitP0N16)
      ((gramNodeWeight 0 17 : ℤ) * pairsWide 380 evenOutLitP0N17))
      ((gramNodeWeight 0 18 : ℤ) * pairsWide 380 evenOutLitP0N18))
      ((gramNodeWeight 0 19 : ℤ) * pairsWide 380 evenOutLitP0N19))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B4 : (evenSumLitP0B4 : ℤ) =
    (gramNodeWeight 0 16 : ℤ) * pairsWide 380 (evenOut 0 16) +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 380 (evenOut 0 17) +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 380 (evenOut 0 18) +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 380 (evenOut 0 19) + zBias 256 380 := by
  rw [gramOutP0N16.2, gramOutP0N17.2, gramOutP0N18.2, gramOutP0N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `0`, odd sector. -/
def oddOutLitP0N20 : ℕ := precomputed% 10816 0xd54b54dfa875c394
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP0) (slot (80 * 1260) 41 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `0`, even sector. -/
def evenOutLitP0N20 : ℕ := precomputed% 6400 0x09240579b80a42dd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP0) (slot (80 * 1257) 41 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N20 : oddOut 0 20 = oddOutLitP0N20 ∧
    evenOut 0 20 = evenOutLitP0N20 := by
  have h0 := oddGramNodesP0_spec 40
  have h1 := oddGramNodesP0_spec 41
  have h2 := evenGramNodesP0_spec 40
  have h3 := evenGramNodesP0_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N20 : slot 128 (25 * (25 + 1)) (oddOut 0 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 20) = 1 := by
  rw [gramOutP0N20.1, gramOutP0N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `0`, odd sector. -/
def oddOutLitP0N21 : ℕ := precomputed% 10816 0x965f323354c7a9f9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP0) (slot (80 * 1260) 43 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `0`, even sector. -/
def evenOutLitP0N21 : ℕ := precomputed% 6400 0xdb5160334e05e672
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP0) (slot (80 * 1257) 43 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N21 : oddOut 0 21 = oddOutLitP0N21 ∧
    evenOut 0 21 = evenOutLitP0N21 := by
  have h0 := oddGramNodesP0_spec 42
  have h1 := oddGramNodesP0_spec 43
  have h2 := evenGramNodesP0_spec 42
  have h3 := evenGramNodesP0_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N21 : slot 128 (25 * (25 + 1)) (oddOut 0 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 21) = 1 := by
  rw [gramOutP0N21.1, gramOutP0N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `0`, odd sector. -/
def oddOutLitP0N22 : ℕ := precomputed% 10816 0xd3be4381631f832f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP0) (slot (80 * 1260) 45 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `0`, even sector. -/
def evenOutLitP0N22 : ℕ := precomputed% 6400 0xd8f4fc8c865d239f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP0) (slot (80 * 1257) 45 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N22 : oddOut 0 22 = oddOutLitP0N22 ∧
    evenOut 0 22 = evenOutLitP0N22 := by
  have h0 := oddGramNodesP0_spec 44
  have h1 := oddGramNodesP0_spec 45
  have h2 := evenGramNodesP0_spec 44
  have h3 := evenGramNodesP0_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N22 : slot 128 (25 * (25 + 1)) (oddOut 0 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 22) = 1 := by
  rw [gramOutP0N22.1, gramOutP0N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `0`, odd sector. -/
def oddOutLitP0N23 : ℕ := precomputed% 10816 0x5d6a71adfec4674e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP0) (slot (80 * 1260) 47 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `0`, even sector. -/
def evenOutLitP0N23 : ℕ := precomputed% 6400 0xf8123e1224279403
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP0) (slot (80 * 1257) 47 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N23 : oddOut 0 23 = oddOutLitP0N23 ∧
    evenOut 0 23 = evenOutLitP0N23 := by
  have h0 := oddGramNodesP0_spec 46
  have h1 := oddGramNodesP0_spec 47
  have h2 := evenGramNodesP0_spec 46
  have h3 := evenGramNodesP0_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N23 : slot 128 (25 * (25 + 1)) (oddOut 0 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 23) = 1 := by
  rw [gramOutP0N23.1, gramOutP0N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B5 : ℕ := precomputed% 20800 0xdc5007284b3c3652
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 20 : ℤ) * pairsWide 650 oddOutLitP0N20)
      ((gramNodeWeight 0 21 : ℤ) * pairsWide 650 oddOutLitP0N21))
      ((gramNodeWeight 0 22 : ℤ) * pairsWide 650 oddOutLitP0N22))
      ((gramNodeWeight 0 23 : ℤ) * pairsWide 650 oddOutLitP0N23))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B5 : (oddSumLitP0B5 : ℤ) =
    (gramNodeWeight 0 20 : ℤ) * pairsWide 650 (oddOut 0 20) +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 650 (oddOut 0 21) +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 650 (oddOut 0 22) +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 650 (oddOut 0 23) + zBias 256 650 := by
  rw [gramOutP0N20.1, gramOutP0N21.1, gramOutP0N22.1, gramOutP0N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B5 : ℕ := precomputed% 12160 0x3b7e55d820e1410f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 20 : ℤ) * pairsWide 380 evenOutLitP0N20)
      ((gramNodeWeight 0 21 : ℤ) * pairsWide 380 evenOutLitP0N21))
      ((gramNodeWeight 0 22 : ℤ) * pairsWide 380 evenOutLitP0N22))
      ((gramNodeWeight 0 23 : ℤ) * pairsWide 380 evenOutLitP0N23))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B5 : (evenSumLitP0B5 : ℤ) =
    (gramNodeWeight 0 20 : ℤ) * pairsWide 380 (evenOut 0 20) +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 380 (evenOut 0 21) +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 380 (evenOut 0 22) +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 380 (evenOut 0 23) + zBias 256 380 := by
  rw [gramOutP0N20.2, gramOutP0N21.2, gramOutP0N22.2, gramOutP0N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
