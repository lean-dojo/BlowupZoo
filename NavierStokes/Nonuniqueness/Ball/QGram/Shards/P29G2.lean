/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `29`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `29`, odd sector. -/
def oddOutLitP29N16 : ℕ := precomputed% 10816 0x985f9960bb9ce0cf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP29) (slot (80 * 1260) 33 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `29`, even sector. -/
def evenOutLitP29N16 : ℕ := precomputed% 6400 0x2ed257bf0c40c0de
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP29) (slot (80 * 1257) 33 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N16 : oddOut 29 16 = oddOutLitP29N16 ∧
    evenOut 29 16 = evenOutLitP29N16 := by
  have h0 := oddGramNodesP29_spec 32
  have h1 := oddGramNodesP29_spec 33
  have h2 := evenGramNodesP29_spec 32
  have h3 := evenGramNodesP29_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N16 : slot 128 (25 * (25 + 1)) (oddOut 29 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 16) = 1 := by
  rw [gramOutP29N16.1, gramOutP29N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `29`, odd sector. -/
def oddOutLitP29N17 : ℕ := precomputed% 10816 0x009cd5cbe8e43dc2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP29) (slot (80 * 1260) 35 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `29`, even sector. -/
def evenOutLitP29N17 : ℕ := precomputed% 6400 0x047fe36c948bf32d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP29) (slot (80 * 1257) 35 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N17 : oddOut 29 17 = oddOutLitP29N17 ∧
    evenOut 29 17 = evenOutLitP29N17 := by
  have h0 := oddGramNodesP29_spec 34
  have h1 := oddGramNodesP29_spec 35
  have h2 := evenGramNodesP29_spec 34
  have h3 := evenGramNodesP29_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N17 : slot 128 (25 * (25 + 1)) (oddOut 29 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 17) = 1 := by
  rw [gramOutP29N17.1, gramOutP29N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `29`, odd sector. -/
def oddOutLitP29N18 : ℕ := precomputed% 10816 0xfe0ccf4cfc00c9c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP29) (slot (80 * 1260) 37 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `29`, even sector. -/
def evenOutLitP29N18 : ℕ := precomputed% 6400 0x6d947b511a322bd9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP29) (slot (80 * 1257) 37 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N18 : oddOut 29 18 = oddOutLitP29N18 ∧
    evenOut 29 18 = evenOutLitP29N18 := by
  have h0 := oddGramNodesP29_spec 36
  have h1 := oddGramNodesP29_spec 37
  have h2 := evenGramNodesP29_spec 36
  have h3 := evenGramNodesP29_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N18 : slot 128 (25 * (25 + 1)) (oddOut 29 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 18) = 1 := by
  rw [gramOutP29N18.1, gramOutP29N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `29`, odd sector. -/
def oddOutLitP29N19 : ℕ := precomputed% 10816 0x65e24e7cd264b326
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP29) (slot (80 * 1260) 39 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `29`, even sector. -/
def evenOutLitP29N19 : ℕ := precomputed% 6400 0x3664092564b1789c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP29) (slot (80 * 1257) 39 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N19 : oddOut 29 19 = oddOutLitP29N19 ∧
    evenOut 29 19 = evenOutLitP29N19 := by
  have h0 := oddGramNodesP29_spec 38
  have h1 := oddGramNodesP29_spec 39
  have h2 := evenGramNodesP29_spec 38
  have h3 := evenGramNodesP29_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N19 : slot 128 (25 * (25 + 1)) (oddOut 29 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 19) = 1 := by
  rw [gramOutP29N19.1, gramOutP29N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B4 : ℕ := precomputed% 20800 0xa9e1db4e847fbef6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 16 : ℤ) * pairsWide 650 oddOutLitP29N16)
      ((gramNodeWeight 29 17 : ℤ) * pairsWide 650 oddOutLitP29N17))
      ((gramNodeWeight 29 18 : ℤ) * pairsWide 650 oddOutLitP29N18))
      ((gramNodeWeight 29 19 : ℤ) * pairsWide 650 oddOutLitP29N19))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B4 : (oddSumLitP29B4 : ℤ) =
    (gramNodeWeight 29 16 : ℤ) * pairsWide 650 (oddOut 29 16) +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 650 (oddOut 29 17) +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 650 (oddOut 29 18) +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 650 (oddOut 29 19) + zBias 256 650 := by
  rw [gramOutP29N16.1, gramOutP29N17.1, gramOutP29N18.1, gramOutP29N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B4 : ℕ := precomputed% 12160 0x76f7e9431e303fb8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 16 : ℤ) * pairsWide 380 evenOutLitP29N16)
      ((gramNodeWeight 29 17 : ℤ) * pairsWide 380 evenOutLitP29N17))
      ((gramNodeWeight 29 18 : ℤ) * pairsWide 380 evenOutLitP29N18))
      ((gramNodeWeight 29 19 : ℤ) * pairsWide 380 evenOutLitP29N19))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B4 : (evenSumLitP29B4 : ℤ) =
    (gramNodeWeight 29 16 : ℤ) * pairsWide 380 (evenOut 29 16) +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 380 (evenOut 29 17) +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 380 (evenOut 29 18) +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 380 (evenOut 29 19) + zBias 256 380 := by
  rw [gramOutP29N16.2, gramOutP29N17.2, gramOutP29N18.2, gramOutP29N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `29`, odd sector. -/
def oddOutLitP29N20 : ℕ := precomputed% 10816 0xeb2030995473e5f4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP29) (slot (80 * 1260) 41 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `29`, even sector. -/
def evenOutLitP29N20 : ℕ := precomputed% 6400 0x6e564fdd0e07b6db
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP29) (slot (80 * 1257) 41 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N20 : oddOut 29 20 = oddOutLitP29N20 ∧
    evenOut 29 20 = evenOutLitP29N20 := by
  have h0 := oddGramNodesP29_spec 40
  have h1 := oddGramNodesP29_spec 41
  have h2 := evenGramNodesP29_spec 40
  have h3 := evenGramNodesP29_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N20 : slot 128 (25 * (25 + 1)) (oddOut 29 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 20) = 1 := by
  rw [gramOutP29N20.1, gramOutP29N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `29`, odd sector. -/
def oddOutLitP29N21 : ℕ := precomputed% 10816 0x97b2f4b2e0cfc8c6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP29) (slot (80 * 1260) 43 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `29`, even sector. -/
def evenOutLitP29N21 : ℕ := precomputed% 6400 0x06b9b538456ae499
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP29) (slot (80 * 1257) 43 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N21 : oddOut 29 21 = oddOutLitP29N21 ∧
    evenOut 29 21 = evenOutLitP29N21 := by
  have h0 := oddGramNodesP29_spec 42
  have h1 := oddGramNodesP29_spec 43
  have h2 := evenGramNodesP29_spec 42
  have h3 := evenGramNodesP29_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N21 : slot 128 (25 * (25 + 1)) (oddOut 29 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 21) = 1 := by
  rw [gramOutP29N21.1, gramOutP29N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `29`, odd sector. -/
def oddOutLitP29N22 : ℕ := precomputed% 10816 0x24c84102608b3114
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP29) (slot (80 * 1260) 45 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `29`, even sector. -/
def evenOutLitP29N22 : ℕ := precomputed% 6400 0x90efc3563a287fd6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP29) (slot (80 * 1257) 45 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N22 : oddOut 29 22 = oddOutLitP29N22 ∧
    evenOut 29 22 = evenOutLitP29N22 := by
  have h0 := oddGramNodesP29_spec 44
  have h1 := oddGramNodesP29_spec 45
  have h2 := evenGramNodesP29_spec 44
  have h3 := evenGramNodesP29_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N22 : slot 128 (25 * (25 + 1)) (oddOut 29 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 22) = 1 := by
  rw [gramOutP29N22.1, gramOutP29N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `29`, odd sector. -/
def oddOutLitP29N23 : ℕ := precomputed% 10816 0xc0983b045aad4ca3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 29 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP29) (slot (80 * 1260) 47 oddGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `29`, even sector. -/
def evenOutLitP29N23 : ℕ := precomputed% 6400 0x4599dff6a0d0d9ae
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 29 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP29) (slot (80 * 1257) 47 evenGramNodesP29)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `29` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 29 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP29N23 : oddOut 29 23 = oddOutLitP29N23 ∧
    evenOut 29 23 = evenOutLitP29N23 := by
  have h0 := oddGramNodesP29_spec 46
  have h1 := oddGramNodesP29_spec 47
  have h2 := evenGramNodesP29_spec 46
  have h3 := evenGramNodesP29_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `29`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP29N23 : slot 128 (25 * (25 + 1)) (oddOut 29 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 29 23) = 1 := by
  rw [gramOutP29N23.1, gramOutP29N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `29`, odd sector, plus the
bias. -/
def oddSumLitP29B5 : ℕ := precomputed% 20800 0x3434352a6c5080b8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 20 : ℤ) * pairsWide 650 oddOutLitP29N20)
      ((gramNodeWeight 29 21 : ℤ) * pairsWide 650 oddOutLitP29N21))
      ((gramNodeWeight 29 22 : ℤ) * pairsWide 650 oddOutLitP29N22))
      ((gramNodeWeight 29 23 : ℤ) * pairsWide 650 oddOutLitP29N23))
    (zBias 256 650)))

/-- On panel `29`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP29B5 : (oddSumLitP29B5 : ℤ) =
    (gramNodeWeight 29 20 : ℤ) * pairsWide 650 (oddOut 29 20) +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 650 (oddOut 29 21) +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 650 (oddOut 29 22) +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 650 (oddOut 29 23) + zBias 256 650 := by
  rw [gramOutP29N20.1, gramOutP29N21.1, gramOutP29N22.1, gramOutP29N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `29`, even sector, plus the
bias. -/
def evenSumLitP29B5 : ℕ := precomputed% 12160 0x4285c663dd7f93fb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 29 20 : ℤ) * pairsWide 380 evenOutLitP29N20)
      ((gramNodeWeight 29 21 : ℤ) * pairsWide 380 evenOutLitP29N21))
      ((gramNodeWeight 29 22 : ℤ) * pairsWide 380 evenOutLitP29N22))
      ((gramNodeWeight 29 23 : ℤ) * pairsWide 380 evenOutLitP29N23))
    (zBias 256 380)))

/-- On panel `29`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP29B5 : (evenSumLitP29B5 : ℤ) =
    (gramNodeWeight 29 20 : ℤ) * pairsWide 380 (evenOut 29 20) +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 380 (evenOut 29 21) +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 380 (evenOut 29 22) +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 380 (evenOut 29 23) + zBias 256 380 := by
  rw [gramOutP29N20.2, gramOutP29N21.2, gramOutP29N22.2, gramOutP29N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
