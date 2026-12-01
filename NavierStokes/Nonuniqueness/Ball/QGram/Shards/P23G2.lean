/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `23`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `23`, odd sector. -/
def oddOutLitP23N16 : ℕ := precomputed% 10816 0x49013df01bb5e571
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP23) (slot (80 * 1260) 33 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `23`, even sector. -/
def evenOutLitP23N16 : ℕ := precomputed% 6400 0xfe9beb8a5ce806d6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP23) (slot (80 * 1257) 33 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N16 : oddOut 23 16 = oddOutLitP23N16 ∧
    evenOut 23 16 = evenOutLitP23N16 := by
  have h0 := oddGramNodesP23_spec 32
  have h1 := oddGramNodesP23_spec 33
  have h2 := evenGramNodesP23_spec 32
  have h3 := evenGramNodesP23_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N16 : slot 128 (25 * (25 + 1)) (oddOut 23 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 16) = 1 := by
  rw [gramOutP23N16.1, gramOutP23N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `23`, odd sector. -/
def oddOutLitP23N17 : ℕ := precomputed% 10816 0xf322ad695fe4227d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP23) (slot (80 * 1260) 35 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `23`, even sector. -/
def evenOutLitP23N17 : ℕ := precomputed% 6400 0x66f4d1bbea08f52f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP23) (slot (80 * 1257) 35 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N17 : oddOut 23 17 = oddOutLitP23N17 ∧
    evenOut 23 17 = evenOutLitP23N17 := by
  have h0 := oddGramNodesP23_spec 34
  have h1 := oddGramNodesP23_spec 35
  have h2 := evenGramNodesP23_spec 34
  have h3 := evenGramNodesP23_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N17 : slot 128 (25 * (25 + 1)) (oddOut 23 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 17) = 1 := by
  rw [gramOutP23N17.1, gramOutP23N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `23`, odd sector. -/
def oddOutLitP23N18 : ℕ := precomputed% 10816 0xf6e2c425ea11539e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP23) (slot (80 * 1260) 37 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `23`, even sector. -/
def evenOutLitP23N18 : ℕ := precomputed% 6400 0x74e0df608163ceb7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP23) (slot (80 * 1257) 37 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N18 : oddOut 23 18 = oddOutLitP23N18 ∧
    evenOut 23 18 = evenOutLitP23N18 := by
  have h0 := oddGramNodesP23_spec 36
  have h1 := oddGramNodesP23_spec 37
  have h2 := evenGramNodesP23_spec 36
  have h3 := evenGramNodesP23_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N18 : slot 128 (25 * (25 + 1)) (oddOut 23 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 18) = 1 := by
  rw [gramOutP23N18.1, gramOutP23N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `23`, odd sector. -/
def oddOutLitP23N19 : ℕ := precomputed% 10816 0xac7853972f02f57e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP23) (slot (80 * 1260) 39 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `23`, even sector. -/
def evenOutLitP23N19 : ℕ := precomputed% 6400 0x4971935649432101
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP23) (slot (80 * 1257) 39 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N19 : oddOut 23 19 = oddOutLitP23N19 ∧
    evenOut 23 19 = evenOutLitP23N19 := by
  have h0 := oddGramNodesP23_spec 38
  have h1 := oddGramNodesP23_spec 39
  have h2 := evenGramNodesP23_spec 38
  have h3 := evenGramNodesP23_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N19 : slot 128 (25 * (25 + 1)) (oddOut 23 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 19) = 1 := by
  rw [gramOutP23N19.1, gramOutP23N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `23`, odd sector, plus the
bias. -/
def oddSumLitP23B4 : ℕ := precomputed% 20800 0x6fd5b84476b96b1f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 16 : ℤ) * pairsWide 650 oddOutLitP23N16)
      ((gramNodeWeight 23 17 : ℤ) * pairsWide 650 oddOutLitP23N17))
      ((gramNodeWeight 23 18 : ℤ) * pairsWide 650 oddOutLitP23N18))
      ((gramNodeWeight 23 19 : ℤ) * pairsWide 650 oddOutLitP23N19))
    (zBias 256 650)))

/-- On panel `23`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP23B4 : (oddSumLitP23B4 : ℤ) =
    (gramNodeWeight 23 16 : ℤ) * pairsWide 650 (oddOut 23 16) +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 650 (oddOut 23 17) +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 650 (oddOut 23 18) +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 650 (oddOut 23 19) + zBias 256 650 := by
  rw [gramOutP23N16.1, gramOutP23N17.1, gramOutP23N18.1, gramOutP23N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `23`, even sector, plus the
bias. -/
def evenSumLitP23B4 : ℕ := precomputed% 12160 0x07e0f1f023aedd1e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 16 : ℤ) * pairsWide 380 evenOutLitP23N16)
      ((gramNodeWeight 23 17 : ℤ) * pairsWide 380 evenOutLitP23N17))
      ((gramNodeWeight 23 18 : ℤ) * pairsWide 380 evenOutLitP23N18))
      ((gramNodeWeight 23 19 : ℤ) * pairsWide 380 evenOutLitP23N19))
    (zBias 256 380)))

/-- On panel `23`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP23B4 : (evenSumLitP23B4 : ℤ) =
    (gramNodeWeight 23 16 : ℤ) * pairsWide 380 (evenOut 23 16) +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 380 (evenOut 23 17) +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 380 (evenOut 23 18) +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 380 (evenOut 23 19) + zBias 256 380 := by
  rw [gramOutP23N16.2, gramOutP23N17.2, gramOutP23N18.2, gramOutP23N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `23`, odd sector. -/
def oddOutLitP23N20 : ℕ := precomputed% 10816 0x3fabd78730205020
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP23) (slot (80 * 1260) 41 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `23`, even sector. -/
def evenOutLitP23N20 : ℕ := precomputed% 6400 0x17cc377018852d0e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP23) (slot (80 * 1257) 41 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N20 : oddOut 23 20 = oddOutLitP23N20 ∧
    evenOut 23 20 = evenOutLitP23N20 := by
  have h0 := oddGramNodesP23_spec 40
  have h1 := oddGramNodesP23_spec 41
  have h2 := evenGramNodesP23_spec 40
  have h3 := evenGramNodesP23_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N20 : slot 128 (25 * (25 + 1)) (oddOut 23 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 20) = 1 := by
  rw [gramOutP23N20.1, gramOutP23N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `23`, odd sector. -/
def oddOutLitP23N21 : ℕ := precomputed% 10816 0x106f4c8a42e82ca6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP23) (slot (80 * 1260) 43 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `23`, even sector. -/
def evenOutLitP23N21 : ℕ := precomputed% 6400 0xb76965adea89b5f3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP23) (slot (80 * 1257) 43 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N21 : oddOut 23 21 = oddOutLitP23N21 ∧
    evenOut 23 21 = evenOutLitP23N21 := by
  have h0 := oddGramNodesP23_spec 42
  have h1 := oddGramNodesP23_spec 43
  have h2 := evenGramNodesP23_spec 42
  have h3 := evenGramNodesP23_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N21 : slot 128 (25 * (25 + 1)) (oddOut 23 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 21) = 1 := by
  rw [gramOutP23N21.1, gramOutP23N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `23`, odd sector. -/
def oddOutLitP23N22 : ℕ := precomputed% 10816 0xa6fabcd6fa9874b5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP23) (slot (80 * 1260) 45 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `23`, even sector. -/
def evenOutLitP23N22 : ℕ := precomputed% 6400 0xaa926f9926bc7aaa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP23) (slot (80 * 1257) 45 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N22 : oddOut 23 22 = oddOutLitP23N22 ∧
    evenOut 23 22 = evenOutLitP23N22 := by
  have h0 := oddGramNodesP23_spec 44
  have h1 := oddGramNodesP23_spec 45
  have h2 := evenGramNodesP23_spec 44
  have h3 := evenGramNodesP23_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N22 : slot 128 (25 * (25 + 1)) (oddOut 23 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 22) = 1 := by
  rw [gramOutP23N22.1, gramOutP23N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `23`, odd sector. -/
def oddOutLitP23N23 : ℕ := precomputed% 10816 0x9d2fec4b375ddcc2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP23) (slot (80 * 1260) 47 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `23`, even sector. -/
def evenOutLitP23N23 : ℕ := precomputed% 6400 0x68e90a34934d8329
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP23) (slot (80 * 1257) 47 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N23 : oddOut 23 23 = oddOutLitP23N23 ∧
    evenOut 23 23 = evenOutLitP23N23 := by
  have h0 := oddGramNodesP23_spec 46
  have h1 := oddGramNodesP23_spec 47
  have h2 := evenGramNodesP23_spec 46
  have h3 := evenGramNodesP23_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N23 : slot 128 (25 * (25 + 1)) (oddOut 23 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 23) = 1 := by
  rw [gramOutP23N23.1, gramOutP23N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `23`, odd sector, plus the
bias. -/
def oddSumLitP23B5 : ℕ := precomputed% 20800 0xb211c89674cfad4c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 20 : ℤ) * pairsWide 650 oddOutLitP23N20)
      ((gramNodeWeight 23 21 : ℤ) * pairsWide 650 oddOutLitP23N21))
      ((gramNodeWeight 23 22 : ℤ) * pairsWide 650 oddOutLitP23N22))
      ((gramNodeWeight 23 23 : ℤ) * pairsWide 650 oddOutLitP23N23))
    (zBias 256 650)))

/-- On panel `23`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP23B5 : (oddSumLitP23B5 : ℤ) =
    (gramNodeWeight 23 20 : ℤ) * pairsWide 650 (oddOut 23 20) +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 650 (oddOut 23 21) +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 650 (oddOut 23 22) +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 650 (oddOut 23 23) + zBias 256 650 := by
  rw [gramOutP23N20.1, gramOutP23N21.1, gramOutP23N22.1, gramOutP23N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `23`, even sector, plus the
bias. -/
def evenSumLitP23B5 : ℕ := precomputed% 12160 0xc469274a20f6abaf
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 20 : ℤ) * pairsWide 380 evenOutLitP23N20)
      ((gramNodeWeight 23 21 : ℤ) * pairsWide 380 evenOutLitP23N21))
      ((gramNodeWeight 23 22 : ℤ) * pairsWide 380 evenOutLitP23N22))
      ((gramNodeWeight 23 23 : ℤ) * pairsWide 380 evenOutLitP23N23))
    (zBias 256 380)))

/-- On panel `23`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP23B5 : (evenSumLitP23B5 : ℤ) =
    (gramNodeWeight 23 20 : ℤ) * pairsWide 380 (evenOut 23 20) +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 380 (evenOut 23 21) +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 380 (evenOut 23 22) +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 380 (evenOut 23 23) + zBias 256 380 := by
  rw [gramOutP23N20.2, gramOutP23N21.2, gramOutP23N22.2, gramOutP23N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
