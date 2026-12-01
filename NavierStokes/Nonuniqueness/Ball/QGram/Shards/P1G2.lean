/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `1`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `1`, odd sector. -/
def oddOutLitP1N16 : ℕ := precomputed% 10816 0x98698c23297c5785
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP1) (slot (80 * 1260) 33 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `1`, even sector. -/
def evenOutLitP1N16 : ℕ := precomputed% 6400 0x7e9b139f194d46ff
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP1) (slot (80 * 1257) 33 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N16 : oddOut 1 16 = oddOutLitP1N16 ∧
    evenOut 1 16 = evenOutLitP1N16 := by
  have h0 := oddGramNodesP1_spec 32
  have h1 := oddGramNodesP1_spec 33
  have h2 := evenGramNodesP1_spec 32
  have h3 := evenGramNodesP1_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N16 : slot 128 (25 * (25 + 1)) (oddOut 1 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 16) = 1 := by
  rw [gramOutP1N16.1, gramOutP1N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `1`, odd sector. -/
def oddOutLitP1N17 : ℕ := precomputed% 10816 0xd2052ec8cf7ddfce
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP1) (slot (80 * 1260) 35 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `1`, even sector. -/
def evenOutLitP1N17 : ℕ := precomputed% 6400 0xa0b4968ca7f26ae6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP1) (slot (80 * 1257) 35 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N17 : oddOut 1 17 = oddOutLitP1N17 ∧
    evenOut 1 17 = evenOutLitP1N17 := by
  have h0 := oddGramNodesP1_spec 34
  have h1 := oddGramNodesP1_spec 35
  have h2 := evenGramNodesP1_spec 34
  have h3 := evenGramNodesP1_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N17 : slot 128 (25 * (25 + 1)) (oddOut 1 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 17) = 1 := by
  rw [gramOutP1N17.1, gramOutP1N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `1`, odd sector. -/
def oddOutLitP1N18 : ℕ := precomputed% 10816 0x65cf80a9d6badc1c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP1) (slot (80 * 1260) 37 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `1`, even sector. -/
def evenOutLitP1N18 : ℕ := precomputed% 6400 0x481c8b9d2bd92967
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP1) (slot (80 * 1257) 37 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N18 : oddOut 1 18 = oddOutLitP1N18 ∧
    evenOut 1 18 = evenOutLitP1N18 := by
  have h0 := oddGramNodesP1_spec 36
  have h1 := oddGramNodesP1_spec 37
  have h2 := evenGramNodesP1_spec 36
  have h3 := evenGramNodesP1_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N18 : slot 128 (25 * (25 + 1)) (oddOut 1 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 18) = 1 := by
  rw [gramOutP1N18.1, gramOutP1N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `1`, odd sector. -/
def oddOutLitP1N19 : ℕ := precomputed% 10816 0xa7a9e95eb17ede3c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP1) (slot (80 * 1260) 39 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `1`, even sector. -/
def evenOutLitP1N19 : ℕ := precomputed% 6400 0x5960fbf957292076
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP1) (slot (80 * 1257) 39 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N19 : oddOut 1 19 = oddOutLitP1N19 ∧
    evenOut 1 19 = evenOutLitP1N19 := by
  have h0 := oddGramNodesP1_spec 38
  have h1 := oddGramNodesP1_spec 39
  have h2 := evenGramNodesP1_spec 38
  have h3 := evenGramNodesP1_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N19 : slot 128 (25 * (25 + 1)) (oddOut 1 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 19) = 1 := by
  rw [gramOutP1N19.1, gramOutP1N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `1`, odd sector, plus the
bias. -/
def oddSumLitP1B4 : ℕ := precomputed% 20800 0x5b1270d3567b6b5a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 16 : ℤ) * pairsWide 650 oddOutLitP1N16)
      ((gramNodeWeight 1 17 : ℤ) * pairsWide 650 oddOutLitP1N17))
      ((gramNodeWeight 1 18 : ℤ) * pairsWide 650 oddOutLitP1N18))
      ((gramNodeWeight 1 19 : ℤ) * pairsWide 650 oddOutLitP1N19))
    (zBias 256 650)))

/-- On panel `1`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP1B4 : (oddSumLitP1B4 : ℤ) =
    (gramNodeWeight 1 16 : ℤ) * pairsWide 650 (oddOut 1 16) +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 650 (oddOut 1 17) +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 650 (oddOut 1 18) +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 650 (oddOut 1 19) + zBias 256 650 := by
  rw [gramOutP1N16.1, gramOutP1N17.1, gramOutP1N18.1, gramOutP1N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `1`, even sector, plus the
bias. -/
def evenSumLitP1B4 : ℕ := precomputed% 12160 0x33b29ff1a15ff2e1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 16 : ℤ) * pairsWide 380 evenOutLitP1N16)
      ((gramNodeWeight 1 17 : ℤ) * pairsWide 380 evenOutLitP1N17))
      ((gramNodeWeight 1 18 : ℤ) * pairsWide 380 evenOutLitP1N18))
      ((gramNodeWeight 1 19 : ℤ) * pairsWide 380 evenOutLitP1N19))
    (zBias 256 380)))

/-- On panel `1`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP1B4 : (evenSumLitP1B4 : ℤ) =
    (gramNodeWeight 1 16 : ℤ) * pairsWide 380 (evenOut 1 16) +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 380 (evenOut 1 17) +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 380 (evenOut 1 18) +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 380 (evenOut 1 19) + zBias 256 380 := by
  rw [gramOutP1N16.2, gramOutP1N17.2, gramOutP1N18.2, gramOutP1N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `1`, odd sector. -/
def oddOutLitP1N20 : ℕ := precomputed% 10816 0x9397e72d97935d6c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP1) (slot (80 * 1260) 41 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `1`, even sector. -/
def evenOutLitP1N20 : ℕ := precomputed% 6400 0x0795546e6a51b9bb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP1) (slot (80 * 1257) 41 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N20 : oddOut 1 20 = oddOutLitP1N20 ∧
    evenOut 1 20 = evenOutLitP1N20 := by
  have h0 := oddGramNodesP1_spec 40
  have h1 := oddGramNodesP1_spec 41
  have h2 := evenGramNodesP1_spec 40
  have h3 := evenGramNodesP1_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N20 : slot 128 (25 * (25 + 1)) (oddOut 1 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 20) = 1 := by
  rw [gramOutP1N20.1, gramOutP1N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `1`, odd sector. -/
def oddOutLitP1N21 : ℕ := precomputed% 10816 0x990f8ae2ac9d0fcc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP1) (slot (80 * 1260) 43 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `1`, even sector. -/
def evenOutLitP1N21 : ℕ := precomputed% 6400 0x674cdd5e6a1482f7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP1) (slot (80 * 1257) 43 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N21 : oddOut 1 21 = oddOutLitP1N21 ∧
    evenOut 1 21 = evenOutLitP1N21 := by
  have h0 := oddGramNodesP1_spec 42
  have h1 := oddGramNodesP1_spec 43
  have h2 := evenGramNodesP1_spec 42
  have h3 := evenGramNodesP1_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N21 : slot 128 (25 * (25 + 1)) (oddOut 1 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 21) = 1 := by
  rw [gramOutP1N21.1, gramOutP1N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `1`, odd sector. -/
def oddOutLitP1N22 : ℕ := precomputed% 10816 0x398a7be427d21f5c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP1) (slot (80 * 1260) 45 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `1`, even sector. -/
def evenOutLitP1N22 : ℕ := precomputed% 6400 0x970f085e39b1030d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP1) (slot (80 * 1257) 45 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N22 : oddOut 1 22 = oddOutLitP1N22 ∧
    evenOut 1 22 = evenOutLitP1N22 := by
  have h0 := oddGramNodesP1_spec 44
  have h1 := oddGramNodesP1_spec 45
  have h2 := evenGramNodesP1_spec 44
  have h3 := evenGramNodesP1_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N22 : slot 128 (25 * (25 + 1)) (oddOut 1 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 22) = 1 := by
  rw [gramOutP1N22.1, gramOutP1N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `1`, odd sector. -/
def oddOutLitP1N23 : ℕ := precomputed% 10816 0x950216980de06723
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP1) (slot (80 * 1260) 47 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `1`, even sector. -/
def evenOutLitP1N23 : ℕ := precomputed% 6400 0x9b93cc593da01e2d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP1) (slot (80 * 1257) 47 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N23 : oddOut 1 23 = oddOutLitP1N23 ∧
    evenOut 1 23 = evenOutLitP1N23 := by
  have h0 := oddGramNodesP1_spec 46
  have h1 := oddGramNodesP1_spec 47
  have h2 := evenGramNodesP1_spec 46
  have h3 := evenGramNodesP1_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N23 : slot 128 (25 * (25 + 1)) (oddOut 1 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 23) = 1 := by
  rw [gramOutP1N23.1, gramOutP1N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `1`, odd sector, plus the
bias. -/
def oddSumLitP1B5 : ℕ := precomputed% 20800 0xa07e6f027a63a78d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 20 : ℤ) * pairsWide 650 oddOutLitP1N20)
      ((gramNodeWeight 1 21 : ℤ) * pairsWide 650 oddOutLitP1N21))
      ((gramNodeWeight 1 22 : ℤ) * pairsWide 650 oddOutLitP1N22))
      ((gramNodeWeight 1 23 : ℤ) * pairsWide 650 oddOutLitP1N23))
    (zBias 256 650)))

/-- On panel `1`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP1B5 : (oddSumLitP1B5 : ℤ) =
    (gramNodeWeight 1 20 : ℤ) * pairsWide 650 (oddOut 1 20) +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 650 (oddOut 1 21) +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 650 (oddOut 1 22) +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 650 (oddOut 1 23) + zBias 256 650 := by
  rw [gramOutP1N20.1, gramOutP1N21.1, gramOutP1N22.1, gramOutP1N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `1`, even sector, plus the
bias. -/
def evenSumLitP1B5 : ℕ := precomputed% 12160 0xa8cfe4320b929bb3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 20 : ℤ) * pairsWide 380 evenOutLitP1N20)
      ((gramNodeWeight 1 21 : ℤ) * pairsWide 380 evenOutLitP1N21))
      ((gramNodeWeight 1 22 : ℤ) * pairsWide 380 evenOutLitP1N22))
      ((gramNodeWeight 1 23 : ℤ) * pairsWide 380 evenOutLitP1N23))
    (zBias 256 380)))

/-- On panel `1`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP1B5 : (evenSumLitP1B5 : ℤ) =
    (gramNodeWeight 1 20 : ℤ) * pairsWide 380 (evenOut 1 20) +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 380 (evenOut 1 21) +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 380 (evenOut 1 22) +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 380 (evenOut 1 23) + zBias 256 380 := by
  rw [gramOutP1N20.2, gramOutP1N21.2, gramOutP1N22.2, gramOutP1N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
