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
# The Gram kernel at nodes `16`, …, `23` of panel `33`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `33`, odd sector. -/
def oddOutLitP33N16 : ℕ := precomputed% 10816 0xf7a6acbe30e068d0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP33) (slot (80 * 1260) 33 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `33`, even sector. -/
def evenOutLitP33N16 : ℕ := precomputed% 6400 0xe2892b1565a1bae3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP33) (slot (80 * 1257) 33 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N16 : oddOut 33 16 = oddOutLitP33N16 ∧
    evenOut 33 16 = evenOutLitP33N16 := by
  have h0 := oddGramNodesP33_spec 32
  have h1 := oddGramNodesP33_spec 33
  have h2 := evenGramNodesP33_spec 32
  have h3 := evenGramNodesP33_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N16 : slot 128 (25 * (25 + 1)) (oddOut 33 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 16) = 1 := by
  rw [gramOutP33N16.1, gramOutP33N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `33`, odd sector. -/
def oddOutLitP33N17 : ℕ := precomputed% 10816 0xb76dff968e0986f3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP33) (slot (80 * 1260) 35 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `33`, even sector. -/
def evenOutLitP33N17 : ℕ := precomputed% 6400 0x64c512fbe1ce540d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP33) (slot (80 * 1257) 35 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N17 : oddOut 33 17 = oddOutLitP33N17 ∧
    evenOut 33 17 = evenOutLitP33N17 := by
  have h0 := oddGramNodesP33_spec 34
  have h1 := oddGramNodesP33_spec 35
  have h2 := evenGramNodesP33_spec 34
  have h3 := evenGramNodesP33_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N17 : slot 128 (25 * (25 + 1)) (oddOut 33 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 17) = 1 := by
  rw [gramOutP33N17.1, gramOutP33N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `33`, odd sector. -/
def oddOutLitP33N18 : ℕ := precomputed% 10816 0x6230d21644ad9c5a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP33) (slot (80 * 1260) 37 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `33`, even sector. -/
def evenOutLitP33N18 : ℕ := precomputed% 6400 0x98195bf67daa48bb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP33) (slot (80 * 1257) 37 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N18 : oddOut 33 18 = oddOutLitP33N18 ∧
    evenOut 33 18 = evenOutLitP33N18 := by
  have h0 := oddGramNodesP33_spec 36
  have h1 := oddGramNodesP33_spec 37
  have h2 := evenGramNodesP33_spec 36
  have h3 := evenGramNodesP33_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N18 : slot 128 (25 * (25 + 1)) (oddOut 33 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 18) = 1 := by
  rw [gramOutP33N18.1, gramOutP33N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `33`, odd sector. -/
def oddOutLitP33N19 : ℕ := precomputed% 10816 0x5cc759ca97e5ac97
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP33) (slot (80 * 1260) 39 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `33`, even sector. -/
def evenOutLitP33N19 : ℕ := precomputed% 6400 0xb1f398e4fe3ad239
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP33) (slot (80 * 1257) 39 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N19 : oddOut 33 19 = oddOutLitP33N19 ∧
    evenOut 33 19 = evenOutLitP33N19 := by
  have h0 := oddGramNodesP33_spec 38
  have h1 := oddGramNodesP33_spec 39
  have h2 := evenGramNodesP33_spec 38
  have h3 := evenGramNodesP33_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N19 : slot 128 (25 * (25 + 1)) (oddOut 33 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 19) = 1 := by
  rw [gramOutP33N19.1, gramOutP33N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B4 : ℕ := precomputed% 20800 0xda36fc40f49971dd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 16 : ℤ) * pairsWide 650 oddOutLitP33N16)
      ((gramNodeWeight 33 17 : ℤ) * pairsWide 650 oddOutLitP33N17))
      ((gramNodeWeight 33 18 : ℤ) * pairsWide 650 oddOutLitP33N18))
      ((gramNodeWeight 33 19 : ℤ) * pairsWide 650 oddOutLitP33N19))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B4 : (oddSumLitP33B4 : ℤ) =
    (gramNodeWeight 33 16 : ℤ) * pairsWide 650 (oddOut 33 16) +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 650 (oddOut 33 17) +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 650 (oddOut 33 18) +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 650 (oddOut 33 19) + zBias 256 650 := by
  rw [gramOutP33N16.1, gramOutP33N17.1, gramOutP33N18.1, gramOutP33N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B4 : ℕ := precomputed% 12160 0x5a8f56a4a7ed5982
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 16 : ℤ) * pairsWide 380 evenOutLitP33N16)
      ((gramNodeWeight 33 17 : ℤ) * pairsWide 380 evenOutLitP33N17))
      ((gramNodeWeight 33 18 : ℤ) * pairsWide 380 evenOutLitP33N18))
      ((gramNodeWeight 33 19 : ℤ) * pairsWide 380 evenOutLitP33N19))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B4 : (evenSumLitP33B4 : ℤ) =
    (gramNodeWeight 33 16 : ℤ) * pairsWide 380 (evenOut 33 16) +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 380 (evenOut 33 17) +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 380 (evenOut 33 18) +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 380 (evenOut 33 19) + zBias 256 380 := by
  rw [gramOutP33N16.2, gramOutP33N17.2, gramOutP33N18.2, gramOutP33N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `33`, odd sector. -/
def oddOutLitP33N20 : ℕ := precomputed% 10816 0xd04fee2c929453ee
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP33) (slot (80 * 1260) 41 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `33`, even sector. -/
def evenOutLitP33N20 : ℕ := precomputed% 6400 0xe625d1169a1c19c5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP33) (slot (80 * 1257) 41 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N20 : oddOut 33 20 = oddOutLitP33N20 ∧
    evenOut 33 20 = evenOutLitP33N20 := by
  have h0 := oddGramNodesP33_spec 40
  have h1 := oddGramNodesP33_spec 41
  have h2 := evenGramNodesP33_spec 40
  have h3 := evenGramNodesP33_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N20 : slot 128 (25 * (25 + 1)) (oddOut 33 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 20) = 1 := by
  rw [gramOutP33N20.1, gramOutP33N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `33`, odd sector. -/
def oddOutLitP33N21 : ℕ := precomputed% 10816 0x28ca550cb4bc97be
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP33) (slot (80 * 1260) 43 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `33`, even sector. -/
def evenOutLitP33N21 : ℕ := precomputed% 6400 0x318c93e488017e98
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP33) (slot (80 * 1257) 43 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N21 : oddOut 33 21 = oddOutLitP33N21 ∧
    evenOut 33 21 = evenOutLitP33N21 := by
  have h0 := oddGramNodesP33_spec 42
  have h1 := oddGramNodesP33_spec 43
  have h2 := evenGramNodesP33_spec 42
  have h3 := evenGramNodesP33_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N21 : slot 128 (25 * (25 + 1)) (oddOut 33 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 21) = 1 := by
  rw [gramOutP33N21.1, gramOutP33N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `33`, odd sector. -/
def oddOutLitP33N22 : ℕ := precomputed% 10816 0x52ec170fe90b40dc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP33) (slot (80 * 1260) 45 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `33`, even sector. -/
def evenOutLitP33N22 : ℕ := precomputed% 6400 0x3a3cd5dd217a86c9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP33) (slot (80 * 1257) 45 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N22 : oddOut 33 22 = oddOutLitP33N22 ∧
    evenOut 33 22 = evenOutLitP33N22 := by
  have h0 := oddGramNodesP33_spec 44
  have h1 := oddGramNodesP33_spec 45
  have h2 := evenGramNodesP33_spec 44
  have h3 := evenGramNodesP33_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N22 : slot 128 (25 * (25 + 1)) (oddOut 33 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 22) = 1 := by
  rw [gramOutP33N22.1, gramOutP33N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `33`, odd sector. -/
def oddOutLitP33N23 : ℕ := precomputed% 10816 0x3a6130a470f5c74b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP33) (slot (80 * 1260) 47 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `33`, even sector. -/
def evenOutLitP33N23 : ℕ := precomputed% 6400 0x5c159e7ec9b84209
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP33) (slot (80 * 1257) 47 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N23 : oddOut 33 23 = oddOutLitP33N23 ∧
    evenOut 33 23 = evenOutLitP33N23 := by
  have h0 := oddGramNodesP33_spec 46
  have h1 := oddGramNodesP33_spec 47
  have h2 := evenGramNodesP33_spec 46
  have h3 := evenGramNodesP33_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N23 : slot 128 (25 * (25 + 1)) (oddOut 33 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 23) = 1 := by
  rw [gramOutP33N23.1, gramOutP33N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B5 : ℕ := precomputed% 20800 0x679d18504a372e5c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 20 : ℤ) * pairsWide 650 oddOutLitP33N20)
      ((gramNodeWeight 33 21 : ℤ) * pairsWide 650 oddOutLitP33N21))
      ((gramNodeWeight 33 22 : ℤ) * pairsWide 650 oddOutLitP33N22))
      ((gramNodeWeight 33 23 : ℤ) * pairsWide 650 oddOutLitP33N23))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B5 : (oddSumLitP33B5 : ℤ) =
    (gramNodeWeight 33 20 : ℤ) * pairsWide 650 (oddOut 33 20) +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 650 (oddOut 33 21) +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 650 (oddOut 33 22) +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 650 (oddOut 33 23) + zBias 256 650 := by
  rw [gramOutP33N20.1, gramOutP33N21.1, gramOutP33N22.1, gramOutP33N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B5 : ℕ := precomputed% 12160 0xcd72c25230e0b409
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 20 : ℤ) * pairsWide 380 evenOutLitP33N20)
      ((gramNodeWeight 33 21 : ℤ) * pairsWide 380 evenOutLitP33N21))
      ((gramNodeWeight 33 22 : ℤ) * pairsWide 380 evenOutLitP33N22))
      ((gramNodeWeight 33 23 : ℤ) * pairsWide 380 evenOutLitP33N23))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B5 : (evenSumLitP33B5 : ℤ) =
    (gramNodeWeight 33 20 : ℤ) * pairsWide 380 (evenOut 33 20) +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 380 (evenOut 33 21) +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 380 (evenOut 33 22) +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 380 (evenOut 33 23) + zBias 256 380 := by
  rw [gramOutP33N20.2, gramOutP33N21.2, gramOutP33N22.2, gramOutP33N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
