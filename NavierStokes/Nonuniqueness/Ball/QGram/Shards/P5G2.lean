/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `5`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `5`, odd sector. -/
def oddOutLitP5N16 : ℕ := precomputed% 10816 0x5531c7b96731b4b2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP5) (slot (80 * 1260) 33 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `5`, even sector. -/
def evenOutLitP5N16 : ℕ := precomputed% 6400 0x9121c2f47e87a708
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP5) (slot (80 * 1257) 33 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N16 : oddOut 5 16 = oddOutLitP5N16 ∧
    evenOut 5 16 = evenOutLitP5N16 := by
  have h0 := oddGramNodesP5_spec 32
  have h1 := oddGramNodesP5_spec 33
  have h2 := evenGramNodesP5_spec 32
  have h3 := evenGramNodesP5_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N16 : slot 128 (25 * (25 + 1)) (oddOut 5 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 16) = 1 := by
  rw [gramOutP5N16.1, gramOutP5N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `5`, odd sector. -/
def oddOutLitP5N17 : ℕ := precomputed% 10816 0x2f1930c4be0778c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP5) (slot (80 * 1260) 35 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `5`, even sector. -/
def evenOutLitP5N17 : ℕ := precomputed% 6400 0x94b8e071eb41f422
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP5) (slot (80 * 1257) 35 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N17 : oddOut 5 17 = oddOutLitP5N17 ∧
    evenOut 5 17 = evenOutLitP5N17 := by
  have h0 := oddGramNodesP5_spec 34
  have h1 := oddGramNodesP5_spec 35
  have h2 := evenGramNodesP5_spec 34
  have h3 := evenGramNodesP5_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N17 : slot 128 (25 * (25 + 1)) (oddOut 5 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 17) = 1 := by
  rw [gramOutP5N17.1, gramOutP5N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `5`, odd sector. -/
def oddOutLitP5N18 : ℕ := precomputed% 10816 0x6e336452dc2587c9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP5) (slot (80 * 1260) 37 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `5`, even sector. -/
def evenOutLitP5N18 : ℕ := precomputed% 6400 0x12896605ab95dc9b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP5) (slot (80 * 1257) 37 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N18 : oddOut 5 18 = oddOutLitP5N18 ∧
    evenOut 5 18 = evenOutLitP5N18 := by
  have h0 := oddGramNodesP5_spec 36
  have h1 := oddGramNodesP5_spec 37
  have h2 := evenGramNodesP5_spec 36
  have h3 := evenGramNodesP5_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N18 : slot 128 (25 * (25 + 1)) (oddOut 5 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 18) = 1 := by
  rw [gramOutP5N18.1, gramOutP5N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `5`, odd sector. -/
def oddOutLitP5N19 : ℕ := precomputed% 10816 0x63ceb525dc119e57
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP5) (slot (80 * 1260) 39 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `5`, even sector. -/
def evenOutLitP5N19 : ℕ := precomputed% 6400 0x7b1e991f1e0632aa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP5) (slot (80 * 1257) 39 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N19 : oddOut 5 19 = oddOutLitP5N19 ∧
    evenOut 5 19 = evenOutLitP5N19 := by
  have h0 := oddGramNodesP5_spec 38
  have h1 := oddGramNodesP5_spec 39
  have h2 := evenGramNodesP5_spec 38
  have h3 := evenGramNodesP5_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N19 : slot 128 (25 * (25 + 1)) (oddOut 5 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 19) = 1 := by
  rw [gramOutP5N19.1, gramOutP5N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `5`, odd sector, plus the
bias. -/
def oddSumLitP5B4 : ℕ := precomputed% 20800 0x54441875e78ee1cc
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 16 : ℤ) * pairsWide 650 oddOutLitP5N16)
      ((gramNodeWeight 5 17 : ℤ) * pairsWide 650 oddOutLitP5N17))
      ((gramNodeWeight 5 18 : ℤ) * pairsWide 650 oddOutLitP5N18))
      ((gramNodeWeight 5 19 : ℤ) * pairsWide 650 oddOutLitP5N19))
    (zBias 256 650)))

/-- On panel `5`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP5B4 : (oddSumLitP5B4 : ℤ) =
    (gramNodeWeight 5 16 : ℤ) * pairsWide 650 (oddOut 5 16) +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 650 (oddOut 5 17) +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 650 (oddOut 5 18) +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 650 (oddOut 5 19) + zBias 256 650 := by
  rw [gramOutP5N16.1, gramOutP5N17.1, gramOutP5N18.1, gramOutP5N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `5`, even sector, plus the
bias. -/
def evenSumLitP5B4 : ℕ := precomputed% 12160 0xbc3ef2b78dab5bcf
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 16 : ℤ) * pairsWide 380 evenOutLitP5N16)
      ((gramNodeWeight 5 17 : ℤ) * pairsWide 380 evenOutLitP5N17))
      ((gramNodeWeight 5 18 : ℤ) * pairsWide 380 evenOutLitP5N18))
      ((gramNodeWeight 5 19 : ℤ) * pairsWide 380 evenOutLitP5N19))
    (zBias 256 380)))

/-- On panel `5`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP5B4 : (evenSumLitP5B4 : ℤ) =
    (gramNodeWeight 5 16 : ℤ) * pairsWide 380 (evenOut 5 16) +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 380 (evenOut 5 17) +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 380 (evenOut 5 18) +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 380 (evenOut 5 19) + zBias 256 380 := by
  rw [gramOutP5N16.2, gramOutP5N17.2, gramOutP5N18.2, gramOutP5N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `5`, odd sector. -/
def oddOutLitP5N20 : ℕ := precomputed% 10816 0x7b5d799bf739b456
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP5) (slot (80 * 1260) 41 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `5`, even sector. -/
def evenOutLitP5N20 : ℕ := precomputed% 6400 0xe9e39e7c8476e4b1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP5) (slot (80 * 1257) 41 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N20 : oddOut 5 20 = oddOutLitP5N20 ∧
    evenOut 5 20 = evenOutLitP5N20 := by
  have h0 := oddGramNodesP5_spec 40
  have h1 := oddGramNodesP5_spec 41
  have h2 := evenGramNodesP5_spec 40
  have h3 := evenGramNodesP5_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N20 : slot 128 (25 * (25 + 1)) (oddOut 5 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 20) = 1 := by
  rw [gramOutP5N20.1, gramOutP5N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `5`, odd sector. -/
def oddOutLitP5N21 : ℕ := precomputed% 10816 0x45f291a28915aa74
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP5) (slot (80 * 1260) 43 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `5`, even sector. -/
def evenOutLitP5N21 : ℕ := precomputed% 6400 0x82cd1713d7429283
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP5) (slot (80 * 1257) 43 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N21 : oddOut 5 21 = oddOutLitP5N21 ∧
    evenOut 5 21 = evenOutLitP5N21 := by
  have h0 := oddGramNodesP5_spec 42
  have h1 := oddGramNodesP5_spec 43
  have h2 := evenGramNodesP5_spec 42
  have h3 := evenGramNodesP5_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N21 : slot 128 (25 * (25 + 1)) (oddOut 5 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 21) = 1 := by
  rw [gramOutP5N21.1, gramOutP5N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `5`, odd sector. -/
def oddOutLitP5N22 : ℕ := precomputed% 10816 0x85af1455616b9f3d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP5) (slot (80 * 1260) 45 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `5`, even sector. -/
def evenOutLitP5N22 : ℕ := precomputed% 6400 0x930147a39d710de6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP5) (slot (80 * 1257) 45 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N22 : oddOut 5 22 = oddOutLitP5N22 ∧
    evenOut 5 22 = evenOutLitP5N22 := by
  have h0 := oddGramNodesP5_spec 44
  have h1 := oddGramNodesP5_spec 45
  have h2 := evenGramNodesP5_spec 44
  have h3 := evenGramNodesP5_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N22 : slot 128 (25 * (25 + 1)) (oddOut 5 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 22) = 1 := by
  rw [gramOutP5N22.1, gramOutP5N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `5`, odd sector. -/
def oddOutLitP5N23 : ℕ := precomputed% 10816 0xde90daf470ebc76d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 5 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP5) (slot (80 * 1260) 47 oddGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `5`, even sector. -/
def evenOutLitP5N23 : ℕ := precomputed% 6400 0x93404acf1da1dfa9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 5 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP5) (slot (80 * 1257) 47 evenGramNodesP5)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `5` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 5 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP5N23 : oddOut 5 23 = oddOutLitP5N23 ∧
    evenOut 5 23 = evenOutLitP5N23 := by
  have h0 := oddGramNodesP5_spec 46
  have h1 := oddGramNodesP5_spec 47
  have h2 := evenGramNodesP5_spec 46
  have h3 := evenGramNodesP5_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `5`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP5N23 : slot 128 (25 * (25 + 1)) (oddOut 5 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 5 23) = 1 := by
  rw [gramOutP5N23.1, gramOutP5N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `5`, odd sector, plus the
bias. -/
def oddSumLitP5B5 : ℕ := precomputed% 20800 0xa84a37124946c0d7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 20 : ℤ) * pairsWide 650 oddOutLitP5N20)
      ((gramNodeWeight 5 21 : ℤ) * pairsWide 650 oddOutLitP5N21))
      ((gramNodeWeight 5 22 : ℤ) * pairsWide 650 oddOutLitP5N22))
      ((gramNodeWeight 5 23 : ℤ) * pairsWide 650 oddOutLitP5N23))
    (zBias 256 650)))

/-- On panel `5`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP5B5 : (oddSumLitP5B5 : ℤ) =
    (gramNodeWeight 5 20 : ℤ) * pairsWide 650 (oddOut 5 20) +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 650 (oddOut 5 21) +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 650 (oddOut 5 22) +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 650 (oddOut 5 23) + zBias 256 650 := by
  rw [gramOutP5N20.1, gramOutP5N21.1, gramOutP5N22.1, gramOutP5N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `5`, even sector, plus the
bias. -/
def evenSumLitP5B5 : ℕ := precomputed% 12160 0x11a3d3694cc0cb77
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 5 20 : ℤ) * pairsWide 380 evenOutLitP5N20)
      ((gramNodeWeight 5 21 : ℤ) * pairsWide 380 evenOutLitP5N21))
      ((gramNodeWeight 5 22 : ℤ) * pairsWide 380 evenOutLitP5N22))
      ((gramNodeWeight 5 23 : ℤ) * pairsWide 380 evenOutLitP5N23))
    (zBias 256 380)))

/-- On panel `5`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP5B5 : (evenSumLitP5B5 : ℤ) =
    (gramNodeWeight 5 20 : ℤ) * pairsWide 380 (evenOut 5 20) +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 380 (evenOut 5 21) +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 380 (evenOut 5 22) +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 380 (evenOut 5 23) + zBias 256 380 := by
  rw [gramOutP5N20.2, gramOutP5N21.2, gramOutP5N22.2, gramOutP5N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
