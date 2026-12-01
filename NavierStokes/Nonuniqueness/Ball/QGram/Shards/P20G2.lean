/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `20`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `20`, odd sector. -/
def oddOutLitP20N16 : ℕ := precomputed% 10816 0xa49af542edbf5975
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP20) (slot (80 * 1260) 33 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `20`, even sector. -/
def evenOutLitP20N16 : ℕ := precomputed% 6400 0x61ff821ea357a444
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP20) (slot (80 * 1257) 33 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N16 : oddOut 20 16 = oddOutLitP20N16 ∧
    evenOut 20 16 = evenOutLitP20N16 := by
  have h0 := oddGramNodesP20_spec 32
  have h1 := oddGramNodesP20_spec 33
  have h2 := evenGramNodesP20_spec 32
  have h3 := evenGramNodesP20_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N16 : slot 128 (25 * (25 + 1)) (oddOut 20 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 16) = 1 := by
  rw [gramOutP20N16.1, gramOutP20N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `20`, odd sector. -/
def oddOutLitP20N17 : ℕ := precomputed% 10816 0xf07dcffb9b25f05f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP20) (slot (80 * 1260) 35 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `20`, even sector. -/
def evenOutLitP20N17 : ℕ := precomputed% 6400 0x39b74ae421ce3e7b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP20) (slot (80 * 1257) 35 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N17 : oddOut 20 17 = oddOutLitP20N17 ∧
    evenOut 20 17 = evenOutLitP20N17 := by
  have h0 := oddGramNodesP20_spec 34
  have h1 := oddGramNodesP20_spec 35
  have h2 := evenGramNodesP20_spec 34
  have h3 := evenGramNodesP20_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N17 : slot 128 (25 * (25 + 1)) (oddOut 20 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 17) = 1 := by
  rw [gramOutP20N17.1, gramOutP20N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `20`, odd sector. -/
def oddOutLitP20N18 : ℕ := precomputed% 10816 0xc945b26de53c6012
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP20) (slot (80 * 1260) 37 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `20`, even sector. -/
def evenOutLitP20N18 : ℕ := precomputed% 6400 0xd328dd6f77cf9ae9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP20) (slot (80 * 1257) 37 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N18 : oddOut 20 18 = oddOutLitP20N18 ∧
    evenOut 20 18 = evenOutLitP20N18 := by
  have h0 := oddGramNodesP20_spec 36
  have h1 := oddGramNodesP20_spec 37
  have h2 := evenGramNodesP20_spec 36
  have h3 := evenGramNodesP20_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N18 : slot 128 (25 * (25 + 1)) (oddOut 20 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 18) = 1 := by
  rw [gramOutP20N18.1, gramOutP20N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `20`, odd sector. -/
def oddOutLitP20N19 : ℕ := precomputed% 10816 0x13f39690bf5c2118
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP20) (slot (80 * 1260) 39 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `20`, even sector. -/
def evenOutLitP20N19 : ℕ := precomputed% 6400 0x15ce42dedf7db263
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP20) (slot (80 * 1257) 39 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N19 : oddOut 20 19 = oddOutLitP20N19 ∧
    evenOut 20 19 = evenOutLitP20N19 := by
  have h0 := oddGramNodesP20_spec 38
  have h1 := oddGramNodesP20_spec 39
  have h2 := evenGramNodesP20_spec 38
  have h3 := evenGramNodesP20_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N19 : slot 128 (25 * (25 + 1)) (oddOut 20 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 19) = 1 := by
  rw [gramOutP20N19.1, gramOutP20N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `20`, odd sector, plus the
bias. -/
def oddSumLitP20B4 : ℕ := precomputed% 20800 0x00fc343c42babd5a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 16 : ℤ) * pairsWide 650 oddOutLitP20N16)
      ((gramNodeWeight 20 17 : ℤ) * pairsWide 650 oddOutLitP20N17))
      ((gramNodeWeight 20 18 : ℤ) * pairsWide 650 oddOutLitP20N18))
      ((gramNodeWeight 20 19 : ℤ) * pairsWide 650 oddOutLitP20N19))
    (zBias 256 650)))

/-- On panel `20`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP20B4 : (oddSumLitP20B4 : ℤ) =
    (gramNodeWeight 20 16 : ℤ) * pairsWide 650 (oddOut 20 16) +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 650 (oddOut 20 17) +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 650 (oddOut 20 18) +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 650 (oddOut 20 19) + zBias 256 650 := by
  rw [gramOutP20N16.1, gramOutP20N17.1, gramOutP20N18.1, gramOutP20N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `20`, even sector, plus the
bias. -/
def evenSumLitP20B4 : ℕ := precomputed% 12160 0x9840c142db19b190
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 16 : ℤ) * pairsWide 380 evenOutLitP20N16)
      ((gramNodeWeight 20 17 : ℤ) * pairsWide 380 evenOutLitP20N17))
      ((gramNodeWeight 20 18 : ℤ) * pairsWide 380 evenOutLitP20N18))
      ((gramNodeWeight 20 19 : ℤ) * pairsWide 380 evenOutLitP20N19))
    (zBias 256 380)))

/-- On panel `20`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP20B4 : (evenSumLitP20B4 : ℤ) =
    (gramNodeWeight 20 16 : ℤ) * pairsWide 380 (evenOut 20 16) +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 380 (evenOut 20 17) +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 380 (evenOut 20 18) +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 380 (evenOut 20 19) + zBias 256 380 := by
  rw [gramOutP20N16.2, gramOutP20N17.2, gramOutP20N18.2, gramOutP20N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `20`, odd sector. -/
def oddOutLitP20N20 : ℕ := precomputed% 10816 0xf07cdd39709dc6ec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP20) (slot (80 * 1260) 41 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `20`, even sector. -/
def evenOutLitP20N20 : ℕ := precomputed% 6400 0xf0b3724732da2c88
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP20) (slot (80 * 1257) 41 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N20 : oddOut 20 20 = oddOutLitP20N20 ∧
    evenOut 20 20 = evenOutLitP20N20 := by
  have h0 := oddGramNodesP20_spec 40
  have h1 := oddGramNodesP20_spec 41
  have h2 := evenGramNodesP20_spec 40
  have h3 := evenGramNodesP20_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N20 : slot 128 (25 * (25 + 1)) (oddOut 20 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 20) = 1 := by
  rw [gramOutP20N20.1, gramOutP20N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `20`, odd sector. -/
def oddOutLitP20N21 : ℕ := precomputed% 10816 0x8cb1f3924a6ac149
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP20) (slot (80 * 1260) 43 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `20`, even sector. -/
def evenOutLitP20N21 : ℕ := precomputed% 6400 0x8f4343866de74033
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP20) (slot (80 * 1257) 43 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N21 : oddOut 20 21 = oddOutLitP20N21 ∧
    evenOut 20 21 = evenOutLitP20N21 := by
  have h0 := oddGramNodesP20_spec 42
  have h1 := oddGramNodesP20_spec 43
  have h2 := evenGramNodesP20_spec 42
  have h3 := evenGramNodesP20_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N21 : slot 128 (25 * (25 + 1)) (oddOut 20 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 21) = 1 := by
  rw [gramOutP20N21.1, gramOutP20N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `20`, odd sector. -/
def oddOutLitP20N22 : ℕ := precomputed% 10816 0x6a4c20689f5bc85c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP20) (slot (80 * 1260) 45 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `20`, even sector. -/
def evenOutLitP20N22 : ℕ := precomputed% 6400 0x7ec3217445340d50
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP20) (slot (80 * 1257) 45 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N22 : oddOut 20 22 = oddOutLitP20N22 ∧
    evenOut 20 22 = evenOutLitP20N22 := by
  have h0 := oddGramNodesP20_spec 44
  have h1 := oddGramNodesP20_spec 45
  have h2 := evenGramNodesP20_spec 44
  have h3 := evenGramNodesP20_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N22 : slot 128 (25 * (25 + 1)) (oddOut 20 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 22) = 1 := by
  rw [gramOutP20N22.1, gramOutP20N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `20`, odd sector. -/
def oddOutLitP20N23 : ℕ := precomputed% 10816 0x6bce5c9eb2311d08
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP20) (slot (80 * 1260) 47 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `20`, even sector. -/
def evenOutLitP20N23 : ℕ := precomputed% 6400 0x3d6a225a5a1bd9ac
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP20) (slot (80 * 1257) 47 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N23 : oddOut 20 23 = oddOutLitP20N23 ∧
    evenOut 20 23 = evenOutLitP20N23 := by
  have h0 := oddGramNodesP20_spec 46
  have h1 := oddGramNodesP20_spec 47
  have h2 := evenGramNodesP20_spec 46
  have h3 := evenGramNodesP20_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N23 : slot 128 (25 * (25 + 1)) (oddOut 20 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 23) = 1 := by
  rw [gramOutP20N23.1, gramOutP20N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `20`, odd sector, plus the
bias. -/
def oddSumLitP20B5 : ℕ := precomputed% 20800 0xc0afae4c97735a9e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 20 : ℤ) * pairsWide 650 oddOutLitP20N20)
      ((gramNodeWeight 20 21 : ℤ) * pairsWide 650 oddOutLitP20N21))
      ((gramNodeWeight 20 22 : ℤ) * pairsWide 650 oddOutLitP20N22))
      ((gramNodeWeight 20 23 : ℤ) * pairsWide 650 oddOutLitP20N23))
    (zBias 256 650)))

/-- On panel `20`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP20B5 : (oddSumLitP20B5 : ℤ) =
    (gramNodeWeight 20 20 : ℤ) * pairsWide 650 (oddOut 20 20) +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 650 (oddOut 20 21) +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 650 (oddOut 20 22) +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 650 (oddOut 20 23) + zBias 256 650 := by
  rw [gramOutP20N20.1, gramOutP20N21.1, gramOutP20N22.1, gramOutP20N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `20`, even sector, plus the
bias. -/
def evenSumLitP20B5 : ℕ := precomputed% 12160 0x19bf389186c89133
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 20 : ℤ) * pairsWide 380 evenOutLitP20N20)
      ((gramNodeWeight 20 21 : ℤ) * pairsWide 380 evenOutLitP20N21))
      ((gramNodeWeight 20 22 : ℤ) * pairsWide 380 evenOutLitP20N22))
      ((gramNodeWeight 20 23 : ℤ) * pairsWide 380 evenOutLitP20N23))
    (zBias 256 380)))

/-- On panel `20`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP20B5 : (evenSumLitP20B5 : ℤ) =
    (gramNodeWeight 20 20 : ℤ) * pairsWide 380 (evenOut 20 20) +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 380 (evenOut 20 21) +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 380 (evenOut 20 22) +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 380 (evenOut 20 23) + zBias 256 380 := by
  rw [gramOutP20N20.2, gramOutP20N21.2, gramOutP20N22.2, gramOutP20N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
