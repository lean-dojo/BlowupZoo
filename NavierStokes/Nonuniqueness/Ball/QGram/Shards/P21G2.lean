/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `21`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `21`, odd sector. -/
def oddOutLitP21N16 : ℕ := precomputed% 10816 0xbe20f1cf23c047ef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP21) (slot (80 * 1260) 33 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `21`, even sector. -/
def evenOutLitP21N16 : ℕ := precomputed% 6400 0x0f71f6b7ac52a3fc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP21) (slot (80 * 1257) 33 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N16 : oddOut 21 16 = oddOutLitP21N16 ∧
    evenOut 21 16 = evenOutLitP21N16 := by
  have h0 := oddGramNodesP21_spec 32
  have h1 := oddGramNodesP21_spec 33
  have h2 := evenGramNodesP21_spec 32
  have h3 := evenGramNodesP21_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N16 : slot 128 (25 * (25 + 1)) (oddOut 21 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 16) = 1 := by
  rw [gramOutP21N16.1, gramOutP21N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `21`, odd sector. -/
def oddOutLitP21N17 : ℕ := precomputed% 10816 0xda7e4febe1e8c94b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP21) (slot (80 * 1260) 35 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `21`, even sector. -/
def evenOutLitP21N17 : ℕ := precomputed% 6400 0xad6360fff92aa930
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP21) (slot (80 * 1257) 35 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N17 : oddOut 21 17 = oddOutLitP21N17 ∧
    evenOut 21 17 = evenOutLitP21N17 := by
  have h0 := oddGramNodesP21_spec 34
  have h1 := oddGramNodesP21_spec 35
  have h2 := evenGramNodesP21_spec 34
  have h3 := evenGramNodesP21_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N17 : slot 128 (25 * (25 + 1)) (oddOut 21 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 17) = 1 := by
  rw [gramOutP21N17.1, gramOutP21N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `21`, odd sector. -/
def oddOutLitP21N18 : ℕ := precomputed% 10816 0xf557e67a1bcaba9f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP21) (slot (80 * 1260) 37 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `21`, even sector. -/
def evenOutLitP21N18 : ℕ := precomputed% 6400 0x1b1fb410ca202ff0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP21) (slot (80 * 1257) 37 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N18 : oddOut 21 18 = oddOutLitP21N18 ∧
    evenOut 21 18 = evenOutLitP21N18 := by
  have h0 := oddGramNodesP21_spec 36
  have h1 := oddGramNodesP21_spec 37
  have h2 := evenGramNodesP21_spec 36
  have h3 := evenGramNodesP21_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N18 : slot 128 (25 * (25 + 1)) (oddOut 21 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 18) = 1 := by
  rw [gramOutP21N18.1, gramOutP21N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `21`, odd sector. -/
def oddOutLitP21N19 : ℕ := precomputed% 10816 0x5f215a00bc2e8576
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP21) (slot (80 * 1260) 39 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `21`, even sector. -/
def evenOutLitP21N19 : ℕ := precomputed% 6400 0xc9ae8bc001f2c16f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP21) (slot (80 * 1257) 39 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N19 : oddOut 21 19 = oddOutLitP21N19 ∧
    evenOut 21 19 = evenOutLitP21N19 := by
  have h0 := oddGramNodesP21_spec 38
  have h1 := oddGramNodesP21_spec 39
  have h2 := evenGramNodesP21_spec 38
  have h3 := evenGramNodesP21_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N19 : slot 128 (25 * (25 + 1)) (oddOut 21 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 19) = 1 := by
  rw [gramOutP21N19.1, gramOutP21N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `21`, odd sector, plus the
bias. -/
def oddSumLitP21B4 : ℕ := precomputed% 20800 0x9b79aa1ca48a8f1f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 16 : ℤ) * pairsWide 650 oddOutLitP21N16)
      ((gramNodeWeight 21 17 : ℤ) * pairsWide 650 oddOutLitP21N17))
      ((gramNodeWeight 21 18 : ℤ) * pairsWide 650 oddOutLitP21N18))
      ((gramNodeWeight 21 19 : ℤ) * pairsWide 650 oddOutLitP21N19))
    (zBias 256 650)))

/-- On panel `21`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP21B4 : (oddSumLitP21B4 : ℤ) =
    (gramNodeWeight 21 16 : ℤ) * pairsWide 650 (oddOut 21 16) +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 650 (oddOut 21 17) +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 650 (oddOut 21 18) +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 650 (oddOut 21 19) + zBias 256 650 := by
  rw [gramOutP21N16.1, gramOutP21N17.1, gramOutP21N18.1, gramOutP21N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `21`, even sector, plus the
bias. -/
def evenSumLitP21B4 : ℕ := precomputed% 12160 0x63e7129048122d21
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 16 : ℤ) * pairsWide 380 evenOutLitP21N16)
      ((gramNodeWeight 21 17 : ℤ) * pairsWide 380 evenOutLitP21N17))
      ((gramNodeWeight 21 18 : ℤ) * pairsWide 380 evenOutLitP21N18))
      ((gramNodeWeight 21 19 : ℤ) * pairsWide 380 evenOutLitP21N19))
    (zBias 256 380)))

/-- On panel `21`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP21B4 : (evenSumLitP21B4 : ℤ) =
    (gramNodeWeight 21 16 : ℤ) * pairsWide 380 (evenOut 21 16) +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 380 (evenOut 21 17) +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 380 (evenOut 21 18) +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 380 (evenOut 21 19) + zBias 256 380 := by
  rw [gramOutP21N16.2, gramOutP21N17.2, gramOutP21N18.2, gramOutP21N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `21`, odd sector. -/
def oddOutLitP21N20 : ℕ := precomputed% 10816 0x1b2f1f8fd8d97dc4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP21) (slot (80 * 1260) 41 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `21`, even sector. -/
def evenOutLitP21N20 : ℕ := precomputed% 6400 0x973c45116b6ae426
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP21) (slot (80 * 1257) 41 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N20 : oddOut 21 20 = oddOutLitP21N20 ∧
    evenOut 21 20 = evenOutLitP21N20 := by
  have h0 := oddGramNodesP21_spec 40
  have h1 := oddGramNodesP21_spec 41
  have h2 := evenGramNodesP21_spec 40
  have h3 := evenGramNodesP21_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N20 : slot 128 (25 * (25 + 1)) (oddOut 21 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 20) = 1 := by
  rw [gramOutP21N20.1, gramOutP21N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `21`, odd sector. -/
def oddOutLitP21N21 : ℕ := precomputed% 10816 0x9e49a5cee8128617
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP21) (slot (80 * 1260) 43 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `21`, even sector. -/
def evenOutLitP21N21 : ℕ := precomputed% 6400 0xbc57d8d49b505a7e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP21) (slot (80 * 1257) 43 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N21 : oddOut 21 21 = oddOutLitP21N21 ∧
    evenOut 21 21 = evenOutLitP21N21 := by
  have h0 := oddGramNodesP21_spec 42
  have h1 := oddGramNodesP21_spec 43
  have h2 := evenGramNodesP21_spec 42
  have h3 := evenGramNodesP21_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N21 : slot 128 (25 * (25 + 1)) (oddOut 21 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 21) = 1 := by
  rw [gramOutP21N21.1, gramOutP21N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `21`, odd sector. -/
def oddOutLitP21N22 : ℕ := precomputed% 10816 0xa50d37af72bd5296
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP21) (slot (80 * 1260) 45 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `21`, even sector. -/
def evenOutLitP21N22 : ℕ := precomputed% 6400 0x9d2fa9ec8bdf456c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP21) (slot (80 * 1257) 45 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N22 : oddOut 21 22 = oddOutLitP21N22 ∧
    evenOut 21 22 = evenOutLitP21N22 := by
  have h0 := oddGramNodesP21_spec 44
  have h1 := oddGramNodesP21_spec 45
  have h2 := evenGramNodesP21_spec 44
  have h3 := evenGramNodesP21_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N22 : slot 128 (25 * (25 + 1)) (oddOut 21 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 22) = 1 := by
  rw [gramOutP21N22.1, gramOutP21N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `21`, odd sector. -/
def oddOutLitP21N23 : ℕ := precomputed% 10816 0x3d1c2b61d17a6d06
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP21) (slot (80 * 1260) 47 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `21`, even sector. -/
def evenOutLitP21N23 : ℕ := precomputed% 6400 0x070086809873a899
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP21) (slot (80 * 1257) 47 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N23 : oddOut 21 23 = oddOutLitP21N23 ∧
    evenOut 21 23 = evenOutLitP21N23 := by
  have h0 := oddGramNodesP21_spec 46
  have h1 := oddGramNodesP21_spec 47
  have h2 := evenGramNodesP21_spec 46
  have h3 := evenGramNodesP21_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N23 : slot 128 (25 * (25 + 1)) (oddOut 21 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 23) = 1 := by
  rw [gramOutP21N23.1, gramOutP21N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `21`, odd sector, plus the
bias. -/
def oddSumLitP21B5 : ℕ := precomputed% 20800 0xd06c840726b108d2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 20 : ℤ) * pairsWide 650 oddOutLitP21N20)
      ((gramNodeWeight 21 21 : ℤ) * pairsWide 650 oddOutLitP21N21))
      ((gramNodeWeight 21 22 : ℤ) * pairsWide 650 oddOutLitP21N22))
      ((gramNodeWeight 21 23 : ℤ) * pairsWide 650 oddOutLitP21N23))
    (zBias 256 650)))

/-- On panel `21`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP21B5 : (oddSumLitP21B5 : ℤ) =
    (gramNodeWeight 21 20 : ℤ) * pairsWide 650 (oddOut 21 20) +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 650 (oddOut 21 21) +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 650 (oddOut 21 22) +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 650 (oddOut 21 23) + zBias 256 650 := by
  rw [gramOutP21N20.1, gramOutP21N21.1, gramOutP21N22.1, gramOutP21N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `21`, even sector, plus the
bias. -/
def evenSumLitP21B5 : ℕ := precomputed% 12160 0xfb48b3b73225ee71
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 20 : ℤ) * pairsWide 380 evenOutLitP21N20)
      ((gramNodeWeight 21 21 : ℤ) * pairsWide 380 evenOutLitP21N21))
      ((gramNodeWeight 21 22 : ℤ) * pairsWide 380 evenOutLitP21N22))
      ((gramNodeWeight 21 23 : ℤ) * pairsWide 380 evenOutLitP21N23))
    (zBias 256 380)))

/-- On panel `21`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP21B5 : (evenSumLitP21B5 : ℤ) =
    (gramNodeWeight 21 20 : ℤ) * pairsWide 380 (evenOut 21 20) +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 380 (evenOut 21 21) +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 380 (evenOut 21 22) +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 380 (evenOut 21 23) + zBias 256 380 := by
  rw [gramOutP21N20.2, gramOutP21N21.2, gramOutP21N22.2, gramOutP21N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
