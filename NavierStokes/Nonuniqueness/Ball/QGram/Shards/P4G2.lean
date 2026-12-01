/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `4`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `4`, odd sector. -/
def oddOutLitP4N16 : ℕ := precomputed% 10816 0x0be21ea167c7ae60
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP4) (slot (80 * 1260) 33 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `4`, even sector. -/
def evenOutLitP4N16 : ℕ := precomputed% 6400 0xa9ec02e23a0e8e74
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP4) (slot (80 * 1257) 33 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N16 : oddOut 4 16 = oddOutLitP4N16 ∧
    evenOut 4 16 = evenOutLitP4N16 := by
  have h0 := oddGramNodesP4_spec 32
  have h1 := oddGramNodesP4_spec 33
  have h2 := evenGramNodesP4_spec 32
  have h3 := evenGramNodesP4_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N16 : slot 128 (25 * (25 + 1)) (oddOut 4 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 16) = 1 := by
  rw [gramOutP4N16.1, gramOutP4N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `4`, odd sector. -/
def oddOutLitP4N17 : ℕ := precomputed% 10816 0x031db7b1bf033cd9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP4) (slot (80 * 1260) 35 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `4`, even sector. -/
def evenOutLitP4N17 : ℕ := precomputed% 6400 0xb3ee61a5bf8028da
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP4) (slot (80 * 1257) 35 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N17 : oddOut 4 17 = oddOutLitP4N17 ∧
    evenOut 4 17 = evenOutLitP4N17 := by
  have h0 := oddGramNodesP4_spec 34
  have h1 := oddGramNodesP4_spec 35
  have h2 := evenGramNodesP4_spec 34
  have h3 := evenGramNodesP4_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N17 : slot 128 (25 * (25 + 1)) (oddOut 4 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 17) = 1 := by
  rw [gramOutP4N17.1, gramOutP4N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `4`, odd sector. -/
def oddOutLitP4N18 : ℕ := precomputed% 10816 0x798d00455e5ddab1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP4) (slot (80 * 1260) 37 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `4`, even sector. -/
def evenOutLitP4N18 : ℕ := precomputed% 6400 0x88bf727833127353
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP4) (slot (80 * 1257) 37 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N18 : oddOut 4 18 = oddOutLitP4N18 ∧
    evenOut 4 18 = evenOutLitP4N18 := by
  have h0 := oddGramNodesP4_spec 36
  have h1 := oddGramNodesP4_spec 37
  have h2 := evenGramNodesP4_spec 36
  have h3 := evenGramNodesP4_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N18 : slot 128 (25 * (25 + 1)) (oddOut 4 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 18) = 1 := by
  rw [gramOutP4N18.1, gramOutP4N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `4`, odd sector. -/
def oddOutLitP4N19 : ℕ := precomputed% 10816 0x48065fe6526c01b2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP4) (slot (80 * 1260) 39 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `4`, even sector. -/
def evenOutLitP4N19 : ℕ := precomputed% 6400 0x8da1cd0d0cd63885
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP4) (slot (80 * 1257) 39 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N19 : oddOut 4 19 = oddOutLitP4N19 ∧
    evenOut 4 19 = evenOutLitP4N19 := by
  have h0 := oddGramNodesP4_spec 38
  have h1 := oddGramNodesP4_spec 39
  have h2 := evenGramNodesP4_spec 38
  have h3 := evenGramNodesP4_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N19 : slot 128 (25 * (25 + 1)) (oddOut 4 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 19) = 1 := by
  rw [gramOutP4N19.1, gramOutP4N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `4`, odd sector, plus the
bias. -/
def oddSumLitP4B4 : ℕ := precomputed% 20800 0x1982027ef7bfbc56
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 16 : ℤ) * pairsWide 650 oddOutLitP4N16)
      ((gramNodeWeight 4 17 : ℤ) * pairsWide 650 oddOutLitP4N17))
      ((gramNodeWeight 4 18 : ℤ) * pairsWide 650 oddOutLitP4N18))
      ((gramNodeWeight 4 19 : ℤ) * pairsWide 650 oddOutLitP4N19))
    (zBias 256 650)))

/-- On panel `4`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP4B4 : (oddSumLitP4B4 : ℤ) =
    (gramNodeWeight 4 16 : ℤ) * pairsWide 650 (oddOut 4 16) +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 650 (oddOut 4 17) +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 650 (oddOut 4 18) +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 650 (oddOut 4 19) + zBias 256 650 := by
  rw [gramOutP4N16.1, gramOutP4N17.1, gramOutP4N18.1, gramOutP4N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `4`, even sector, plus the
bias. -/
def evenSumLitP4B4 : ℕ := precomputed% 12160 0x60285d7123bd9178
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 16 : ℤ) * pairsWide 380 evenOutLitP4N16)
      ((gramNodeWeight 4 17 : ℤ) * pairsWide 380 evenOutLitP4N17))
      ((gramNodeWeight 4 18 : ℤ) * pairsWide 380 evenOutLitP4N18))
      ((gramNodeWeight 4 19 : ℤ) * pairsWide 380 evenOutLitP4N19))
    (zBias 256 380)))

/-- On panel `4`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP4B4 : (evenSumLitP4B4 : ℤ) =
    (gramNodeWeight 4 16 : ℤ) * pairsWide 380 (evenOut 4 16) +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 380 (evenOut 4 17) +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 380 (evenOut 4 18) +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 380 (evenOut 4 19) + zBias 256 380 := by
  rw [gramOutP4N16.2, gramOutP4N17.2, gramOutP4N18.2, gramOutP4N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `4`, odd sector. -/
def oddOutLitP4N20 : ℕ := precomputed% 10816 0x1fff0ca64c39de6a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP4) (slot (80 * 1260) 41 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `4`, even sector. -/
def evenOutLitP4N20 : ℕ := precomputed% 6400 0x52d4570e78513173
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP4) (slot (80 * 1257) 41 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N20 : oddOut 4 20 = oddOutLitP4N20 ∧
    evenOut 4 20 = evenOutLitP4N20 := by
  have h0 := oddGramNodesP4_spec 40
  have h1 := oddGramNodesP4_spec 41
  have h2 := evenGramNodesP4_spec 40
  have h3 := evenGramNodesP4_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N20 : slot 128 (25 * (25 + 1)) (oddOut 4 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 20) = 1 := by
  rw [gramOutP4N20.1, gramOutP4N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `4`, odd sector. -/
def oddOutLitP4N21 : ℕ := precomputed% 10816 0x42c3c58566bb5fb8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP4) (slot (80 * 1260) 43 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `4`, even sector. -/
def evenOutLitP4N21 : ℕ := precomputed% 6400 0x259c4209683b0fa9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP4) (slot (80 * 1257) 43 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N21 : oddOut 4 21 = oddOutLitP4N21 ∧
    evenOut 4 21 = evenOutLitP4N21 := by
  have h0 := oddGramNodesP4_spec 42
  have h1 := oddGramNodesP4_spec 43
  have h2 := evenGramNodesP4_spec 42
  have h3 := evenGramNodesP4_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N21 : slot 128 (25 * (25 + 1)) (oddOut 4 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 21) = 1 := by
  rw [gramOutP4N21.1, gramOutP4N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `4`, odd sector. -/
def oddOutLitP4N22 : ℕ := precomputed% 10816 0xa3d2fee16f9ff7be
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP4) (slot (80 * 1260) 45 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `4`, even sector. -/
def evenOutLitP4N22 : ℕ := precomputed% 6400 0xeccaca8b5e4127bb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP4) (slot (80 * 1257) 45 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N22 : oddOut 4 22 = oddOutLitP4N22 ∧
    evenOut 4 22 = evenOutLitP4N22 := by
  have h0 := oddGramNodesP4_spec 44
  have h1 := oddGramNodesP4_spec 45
  have h2 := evenGramNodesP4_spec 44
  have h3 := evenGramNodesP4_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N22 : slot 128 (25 * (25 + 1)) (oddOut 4 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 22) = 1 := by
  rw [gramOutP4N22.1, gramOutP4N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `4`, odd sector. -/
def oddOutLitP4N23 : ℕ := precomputed% 10816 0x30424e21d7760500
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP4) (slot (80 * 1260) 47 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `4`, even sector. -/
def evenOutLitP4N23 : ℕ := precomputed% 6400 0xf85ec361fb3a82ef
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP4) (slot (80 * 1257) 47 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N23 : oddOut 4 23 = oddOutLitP4N23 ∧
    evenOut 4 23 = evenOutLitP4N23 := by
  have h0 := oddGramNodesP4_spec 46
  have h1 := oddGramNodesP4_spec 47
  have h2 := evenGramNodesP4_spec 46
  have h3 := evenGramNodesP4_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N23 : slot 128 (25 * (25 + 1)) (oddOut 4 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 23) = 1 := by
  rw [gramOutP4N23.1, gramOutP4N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `4`, odd sector, plus the
bias. -/
def oddSumLitP4B5 : ℕ := precomputed% 20800 0xe6091902560a080f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 20 : ℤ) * pairsWide 650 oddOutLitP4N20)
      ((gramNodeWeight 4 21 : ℤ) * pairsWide 650 oddOutLitP4N21))
      ((gramNodeWeight 4 22 : ℤ) * pairsWide 650 oddOutLitP4N22))
      ((gramNodeWeight 4 23 : ℤ) * pairsWide 650 oddOutLitP4N23))
    (zBias 256 650)))

/-- On panel `4`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP4B5 : (oddSumLitP4B5 : ℤ) =
    (gramNodeWeight 4 20 : ℤ) * pairsWide 650 (oddOut 4 20) +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 650 (oddOut 4 21) +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 650 (oddOut 4 22) +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 650 (oddOut 4 23) + zBias 256 650 := by
  rw [gramOutP4N20.1, gramOutP4N21.1, gramOutP4N22.1, gramOutP4N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `4`, even sector, plus the
bias. -/
def evenSumLitP4B5 : ℕ := precomputed% 12160 0xfed36f4ce69e3d91
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 20 : ℤ) * pairsWide 380 evenOutLitP4N20)
      ((gramNodeWeight 4 21 : ℤ) * pairsWide 380 evenOutLitP4N21))
      ((gramNodeWeight 4 22 : ℤ) * pairsWide 380 evenOutLitP4N22))
      ((gramNodeWeight 4 23 : ℤ) * pairsWide 380 evenOutLitP4N23))
    (zBias 256 380)))

/-- On panel `4`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP4B5 : (evenSumLitP4B5 : ℤ) =
    (gramNodeWeight 4 20 : ℤ) * pairsWide 380 (evenOut 4 20) +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 380 (evenOut 4 21) +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 380 (evenOut 4 22) +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 380 (evenOut 4 23) + zBias 256 380 := by
  rw [gramOutP4N20.2, gramOutP4N21.2, gramOutP4N22.2, gramOutP4N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
