/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `10`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `10`, odd sector. -/
def oddOutLitP10N16 : ℕ := precomputed% 10816 0x41b0796c2f108128
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP10) (slot (80 * 1260) 33 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `10`, even sector. -/
def evenOutLitP10N16 : ℕ := precomputed% 6400 0x62e196819fd4287c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP10) (slot (80 * 1257) 33 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N16 : oddOut 10 16 = oddOutLitP10N16 ∧
    evenOut 10 16 = evenOutLitP10N16 := by
  have h0 := oddGramNodesP10_spec 32
  have h1 := oddGramNodesP10_spec 33
  have h2 := evenGramNodesP10_spec 32
  have h3 := evenGramNodesP10_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N16 : slot 128 (25 * (25 + 1)) (oddOut 10 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 16) = 1 := by
  rw [gramOutP10N16.1, gramOutP10N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `10`, odd sector. -/
def oddOutLitP10N17 : ℕ := precomputed% 10816 0x368dba62a638f4b3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP10) (slot (80 * 1260) 35 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `10`, even sector. -/
def evenOutLitP10N17 : ℕ := precomputed% 6400 0xe509f01e8dac9e73
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP10) (slot (80 * 1257) 35 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N17 : oddOut 10 17 = oddOutLitP10N17 ∧
    evenOut 10 17 = evenOutLitP10N17 := by
  have h0 := oddGramNodesP10_spec 34
  have h1 := oddGramNodesP10_spec 35
  have h2 := evenGramNodesP10_spec 34
  have h3 := evenGramNodesP10_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N17 : slot 128 (25 * (25 + 1)) (oddOut 10 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 17) = 1 := by
  rw [gramOutP10N17.1, gramOutP10N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `10`, odd sector. -/
def oddOutLitP10N18 : ℕ := precomputed% 10816 0xebe13c8410015ce4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP10) (slot (80 * 1260) 37 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `10`, even sector. -/
def evenOutLitP10N18 : ℕ := precomputed% 6400 0xb29200f837ff6962
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP10) (slot (80 * 1257) 37 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N18 : oddOut 10 18 = oddOutLitP10N18 ∧
    evenOut 10 18 = evenOutLitP10N18 := by
  have h0 := oddGramNodesP10_spec 36
  have h1 := oddGramNodesP10_spec 37
  have h2 := evenGramNodesP10_spec 36
  have h3 := evenGramNodesP10_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N18 : slot 128 (25 * (25 + 1)) (oddOut 10 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 18) = 1 := by
  rw [gramOutP10N18.1, gramOutP10N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `10`, odd sector. -/
def oddOutLitP10N19 : ℕ := precomputed% 10816 0xefeefabed7e76478
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP10) (slot (80 * 1260) 39 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `10`, even sector. -/
def evenOutLitP10N19 : ℕ := precomputed% 6400 0xf34d379d1cbf2f2c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP10) (slot (80 * 1257) 39 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N19 : oddOut 10 19 = oddOutLitP10N19 ∧
    evenOut 10 19 = evenOutLitP10N19 := by
  have h0 := oddGramNodesP10_spec 38
  have h1 := oddGramNodesP10_spec 39
  have h2 := evenGramNodesP10_spec 38
  have h3 := evenGramNodesP10_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N19 : slot 128 (25 * (25 + 1)) (oddOut 10 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 19) = 1 := by
  rw [gramOutP10N19.1, gramOutP10N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B4 : ℕ := precomputed% 20800 0xbad8e8386424bfc3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 16 : ℤ) * pairsWide 650 oddOutLitP10N16)
      ((gramNodeWeight 10 17 : ℤ) * pairsWide 650 oddOutLitP10N17))
      ((gramNodeWeight 10 18 : ℤ) * pairsWide 650 oddOutLitP10N18))
      ((gramNodeWeight 10 19 : ℤ) * pairsWide 650 oddOutLitP10N19))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B4 : (oddSumLitP10B4 : ℤ) =
    (gramNodeWeight 10 16 : ℤ) * pairsWide 650 (oddOut 10 16) +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 650 (oddOut 10 17) +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 650 (oddOut 10 18) +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 650 (oddOut 10 19) + zBias 256 650 := by
  rw [gramOutP10N16.1, gramOutP10N17.1, gramOutP10N18.1, gramOutP10N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B4 : ℕ := precomputed% 12160 0x7df18a2645c1339a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 16 : ℤ) * pairsWide 380 evenOutLitP10N16)
      ((gramNodeWeight 10 17 : ℤ) * pairsWide 380 evenOutLitP10N17))
      ((gramNodeWeight 10 18 : ℤ) * pairsWide 380 evenOutLitP10N18))
      ((gramNodeWeight 10 19 : ℤ) * pairsWide 380 evenOutLitP10N19))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B4 : (evenSumLitP10B4 : ℤ) =
    (gramNodeWeight 10 16 : ℤ) * pairsWide 380 (evenOut 10 16) +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 380 (evenOut 10 17) +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 380 (evenOut 10 18) +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 380 (evenOut 10 19) + zBias 256 380 := by
  rw [gramOutP10N16.2, gramOutP10N17.2, gramOutP10N18.2, gramOutP10N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `10`, odd sector. -/
def oddOutLitP10N20 : ℕ := precomputed% 10816 0x9a4dc1b8a2f1ad8a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP10) (slot (80 * 1260) 41 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `10`, even sector. -/
def evenOutLitP10N20 : ℕ := precomputed% 6400 0x122e2dc7f4c86301
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP10) (slot (80 * 1257) 41 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N20 : oddOut 10 20 = oddOutLitP10N20 ∧
    evenOut 10 20 = evenOutLitP10N20 := by
  have h0 := oddGramNodesP10_spec 40
  have h1 := oddGramNodesP10_spec 41
  have h2 := evenGramNodesP10_spec 40
  have h3 := evenGramNodesP10_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N20 : slot 128 (25 * (25 + 1)) (oddOut 10 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 20) = 1 := by
  rw [gramOutP10N20.1, gramOutP10N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `10`, odd sector. -/
def oddOutLitP10N21 : ℕ := precomputed% 10816 0x2532da69300f3aa3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP10) (slot (80 * 1260) 43 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `10`, even sector. -/
def evenOutLitP10N21 : ℕ := precomputed% 6400 0xfec0d5e0d79acb9d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP10) (slot (80 * 1257) 43 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N21 : oddOut 10 21 = oddOutLitP10N21 ∧
    evenOut 10 21 = evenOutLitP10N21 := by
  have h0 := oddGramNodesP10_spec 42
  have h1 := oddGramNodesP10_spec 43
  have h2 := evenGramNodesP10_spec 42
  have h3 := evenGramNodesP10_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N21 : slot 128 (25 * (25 + 1)) (oddOut 10 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 21) = 1 := by
  rw [gramOutP10N21.1, gramOutP10N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `10`, odd sector. -/
def oddOutLitP10N22 : ℕ := precomputed% 10816 0x258ebb9ca0b7f3aa
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP10) (slot (80 * 1260) 45 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `10`, even sector. -/
def evenOutLitP10N22 : ℕ := precomputed% 6400 0xa138d238b1c301bd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP10) (slot (80 * 1257) 45 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N22 : oddOut 10 22 = oddOutLitP10N22 ∧
    evenOut 10 22 = evenOutLitP10N22 := by
  have h0 := oddGramNodesP10_spec 44
  have h1 := oddGramNodesP10_spec 45
  have h2 := evenGramNodesP10_spec 44
  have h3 := evenGramNodesP10_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N22 : slot 128 (25 * (25 + 1)) (oddOut 10 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 22) = 1 := by
  rw [gramOutP10N22.1, gramOutP10N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `10`, odd sector. -/
def oddOutLitP10N23 : ℕ := precomputed% 10816 0xb9067aacae6bc8ac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 10 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP10) (slot (80 * 1260) 47 oddGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `10`, even sector. -/
def evenOutLitP10N23 : ℕ := precomputed% 6400 0x866242c0b2fb1a61
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 10 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP10) (slot (80 * 1257) 47 evenGramNodesP10)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `10` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 10 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP10N23 : oddOut 10 23 = oddOutLitP10N23 ∧
    evenOut 10 23 = evenOutLitP10N23 := by
  have h0 := oddGramNodesP10_spec 46
  have h1 := oddGramNodesP10_spec 47
  have h2 := evenGramNodesP10_spec 46
  have h3 := evenGramNodesP10_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `10`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP10N23 : slot 128 (25 * (25 + 1)) (oddOut 10 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 10 23) = 1 := by
  rw [gramOutP10N23.1, gramOutP10N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `10`, odd sector, plus the
bias. -/
def oddSumLitP10B5 : ℕ := precomputed% 20800 0x6b910892a8b3efe1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 20 : ℤ) * pairsWide 650 oddOutLitP10N20)
      ((gramNodeWeight 10 21 : ℤ) * pairsWide 650 oddOutLitP10N21))
      ((gramNodeWeight 10 22 : ℤ) * pairsWide 650 oddOutLitP10N22))
      ((gramNodeWeight 10 23 : ℤ) * pairsWide 650 oddOutLitP10N23))
    (zBias 256 650)))

/-- On panel `10`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP10B5 : (oddSumLitP10B5 : ℤ) =
    (gramNodeWeight 10 20 : ℤ) * pairsWide 650 (oddOut 10 20) +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 650 (oddOut 10 21) +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 650 (oddOut 10 22) +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 650 (oddOut 10 23) + zBias 256 650 := by
  rw [gramOutP10N20.1, gramOutP10N21.1, gramOutP10N22.1, gramOutP10N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `10`, even sector, plus the
bias. -/
def evenSumLitP10B5 : ℕ := precomputed% 12160 0x875a7389b956be9d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 10 20 : ℤ) * pairsWide 380 evenOutLitP10N20)
      ((gramNodeWeight 10 21 : ℤ) * pairsWide 380 evenOutLitP10N21))
      ((gramNodeWeight 10 22 : ℤ) * pairsWide 380 evenOutLitP10N22))
      ((gramNodeWeight 10 23 : ℤ) * pairsWide 380 evenOutLitP10N23))
    (zBias 256 380)))

/-- On panel `10`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP10B5 : (evenSumLitP10B5 : ℤ) =
    (gramNodeWeight 10 20 : ℤ) * pairsWide 380 (evenOut 10 20) +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 380 (evenOut 10 21) +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 380 (evenOut 10 22) +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 380 (evenOut 10 23) + zBias 256 380 := by
  rw [gramOutP10N20.2, gramOutP10N21.2, gramOutP10N22.2, gramOutP10N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
