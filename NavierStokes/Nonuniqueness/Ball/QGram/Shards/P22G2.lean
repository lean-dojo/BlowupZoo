/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `22`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `22`, odd sector. -/
def oddOutLitP22N16 : ℕ := precomputed% 10816 0xb08d7ed6d8368cb2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP22) (slot (80 * 1260) 33 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `22`, even sector. -/
def evenOutLitP22N16 : ℕ := precomputed% 6400 0xc0abd7911f3a4399
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP22) (slot (80 * 1257) 33 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N16 : oddOut 22 16 = oddOutLitP22N16 ∧
    evenOut 22 16 = evenOutLitP22N16 := by
  have h0 := oddGramNodesP22_spec 32
  have h1 := oddGramNodesP22_spec 33
  have h2 := evenGramNodesP22_spec 32
  have h3 := evenGramNodesP22_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N16 : slot 128 (25 * (25 + 1)) (oddOut 22 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 16) = 1 := by
  rw [gramOutP22N16.1, gramOutP22N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `22`, odd sector. -/
def oddOutLitP22N17 : ℕ := precomputed% 10816 0x9c6e8a3805711d94
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP22) (slot (80 * 1260) 35 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `22`, even sector. -/
def evenOutLitP22N17 : ℕ := precomputed% 6400 0x0493dbaf59fd12a7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP22) (slot (80 * 1257) 35 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N17 : oddOut 22 17 = oddOutLitP22N17 ∧
    evenOut 22 17 = evenOutLitP22N17 := by
  have h0 := oddGramNodesP22_spec 34
  have h1 := oddGramNodesP22_spec 35
  have h2 := evenGramNodesP22_spec 34
  have h3 := evenGramNodesP22_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N17 : slot 128 (25 * (25 + 1)) (oddOut 22 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 17) = 1 := by
  rw [gramOutP22N17.1, gramOutP22N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `22`, odd sector. -/
def oddOutLitP22N18 : ℕ := precomputed% 10816 0xf880fcfac1eecde5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP22) (slot (80 * 1260) 37 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `22`, even sector. -/
def evenOutLitP22N18 : ℕ := precomputed% 6400 0xf5c689d1970714c4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP22) (slot (80 * 1257) 37 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N18 : oddOut 22 18 = oddOutLitP22N18 ∧
    evenOut 22 18 = evenOutLitP22N18 := by
  have h0 := oddGramNodesP22_spec 36
  have h1 := oddGramNodesP22_spec 37
  have h2 := evenGramNodesP22_spec 36
  have h3 := evenGramNodesP22_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N18 : slot 128 (25 * (25 + 1)) (oddOut 22 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 18) = 1 := by
  rw [gramOutP22N18.1, gramOutP22N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `22`, odd sector. -/
def oddOutLitP22N19 : ℕ := precomputed% 10816 0xee457cbfa9588429
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP22) (slot (80 * 1260) 39 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `22`, even sector. -/
def evenOutLitP22N19 : ℕ := precomputed% 6400 0xf1fc2c0d3202858d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP22) (slot (80 * 1257) 39 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N19 : oddOut 22 19 = oddOutLitP22N19 ∧
    evenOut 22 19 = evenOutLitP22N19 := by
  have h0 := oddGramNodesP22_spec 38
  have h1 := oddGramNodesP22_spec 39
  have h2 := evenGramNodesP22_spec 38
  have h3 := evenGramNodesP22_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N19 : slot 128 (25 * (25 + 1)) (oddOut 22 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 19) = 1 := by
  rw [gramOutP22N19.1, gramOutP22N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `22`, odd sector, plus the
bias. -/
def oddSumLitP22B4 : ℕ := precomputed% 20800 0xd951e67cfa0cac11
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 16 : ℤ) * pairsWide 650 oddOutLitP22N16)
      ((gramNodeWeight 22 17 : ℤ) * pairsWide 650 oddOutLitP22N17))
      ((gramNodeWeight 22 18 : ℤ) * pairsWide 650 oddOutLitP22N18))
      ((gramNodeWeight 22 19 : ℤ) * pairsWide 650 oddOutLitP22N19))
    (zBias 256 650)))

/-- On panel `22`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP22B4 : (oddSumLitP22B4 : ℤ) =
    (gramNodeWeight 22 16 : ℤ) * pairsWide 650 (oddOut 22 16) +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 650 (oddOut 22 17) +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 650 (oddOut 22 18) +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 650 (oddOut 22 19) + zBias 256 650 := by
  rw [gramOutP22N16.1, gramOutP22N17.1, gramOutP22N18.1, gramOutP22N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `22`, even sector, plus the
bias. -/
def evenSumLitP22B4 : ℕ := precomputed% 12160 0x75b483933a940129
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 16 : ℤ) * pairsWide 380 evenOutLitP22N16)
      ((gramNodeWeight 22 17 : ℤ) * pairsWide 380 evenOutLitP22N17))
      ((gramNodeWeight 22 18 : ℤ) * pairsWide 380 evenOutLitP22N18))
      ((gramNodeWeight 22 19 : ℤ) * pairsWide 380 evenOutLitP22N19))
    (zBias 256 380)))

/-- On panel `22`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP22B4 : (evenSumLitP22B4 : ℤ) =
    (gramNodeWeight 22 16 : ℤ) * pairsWide 380 (evenOut 22 16) +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 380 (evenOut 22 17) +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 380 (evenOut 22 18) +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 380 (evenOut 22 19) + zBias 256 380 := by
  rw [gramOutP22N16.2, gramOutP22N17.2, gramOutP22N18.2, gramOutP22N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `22`, odd sector. -/
def oddOutLitP22N20 : ℕ := precomputed% 10816 0xd77fe69e00ca0032
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP22) (slot (80 * 1260) 41 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `22`, even sector. -/
def evenOutLitP22N20 : ℕ := precomputed% 6400 0x682525f091057455
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP22) (slot (80 * 1257) 41 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N20 : oddOut 22 20 = oddOutLitP22N20 ∧
    evenOut 22 20 = evenOutLitP22N20 := by
  have h0 := oddGramNodesP22_spec 40
  have h1 := oddGramNodesP22_spec 41
  have h2 := evenGramNodesP22_spec 40
  have h3 := evenGramNodesP22_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N20 : slot 128 (25 * (25 + 1)) (oddOut 22 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 20) = 1 := by
  rw [gramOutP22N20.1, gramOutP22N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `22`, odd sector. -/
def oddOutLitP22N21 : ℕ := precomputed% 10816 0x765ad9254ec3e7f8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP22) (slot (80 * 1260) 43 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `22`, even sector. -/
def evenOutLitP22N21 : ℕ := precomputed% 6400 0xb5998a5be3c4d413
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP22) (slot (80 * 1257) 43 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N21 : oddOut 22 21 = oddOutLitP22N21 ∧
    evenOut 22 21 = evenOutLitP22N21 := by
  have h0 := oddGramNodesP22_spec 42
  have h1 := oddGramNodesP22_spec 43
  have h2 := evenGramNodesP22_spec 42
  have h3 := evenGramNodesP22_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N21 : slot 128 (25 * (25 + 1)) (oddOut 22 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 21) = 1 := by
  rw [gramOutP22N21.1, gramOutP22N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `22`, odd sector. -/
def oddOutLitP22N22 : ℕ := precomputed% 10816 0x4e7d332ab4a3a49a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP22) (slot (80 * 1260) 45 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `22`, even sector. -/
def evenOutLitP22N22 : ℕ := precomputed% 6400 0x14e7f855c1c16e60
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP22) (slot (80 * 1257) 45 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N22 : oddOut 22 22 = oddOutLitP22N22 ∧
    evenOut 22 22 = evenOutLitP22N22 := by
  have h0 := oddGramNodesP22_spec 44
  have h1 := oddGramNodesP22_spec 45
  have h2 := evenGramNodesP22_spec 44
  have h3 := evenGramNodesP22_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N22 : slot 128 (25 * (25 + 1)) (oddOut 22 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 22) = 1 := by
  rw [gramOutP22N22.1, gramOutP22N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `22`, odd sector. -/
def oddOutLitP22N23 : ℕ := precomputed% 10816 0x7dce4adad3e12f75
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 22 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP22) (slot (80 * 1260) 47 oddGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `22`, even sector. -/
def evenOutLitP22N23 : ℕ := precomputed% 6400 0xd3089e5c57d9946e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 22 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP22) (slot (80 * 1257) 47 evenGramNodesP22)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `22` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 22 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP22N23 : oddOut 22 23 = oddOutLitP22N23 ∧
    evenOut 22 23 = evenOutLitP22N23 := by
  have h0 := oddGramNodesP22_spec 46
  have h1 := oddGramNodesP22_spec 47
  have h2 := evenGramNodesP22_spec 46
  have h3 := evenGramNodesP22_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `22`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP22N23 : slot 128 (25 * (25 + 1)) (oddOut 22 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 22 23) = 1 := by
  rw [gramOutP22N23.1, gramOutP22N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `22`, odd sector, plus the
bias. -/
def oddSumLitP22B5 : ℕ := precomputed% 20800 0x923f1d9fb3dee97b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 20 : ℤ) * pairsWide 650 oddOutLitP22N20)
      ((gramNodeWeight 22 21 : ℤ) * pairsWide 650 oddOutLitP22N21))
      ((gramNodeWeight 22 22 : ℤ) * pairsWide 650 oddOutLitP22N22))
      ((gramNodeWeight 22 23 : ℤ) * pairsWide 650 oddOutLitP22N23))
    (zBias 256 650)))

/-- On panel `22`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP22B5 : (oddSumLitP22B5 : ℤ) =
    (gramNodeWeight 22 20 : ℤ) * pairsWide 650 (oddOut 22 20) +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 650 (oddOut 22 21) +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 650 (oddOut 22 22) +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 650 (oddOut 22 23) + zBias 256 650 := by
  rw [gramOutP22N20.1, gramOutP22N21.1, gramOutP22N22.1, gramOutP22N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `22`, even sector, plus the
bias. -/
def evenSumLitP22B5 : ℕ := precomputed% 12160 0x57d6888803d826c0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 22 20 : ℤ) * pairsWide 380 evenOutLitP22N20)
      ((gramNodeWeight 22 21 : ℤ) * pairsWide 380 evenOutLitP22N21))
      ((gramNodeWeight 22 22 : ℤ) * pairsWide 380 evenOutLitP22N22))
      ((gramNodeWeight 22 23 : ℤ) * pairsWide 380 evenOutLitP22N23))
    (zBias 256 380)))

/-- On panel `22`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP22B5 : (evenSumLitP22B5 : ℤ) =
    (gramNodeWeight 22 20 : ℤ) * pairsWide 380 (evenOut 22 20) +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 380 (evenOut 22 21) +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 380 (evenOut 22 22) +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 380 (evenOut 22 23) + zBias 256 380 := by
  rw [gramOutP22N20.2, gramOutP22N21.2, gramOutP22N22.2, gramOutP22N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
