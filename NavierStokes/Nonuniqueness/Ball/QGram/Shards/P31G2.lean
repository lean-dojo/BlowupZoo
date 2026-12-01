/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `31`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `31`, odd sector. -/
def oddOutLitP31N16 : ℕ := precomputed% 10816 0x498e14b44baaa7c5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP31) (slot (80 * 1260) 33 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `31`, even sector. -/
def evenOutLitP31N16 : ℕ := precomputed% 6400 0x2ab17f9afbc3a0da
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP31) (slot (80 * 1257) 33 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N16 : oddOut 31 16 = oddOutLitP31N16 ∧
    evenOut 31 16 = evenOutLitP31N16 := by
  have h0 := oddGramNodesP31_spec 32
  have h1 := oddGramNodesP31_spec 33
  have h2 := evenGramNodesP31_spec 32
  have h3 := evenGramNodesP31_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N16 : slot 128 (25 * (25 + 1)) (oddOut 31 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 16) = 1 := by
  rw [gramOutP31N16.1, gramOutP31N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `31`, odd sector. -/
def oddOutLitP31N17 : ℕ := precomputed% 10816 0x3ca424c076a1c66c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP31) (slot (80 * 1260) 35 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `31`, even sector. -/
def evenOutLitP31N17 : ℕ := precomputed% 6400 0x8ad61e0d79e7644f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP31) (slot (80 * 1257) 35 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N17 : oddOut 31 17 = oddOutLitP31N17 ∧
    evenOut 31 17 = evenOutLitP31N17 := by
  have h0 := oddGramNodesP31_spec 34
  have h1 := oddGramNodesP31_spec 35
  have h2 := evenGramNodesP31_spec 34
  have h3 := evenGramNodesP31_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N17 : slot 128 (25 * (25 + 1)) (oddOut 31 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 17) = 1 := by
  rw [gramOutP31N17.1, gramOutP31N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `31`, odd sector. -/
def oddOutLitP31N18 : ℕ := precomputed% 10816 0x44cfff80b754a3bb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP31) (slot (80 * 1260) 37 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `31`, even sector. -/
def evenOutLitP31N18 : ℕ := precomputed% 6400 0x7184bc59ced7e2e2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP31) (slot (80 * 1257) 37 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N18 : oddOut 31 18 = oddOutLitP31N18 ∧
    evenOut 31 18 = evenOutLitP31N18 := by
  have h0 := oddGramNodesP31_spec 36
  have h1 := oddGramNodesP31_spec 37
  have h2 := evenGramNodesP31_spec 36
  have h3 := evenGramNodesP31_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N18 : slot 128 (25 * (25 + 1)) (oddOut 31 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 18) = 1 := by
  rw [gramOutP31N18.1, gramOutP31N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `31`, odd sector. -/
def oddOutLitP31N19 : ℕ := precomputed% 10816 0xfce5b1e53abe687a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP31) (slot (80 * 1260) 39 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `31`, even sector. -/
def evenOutLitP31N19 : ℕ := precomputed% 6400 0x2932e0b3801f5d3b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP31) (slot (80 * 1257) 39 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N19 : oddOut 31 19 = oddOutLitP31N19 ∧
    evenOut 31 19 = evenOutLitP31N19 := by
  have h0 := oddGramNodesP31_spec 38
  have h1 := oddGramNodesP31_spec 39
  have h2 := evenGramNodesP31_spec 38
  have h3 := evenGramNodesP31_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N19 : slot 128 (25 * (25 + 1)) (oddOut 31 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 19) = 1 := by
  rw [gramOutP31N19.1, gramOutP31N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B4 : ℕ := precomputed% 20800 0x29500720897fb157
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 16 : ℤ) * pairsWide 650 oddOutLitP31N16)
      ((gramNodeWeight 31 17 : ℤ) * pairsWide 650 oddOutLitP31N17))
      ((gramNodeWeight 31 18 : ℤ) * pairsWide 650 oddOutLitP31N18))
      ((gramNodeWeight 31 19 : ℤ) * pairsWide 650 oddOutLitP31N19))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B4 : (oddSumLitP31B4 : ℤ) =
    (gramNodeWeight 31 16 : ℤ) * pairsWide 650 (oddOut 31 16) +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 650 (oddOut 31 17) +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 650 (oddOut 31 18) +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 650 (oddOut 31 19) + zBias 256 650 := by
  rw [gramOutP31N16.1, gramOutP31N17.1, gramOutP31N18.1, gramOutP31N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B4 : ℕ := precomputed% 12160 0xb1cea39d7cb9aa5b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 16 : ℤ) * pairsWide 380 evenOutLitP31N16)
      ((gramNodeWeight 31 17 : ℤ) * pairsWide 380 evenOutLitP31N17))
      ((gramNodeWeight 31 18 : ℤ) * pairsWide 380 evenOutLitP31N18))
      ((gramNodeWeight 31 19 : ℤ) * pairsWide 380 evenOutLitP31N19))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B4 : (evenSumLitP31B4 : ℤ) =
    (gramNodeWeight 31 16 : ℤ) * pairsWide 380 (evenOut 31 16) +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 380 (evenOut 31 17) +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 380 (evenOut 31 18) +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 380 (evenOut 31 19) + zBias 256 380 := by
  rw [gramOutP31N16.2, gramOutP31N17.2, gramOutP31N18.2, gramOutP31N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `31`, odd sector. -/
def oddOutLitP31N20 : ℕ := precomputed% 10816 0x8b70da3b1578ef9b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP31) (slot (80 * 1260) 41 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `31`, even sector. -/
def evenOutLitP31N20 : ℕ := precomputed% 6400 0xfb9a10b9e7493f5b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP31) (slot (80 * 1257) 41 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N20 : oddOut 31 20 = oddOutLitP31N20 ∧
    evenOut 31 20 = evenOutLitP31N20 := by
  have h0 := oddGramNodesP31_spec 40
  have h1 := oddGramNodesP31_spec 41
  have h2 := evenGramNodesP31_spec 40
  have h3 := evenGramNodesP31_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N20 : slot 128 (25 * (25 + 1)) (oddOut 31 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 20) = 1 := by
  rw [gramOutP31N20.1, gramOutP31N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `31`, odd sector. -/
def oddOutLitP31N21 : ℕ := precomputed% 10816 0xbaeb664d4b4f44d3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP31) (slot (80 * 1260) 43 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `31`, even sector. -/
def evenOutLitP31N21 : ℕ := precomputed% 6400 0xf4ff5fcc8f1781ed
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP31) (slot (80 * 1257) 43 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N21 : oddOut 31 21 = oddOutLitP31N21 ∧
    evenOut 31 21 = evenOutLitP31N21 := by
  have h0 := oddGramNodesP31_spec 42
  have h1 := oddGramNodesP31_spec 43
  have h2 := evenGramNodesP31_spec 42
  have h3 := evenGramNodesP31_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N21 : slot 128 (25 * (25 + 1)) (oddOut 31 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 21) = 1 := by
  rw [gramOutP31N21.1, gramOutP31N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `31`, odd sector. -/
def oddOutLitP31N22 : ℕ := precomputed% 10816 0xefb36a0fc3f641b9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP31) (slot (80 * 1260) 45 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `31`, even sector. -/
def evenOutLitP31N22 : ℕ := precomputed% 6400 0xbd6974e1ed933400
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP31) (slot (80 * 1257) 45 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N22 : oddOut 31 22 = oddOutLitP31N22 ∧
    evenOut 31 22 = evenOutLitP31N22 := by
  have h0 := oddGramNodesP31_spec 44
  have h1 := oddGramNodesP31_spec 45
  have h2 := evenGramNodesP31_spec 44
  have h3 := evenGramNodesP31_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N22 : slot 128 (25 * (25 + 1)) (oddOut 31 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 22) = 1 := by
  rw [gramOutP31N22.1, gramOutP31N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `31`, odd sector. -/
def oddOutLitP31N23 : ℕ := precomputed% 10816 0x646f13c834109a21
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP31) (slot (80 * 1260) 47 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `31`, even sector. -/
def evenOutLitP31N23 : ℕ := precomputed% 6400 0xd2fa10d5844d1da4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP31) (slot (80 * 1257) 47 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N23 : oddOut 31 23 = oddOutLitP31N23 ∧
    evenOut 31 23 = evenOutLitP31N23 := by
  have h0 := oddGramNodesP31_spec 46
  have h1 := oddGramNodesP31_spec 47
  have h2 := evenGramNodesP31_spec 46
  have h3 := evenGramNodesP31_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N23 : slot 128 (25 * (25 + 1)) (oddOut 31 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 23) = 1 := by
  rw [gramOutP31N23.1, gramOutP31N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B5 : ℕ := precomputed% 20800 0x2a8aac4dc707ff74
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 20 : ℤ) * pairsWide 650 oddOutLitP31N20)
      ((gramNodeWeight 31 21 : ℤ) * pairsWide 650 oddOutLitP31N21))
      ((gramNodeWeight 31 22 : ℤ) * pairsWide 650 oddOutLitP31N22))
      ((gramNodeWeight 31 23 : ℤ) * pairsWide 650 oddOutLitP31N23))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B5 : (oddSumLitP31B5 : ℤ) =
    (gramNodeWeight 31 20 : ℤ) * pairsWide 650 (oddOut 31 20) +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 650 (oddOut 31 21) +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 650 (oddOut 31 22) +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 650 (oddOut 31 23) + zBias 256 650 := by
  rw [gramOutP31N20.1, gramOutP31N21.1, gramOutP31N22.1, gramOutP31N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B5 : ℕ := precomputed% 12160 0x18003c5cf8ed7a9a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 20 : ℤ) * pairsWide 380 evenOutLitP31N20)
      ((gramNodeWeight 31 21 : ℤ) * pairsWide 380 evenOutLitP31N21))
      ((gramNodeWeight 31 22 : ℤ) * pairsWide 380 evenOutLitP31N22))
      ((gramNodeWeight 31 23 : ℤ) * pairsWide 380 evenOutLitP31N23))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B5 : (evenSumLitP31B5 : ℤ) =
    (gramNodeWeight 31 20 : ℤ) * pairsWide 380 (evenOut 31 20) +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 380 (evenOut 31 21) +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 380 (evenOut 31 22) +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 380 (evenOut 31 23) + zBias 256 380 := by
  rw [gramOutP31N20.2, gramOutP31N21.2, gramOutP31N22.2, gramOutP31N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
