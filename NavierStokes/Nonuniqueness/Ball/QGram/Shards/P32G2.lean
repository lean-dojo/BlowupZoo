/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `32`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `32`, odd sector. -/
def oddOutLitP32N16 : ℕ := precomputed% 10816 0x27d3e5ef5027795e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP32) (slot (80 * 1260) 33 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `32`, even sector. -/
def evenOutLitP32N16 : ℕ := precomputed% 6400 0xa04f686de8861706
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP32) (slot (80 * 1257) 33 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N16 : oddOut 32 16 = oddOutLitP32N16 ∧
    evenOut 32 16 = evenOutLitP32N16 := by
  have h0 := oddGramNodesP32_spec 32
  have h1 := oddGramNodesP32_spec 33
  have h2 := evenGramNodesP32_spec 32
  have h3 := evenGramNodesP32_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N16 : slot 128 (25 * (25 + 1)) (oddOut 32 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 16) = 1 := by
  rw [gramOutP32N16.1, gramOutP32N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `32`, odd sector. -/
def oddOutLitP32N17 : ℕ := precomputed% 10816 0x15ff0841f5164c54
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP32) (slot (80 * 1260) 35 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `32`, even sector. -/
def evenOutLitP32N17 : ℕ := precomputed% 6400 0x3a7845b73d953078
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP32) (slot (80 * 1257) 35 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N17 : oddOut 32 17 = oddOutLitP32N17 ∧
    evenOut 32 17 = evenOutLitP32N17 := by
  have h0 := oddGramNodesP32_spec 34
  have h1 := oddGramNodesP32_spec 35
  have h2 := evenGramNodesP32_spec 34
  have h3 := evenGramNodesP32_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N17 : slot 128 (25 * (25 + 1)) (oddOut 32 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 17) = 1 := by
  rw [gramOutP32N17.1, gramOutP32N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `32`, odd sector. -/
def oddOutLitP32N18 : ℕ := precomputed% 10816 0x2330674a28369253
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP32) (slot (80 * 1260) 37 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `32`, even sector. -/
def evenOutLitP32N18 : ℕ := precomputed% 6400 0xa51e12fc2d6ba3b3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP32) (slot (80 * 1257) 37 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N18 : oddOut 32 18 = oddOutLitP32N18 ∧
    evenOut 32 18 = evenOutLitP32N18 := by
  have h0 := oddGramNodesP32_spec 36
  have h1 := oddGramNodesP32_spec 37
  have h2 := evenGramNodesP32_spec 36
  have h3 := evenGramNodesP32_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N18 : slot 128 (25 * (25 + 1)) (oddOut 32 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 18) = 1 := by
  rw [gramOutP32N18.1, gramOutP32N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `32`, odd sector. -/
def oddOutLitP32N19 : ℕ := precomputed% 10816 0x024121610137811f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP32) (slot (80 * 1260) 39 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `32`, even sector. -/
def evenOutLitP32N19 : ℕ := precomputed% 6400 0x90958a4fba11edb3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP32) (slot (80 * 1257) 39 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N19 : oddOut 32 19 = oddOutLitP32N19 ∧
    evenOut 32 19 = evenOutLitP32N19 := by
  have h0 := oddGramNodesP32_spec 38
  have h1 := oddGramNodesP32_spec 39
  have h2 := evenGramNodesP32_spec 38
  have h3 := evenGramNodesP32_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N19 : slot 128 (25 * (25 + 1)) (oddOut 32 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 19) = 1 := by
  rw [gramOutP32N19.1, gramOutP32N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `32`, odd sector, plus the
bias. -/
def oddSumLitP32B4 : ℕ := precomputed% 20800 0xc1a3ef10bad23a9e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 16 : ℤ) * pairsWide 650 oddOutLitP32N16)
      ((gramNodeWeight 32 17 : ℤ) * pairsWide 650 oddOutLitP32N17))
      ((gramNodeWeight 32 18 : ℤ) * pairsWide 650 oddOutLitP32N18))
      ((gramNodeWeight 32 19 : ℤ) * pairsWide 650 oddOutLitP32N19))
    (zBias 256 650)))

/-- On panel `32`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP32B4 : (oddSumLitP32B4 : ℤ) =
    (gramNodeWeight 32 16 : ℤ) * pairsWide 650 (oddOut 32 16) +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 650 (oddOut 32 17) +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 650 (oddOut 32 18) +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 650 (oddOut 32 19) + zBias 256 650 := by
  rw [gramOutP32N16.1, gramOutP32N17.1, gramOutP32N18.1, gramOutP32N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `32`, even sector, plus the
bias. -/
def evenSumLitP32B4 : ℕ := precomputed% 12160 0xcde9245b49206793
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 16 : ℤ) * pairsWide 380 evenOutLitP32N16)
      ((gramNodeWeight 32 17 : ℤ) * pairsWide 380 evenOutLitP32N17))
      ((gramNodeWeight 32 18 : ℤ) * pairsWide 380 evenOutLitP32N18))
      ((gramNodeWeight 32 19 : ℤ) * pairsWide 380 evenOutLitP32N19))
    (zBias 256 380)))

/-- On panel `32`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP32B4 : (evenSumLitP32B4 : ℤ) =
    (gramNodeWeight 32 16 : ℤ) * pairsWide 380 (evenOut 32 16) +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 380 (evenOut 32 17) +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 380 (evenOut 32 18) +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 380 (evenOut 32 19) + zBias 256 380 := by
  rw [gramOutP32N16.2, gramOutP32N17.2, gramOutP32N18.2, gramOutP32N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `32`, odd sector. -/
def oddOutLitP32N20 : ℕ := precomputed% 10816 0x88546103108e9a76
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP32) (slot (80 * 1260) 41 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `32`, even sector. -/
def evenOutLitP32N20 : ℕ := precomputed% 6400 0x2c5000f643336f15
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP32) (slot (80 * 1257) 41 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N20 : oddOut 32 20 = oddOutLitP32N20 ∧
    evenOut 32 20 = evenOutLitP32N20 := by
  have h0 := oddGramNodesP32_spec 40
  have h1 := oddGramNodesP32_spec 41
  have h2 := evenGramNodesP32_spec 40
  have h3 := evenGramNodesP32_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N20 : slot 128 (25 * (25 + 1)) (oddOut 32 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 20) = 1 := by
  rw [gramOutP32N20.1, gramOutP32N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `32`, odd sector. -/
def oddOutLitP32N21 : ℕ := precomputed% 10816 0x1a3fad6ecd44f6fb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP32) (slot (80 * 1260) 43 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `32`, even sector. -/
def evenOutLitP32N21 : ℕ := precomputed% 6400 0xf545cc24afea8916
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP32) (slot (80 * 1257) 43 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N21 : oddOut 32 21 = oddOutLitP32N21 ∧
    evenOut 32 21 = evenOutLitP32N21 := by
  have h0 := oddGramNodesP32_spec 42
  have h1 := oddGramNodesP32_spec 43
  have h2 := evenGramNodesP32_spec 42
  have h3 := evenGramNodesP32_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N21 : slot 128 (25 * (25 + 1)) (oddOut 32 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 21) = 1 := by
  rw [gramOutP32N21.1, gramOutP32N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `32`, odd sector. -/
def oddOutLitP32N22 : ℕ := precomputed% 10816 0xbce85be6e60796c4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP32) (slot (80 * 1260) 45 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `32`, even sector. -/
def evenOutLitP32N22 : ℕ := precomputed% 6400 0xd3157f357a1c827a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP32) (slot (80 * 1257) 45 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N22 : oddOut 32 22 = oddOutLitP32N22 ∧
    evenOut 32 22 = evenOutLitP32N22 := by
  have h0 := oddGramNodesP32_spec 44
  have h1 := oddGramNodesP32_spec 45
  have h2 := evenGramNodesP32_spec 44
  have h3 := evenGramNodesP32_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N22 : slot 128 (25 * (25 + 1)) (oddOut 32 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 22) = 1 := by
  rw [gramOutP32N22.1, gramOutP32N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `32`, odd sector. -/
def oddOutLitP32N23 : ℕ := precomputed% 10816 0x3ff270ea120d2bff
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP32) (slot (80 * 1260) 47 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `32`, even sector. -/
def evenOutLitP32N23 : ℕ := precomputed% 6400 0x68dc23b7b5b3ac85
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP32) (slot (80 * 1257) 47 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N23 : oddOut 32 23 = oddOutLitP32N23 ∧
    evenOut 32 23 = evenOutLitP32N23 := by
  have h0 := oddGramNodesP32_spec 46
  have h1 := oddGramNodesP32_spec 47
  have h2 := evenGramNodesP32_spec 46
  have h3 := evenGramNodesP32_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N23 : slot 128 (25 * (25 + 1)) (oddOut 32 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 23) = 1 := by
  rw [gramOutP32N23.1, gramOutP32N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `32`, odd sector, plus the
bias. -/
def oddSumLitP32B5 : ℕ := precomputed% 20800 0xe5cd63df97cfe63a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 20 : ℤ) * pairsWide 650 oddOutLitP32N20)
      ((gramNodeWeight 32 21 : ℤ) * pairsWide 650 oddOutLitP32N21))
      ((gramNodeWeight 32 22 : ℤ) * pairsWide 650 oddOutLitP32N22))
      ((gramNodeWeight 32 23 : ℤ) * pairsWide 650 oddOutLitP32N23))
    (zBias 256 650)))

/-- On panel `32`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP32B5 : (oddSumLitP32B5 : ℤ) =
    (gramNodeWeight 32 20 : ℤ) * pairsWide 650 (oddOut 32 20) +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 650 (oddOut 32 21) +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 650 (oddOut 32 22) +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 650 (oddOut 32 23) + zBias 256 650 := by
  rw [gramOutP32N20.1, gramOutP32N21.1, gramOutP32N22.1, gramOutP32N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `32`, even sector, plus the
bias. -/
def evenSumLitP32B5 : ℕ := precomputed% 12160 0x788c569c09d5e0d9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 20 : ℤ) * pairsWide 380 evenOutLitP32N20)
      ((gramNodeWeight 32 21 : ℤ) * pairsWide 380 evenOutLitP32N21))
      ((gramNodeWeight 32 22 : ℤ) * pairsWide 380 evenOutLitP32N22))
      ((gramNodeWeight 32 23 : ℤ) * pairsWide 380 evenOutLitP32N23))
    (zBias 256 380)))

/-- On panel `32`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP32B5 : (evenSumLitP32B5 : ℤ) =
    (gramNodeWeight 32 20 : ℤ) * pairsWide 380 (evenOut 32 20) +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 380 (evenOut 32 21) +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 380 (evenOut 32 22) +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 380 (evenOut 32 23) + zBias 256 380 := by
  rw [gramOutP32N20.2, gramOutP32N21.2, gramOutP32N22.2, gramOutP32N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
