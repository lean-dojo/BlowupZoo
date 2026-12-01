/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `28`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `28`, odd sector. -/
def oddOutLitP28N16 : ℕ := precomputed% 10816 0x6eda333a974d0488
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP28) (slot (80 * 1260) 33 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `28`, even sector. -/
def evenOutLitP28N16 : ℕ := precomputed% 6400 0xc18fc750b4aa8460
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP28) (slot (80 * 1257) 33 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N16 : oddOut 28 16 = oddOutLitP28N16 ∧
    evenOut 28 16 = evenOutLitP28N16 := by
  have h0 := oddGramNodesP28_spec 32
  have h1 := oddGramNodesP28_spec 33
  have h2 := evenGramNodesP28_spec 32
  have h3 := evenGramNodesP28_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N16 : slot 128 (25 * (25 + 1)) (oddOut 28 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 16) = 1 := by
  rw [gramOutP28N16.1, gramOutP28N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `28`, odd sector. -/
def oddOutLitP28N17 : ℕ := precomputed% 10816 0x8e37e8a7d6a5d552
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP28) (slot (80 * 1260) 35 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `28`, even sector. -/
def evenOutLitP28N17 : ℕ := precomputed% 6400 0xbe16b82f2cba9c20
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP28) (slot (80 * 1257) 35 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N17 : oddOut 28 17 = oddOutLitP28N17 ∧
    evenOut 28 17 = evenOutLitP28N17 := by
  have h0 := oddGramNodesP28_spec 34
  have h1 := oddGramNodesP28_spec 35
  have h2 := evenGramNodesP28_spec 34
  have h3 := evenGramNodesP28_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N17 : slot 128 (25 * (25 + 1)) (oddOut 28 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 17) = 1 := by
  rw [gramOutP28N17.1, gramOutP28N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `28`, odd sector. -/
def oddOutLitP28N18 : ℕ := precomputed% 10816 0xd90b97d06c97e382
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP28) (slot (80 * 1260) 37 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `28`, even sector. -/
def evenOutLitP28N18 : ℕ := precomputed% 6400 0xc0d66a84dda30355
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP28) (slot (80 * 1257) 37 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N18 : oddOut 28 18 = oddOutLitP28N18 ∧
    evenOut 28 18 = evenOutLitP28N18 := by
  have h0 := oddGramNodesP28_spec 36
  have h1 := oddGramNodesP28_spec 37
  have h2 := evenGramNodesP28_spec 36
  have h3 := evenGramNodesP28_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N18 : slot 128 (25 * (25 + 1)) (oddOut 28 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 18) = 1 := by
  rw [gramOutP28N18.1, gramOutP28N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `28`, odd sector. -/
def oddOutLitP28N19 : ℕ := precomputed% 10816 0x08266538a6360602
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP28) (slot (80 * 1260) 39 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `28`, even sector. -/
def evenOutLitP28N19 : ℕ := precomputed% 6400 0xea2cce652a8569b2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP28) (slot (80 * 1257) 39 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N19 : oddOut 28 19 = oddOutLitP28N19 ∧
    evenOut 28 19 = evenOutLitP28N19 := by
  have h0 := oddGramNodesP28_spec 38
  have h1 := oddGramNodesP28_spec 39
  have h2 := evenGramNodesP28_spec 38
  have h3 := evenGramNodesP28_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N19 : slot 128 (25 * (25 + 1)) (oddOut 28 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 19) = 1 := by
  rw [gramOutP28N19.1, gramOutP28N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B4 : ℕ := precomputed% 20800 0x5337c657d7de9b0e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 16 : ℤ) * pairsWide 650 oddOutLitP28N16)
      ((gramNodeWeight 28 17 : ℤ) * pairsWide 650 oddOutLitP28N17))
      ((gramNodeWeight 28 18 : ℤ) * pairsWide 650 oddOutLitP28N18))
      ((gramNodeWeight 28 19 : ℤ) * pairsWide 650 oddOutLitP28N19))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B4 : (oddSumLitP28B4 : ℤ) =
    (gramNodeWeight 28 16 : ℤ) * pairsWide 650 (oddOut 28 16) +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 650 (oddOut 28 17) +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 650 (oddOut 28 18) +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 650 (oddOut 28 19) + zBias 256 650 := by
  rw [gramOutP28N16.1, gramOutP28N17.1, gramOutP28N18.1, gramOutP28N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B4 : ℕ := precomputed% 12160 0xd3503de09b200eb5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 16 : ℤ) * pairsWide 380 evenOutLitP28N16)
      ((gramNodeWeight 28 17 : ℤ) * pairsWide 380 evenOutLitP28N17))
      ((gramNodeWeight 28 18 : ℤ) * pairsWide 380 evenOutLitP28N18))
      ((gramNodeWeight 28 19 : ℤ) * pairsWide 380 evenOutLitP28N19))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B4 : (evenSumLitP28B4 : ℤ) =
    (gramNodeWeight 28 16 : ℤ) * pairsWide 380 (evenOut 28 16) +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 380 (evenOut 28 17) +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 380 (evenOut 28 18) +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 380 (evenOut 28 19) + zBias 256 380 := by
  rw [gramOutP28N16.2, gramOutP28N17.2, gramOutP28N18.2, gramOutP28N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `28`, odd sector. -/
def oddOutLitP28N20 : ℕ := precomputed% 10816 0x83accca236e7da1d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP28) (slot (80 * 1260) 41 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `28`, even sector. -/
def evenOutLitP28N20 : ℕ := precomputed% 6400 0xf7a60363916b636c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP28) (slot (80 * 1257) 41 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N20 : oddOut 28 20 = oddOutLitP28N20 ∧
    evenOut 28 20 = evenOutLitP28N20 := by
  have h0 := oddGramNodesP28_spec 40
  have h1 := oddGramNodesP28_spec 41
  have h2 := evenGramNodesP28_spec 40
  have h3 := evenGramNodesP28_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N20 : slot 128 (25 * (25 + 1)) (oddOut 28 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 20) = 1 := by
  rw [gramOutP28N20.1, gramOutP28N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `28`, odd sector. -/
def oddOutLitP28N21 : ℕ := precomputed% 10816 0xee13f18311cabff7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP28) (slot (80 * 1260) 43 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `28`, even sector. -/
def evenOutLitP28N21 : ℕ := precomputed% 6400 0x3e49aca9b8c1d4e4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP28) (slot (80 * 1257) 43 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N21 : oddOut 28 21 = oddOutLitP28N21 ∧
    evenOut 28 21 = evenOutLitP28N21 := by
  have h0 := oddGramNodesP28_spec 42
  have h1 := oddGramNodesP28_spec 43
  have h2 := evenGramNodesP28_spec 42
  have h3 := evenGramNodesP28_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N21 : slot 128 (25 * (25 + 1)) (oddOut 28 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 21) = 1 := by
  rw [gramOutP28N21.1, gramOutP28N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `28`, odd sector. -/
def oddOutLitP28N22 : ℕ := precomputed% 10816 0x36929553824dbdcc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP28) (slot (80 * 1260) 45 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `28`, even sector. -/
def evenOutLitP28N22 : ℕ := precomputed% 6400 0x80a137f642621451
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP28) (slot (80 * 1257) 45 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N22 : oddOut 28 22 = oddOutLitP28N22 ∧
    evenOut 28 22 = evenOutLitP28N22 := by
  have h0 := oddGramNodesP28_spec 44
  have h1 := oddGramNodesP28_spec 45
  have h2 := evenGramNodesP28_spec 44
  have h3 := evenGramNodesP28_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N22 : slot 128 (25 * (25 + 1)) (oddOut 28 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 22) = 1 := by
  rw [gramOutP28N22.1, gramOutP28N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `28`, odd sector. -/
def oddOutLitP28N23 : ℕ := precomputed% 10816 0x01f7d99541e34b3a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP28) (slot (80 * 1260) 47 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `28`, even sector. -/
def evenOutLitP28N23 : ℕ := precomputed% 6400 0xd6a5bec65544e165
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP28) (slot (80 * 1257) 47 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N23 : oddOut 28 23 = oddOutLitP28N23 ∧
    evenOut 28 23 = evenOutLitP28N23 := by
  have h0 := oddGramNodesP28_spec 46
  have h1 := oddGramNodesP28_spec 47
  have h2 := evenGramNodesP28_spec 46
  have h3 := evenGramNodesP28_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N23 : slot 128 (25 * (25 + 1)) (oddOut 28 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 23) = 1 := by
  rw [gramOutP28N23.1, gramOutP28N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B5 : ℕ := precomputed% 20800 0xa5c4b98875414da3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 20 : ℤ) * pairsWide 650 oddOutLitP28N20)
      ((gramNodeWeight 28 21 : ℤ) * pairsWide 650 oddOutLitP28N21))
      ((gramNodeWeight 28 22 : ℤ) * pairsWide 650 oddOutLitP28N22))
      ((gramNodeWeight 28 23 : ℤ) * pairsWide 650 oddOutLitP28N23))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B5 : (oddSumLitP28B5 : ℤ) =
    (gramNodeWeight 28 20 : ℤ) * pairsWide 650 (oddOut 28 20) +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 650 (oddOut 28 21) +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 650 (oddOut 28 22) +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 650 (oddOut 28 23) + zBias 256 650 := by
  rw [gramOutP28N20.1, gramOutP28N21.1, gramOutP28N22.1, gramOutP28N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B5 : ℕ := precomputed% 12160 0x37dab7f65420cf40
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 20 : ℤ) * pairsWide 380 evenOutLitP28N20)
      ((gramNodeWeight 28 21 : ℤ) * pairsWide 380 evenOutLitP28N21))
      ((gramNodeWeight 28 22 : ℤ) * pairsWide 380 evenOutLitP28N22))
      ((gramNodeWeight 28 23 : ℤ) * pairsWide 380 evenOutLitP28N23))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B5 : (evenSumLitP28B5 : ℤ) =
    (gramNodeWeight 28 20 : ℤ) * pairsWide 380 (evenOut 28 20) +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 380 (evenOut 28 21) +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 380 (evenOut 28 22) +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 380 (evenOut 28 23) + zBias 256 380 := by
  rw [gramOutP28N20.2, gramOutP28N21.2, gramOutP28N22.2, gramOutP28N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
