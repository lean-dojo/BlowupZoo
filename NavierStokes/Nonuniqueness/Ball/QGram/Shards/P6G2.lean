/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `6`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `6`, odd sector. -/
def oddOutLitP6N16 : ℕ := precomputed% 10816 0x8050604b8d444918
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP6) (slot (80 * 1260) 33 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `6`, even sector. -/
def evenOutLitP6N16 : ℕ := precomputed% 6400 0x6f8a02c8a2867148
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP6) (slot (80 * 1257) 33 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N16 : oddOut 6 16 = oddOutLitP6N16 ∧
    evenOut 6 16 = evenOutLitP6N16 := by
  have h0 := oddGramNodesP6_spec 32
  have h1 := oddGramNodesP6_spec 33
  have h2 := evenGramNodesP6_spec 32
  have h3 := evenGramNodesP6_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N16 : slot 128 (25 * (25 + 1)) (oddOut 6 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 16) = 1 := by
  rw [gramOutP6N16.1, gramOutP6N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `6`, odd sector. -/
def oddOutLitP6N17 : ℕ := precomputed% 10816 0x819d948d5c073b0a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP6) (slot (80 * 1260) 35 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `6`, even sector. -/
def evenOutLitP6N17 : ℕ := precomputed% 6400 0x7c3671fdaab59e2d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP6) (slot (80 * 1257) 35 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N17 : oddOut 6 17 = oddOutLitP6N17 ∧
    evenOut 6 17 = evenOutLitP6N17 := by
  have h0 := oddGramNodesP6_spec 34
  have h1 := oddGramNodesP6_spec 35
  have h2 := evenGramNodesP6_spec 34
  have h3 := evenGramNodesP6_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N17 : slot 128 (25 * (25 + 1)) (oddOut 6 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 17) = 1 := by
  rw [gramOutP6N17.1, gramOutP6N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `6`, odd sector. -/
def oddOutLitP6N18 : ℕ := precomputed% 10816 0x4adbcc944f8be021
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP6) (slot (80 * 1260) 37 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `6`, even sector. -/
def evenOutLitP6N18 : ℕ := precomputed% 6400 0x1df8675d69f12c15
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP6) (slot (80 * 1257) 37 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N18 : oddOut 6 18 = oddOutLitP6N18 ∧
    evenOut 6 18 = evenOutLitP6N18 := by
  have h0 := oddGramNodesP6_spec 36
  have h1 := oddGramNodesP6_spec 37
  have h2 := evenGramNodesP6_spec 36
  have h3 := evenGramNodesP6_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N18 : slot 128 (25 * (25 + 1)) (oddOut 6 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 18) = 1 := by
  rw [gramOutP6N18.1, gramOutP6N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `6`, odd sector. -/
def oddOutLitP6N19 : ℕ := precomputed% 10816 0x68d2f9aeedd7a412
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP6) (slot (80 * 1260) 39 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `6`, even sector. -/
def evenOutLitP6N19 : ℕ := precomputed% 6400 0x2ed5622f6a64df17
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP6) (slot (80 * 1257) 39 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N19 : oddOut 6 19 = oddOutLitP6N19 ∧
    evenOut 6 19 = evenOutLitP6N19 := by
  have h0 := oddGramNodesP6_spec 38
  have h1 := oddGramNodesP6_spec 39
  have h2 := evenGramNodesP6_spec 38
  have h3 := evenGramNodesP6_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N19 : slot 128 (25 * (25 + 1)) (oddOut 6 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 19) = 1 := by
  rw [gramOutP6N19.1, gramOutP6N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `6`, odd sector, plus the
bias. -/
def oddSumLitP6B4 : ℕ := precomputed% 20800 0xb6c269372ed80b5b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 16 : ℤ) * pairsWide 650 oddOutLitP6N16)
      ((gramNodeWeight 6 17 : ℤ) * pairsWide 650 oddOutLitP6N17))
      ((gramNodeWeight 6 18 : ℤ) * pairsWide 650 oddOutLitP6N18))
      ((gramNodeWeight 6 19 : ℤ) * pairsWide 650 oddOutLitP6N19))
    (zBias 256 650)))

/-- On panel `6`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP6B4 : (oddSumLitP6B4 : ℤ) =
    (gramNodeWeight 6 16 : ℤ) * pairsWide 650 (oddOut 6 16) +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 650 (oddOut 6 17) +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 650 (oddOut 6 18) +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 650 (oddOut 6 19) + zBias 256 650 := by
  rw [gramOutP6N16.1, gramOutP6N17.1, gramOutP6N18.1, gramOutP6N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `6`, even sector, plus the
bias. -/
def evenSumLitP6B4 : ℕ := precomputed% 12160 0x50d06e45d81d5c9b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 16 : ℤ) * pairsWide 380 evenOutLitP6N16)
      ((gramNodeWeight 6 17 : ℤ) * pairsWide 380 evenOutLitP6N17))
      ((gramNodeWeight 6 18 : ℤ) * pairsWide 380 evenOutLitP6N18))
      ((gramNodeWeight 6 19 : ℤ) * pairsWide 380 evenOutLitP6N19))
    (zBias 256 380)))

/-- On panel `6`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP6B4 : (evenSumLitP6B4 : ℤ) =
    (gramNodeWeight 6 16 : ℤ) * pairsWide 380 (evenOut 6 16) +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 380 (evenOut 6 17) +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 380 (evenOut 6 18) +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 380 (evenOut 6 19) + zBias 256 380 := by
  rw [gramOutP6N16.2, gramOutP6N17.2, gramOutP6N18.2, gramOutP6N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `6`, odd sector. -/
def oddOutLitP6N20 : ℕ := precomputed% 10816 0x5e5423fef0d20e0c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP6) (slot (80 * 1260) 41 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `6`, even sector. -/
def evenOutLitP6N20 : ℕ := precomputed% 6400 0x67c9427a76e0dbfc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP6) (slot (80 * 1257) 41 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N20 : oddOut 6 20 = oddOutLitP6N20 ∧
    evenOut 6 20 = evenOutLitP6N20 := by
  have h0 := oddGramNodesP6_spec 40
  have h1 := oddGramNodesP6_spec 41
  have h2 := evenGramNodesP6_spec 40
  have h3 := evenGramNodesP6_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N20 : slot 128 (25 * (25 + 1)) (oddOut 6 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 20) = 1 := by
  rw [gramOutP6N20.1, gramOutP6N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `6`, odd sector. -/
def oddOutLitP6N21 : ℕ := precomputed% 10816 0x87bdc4bc74853eb8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP6) (slot (80 * 1260) 43 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `6`, even sector. -/
def evenOutLitP6N21 : ℕ := precomputed% 6400 0x2c8493640013977c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP6) (slot (80 * 1257) 43 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N21 : oddOut 6 21 = oddOutLitP6N21 ∧
    evenOut 6 21 = evenOutLitP6N21 := by
  have h0 := oddGramNodesP6_spec 42
  have h1 := oddGramNodesP6_spec 43
  have h2 := evenGramNodesP6_spec 42
  have h3 := evenGramNodesP6_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N21 : slot 128 (25 * (25 + 1)) (oddOut 6 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 21) = 1 := by
  rw [gramOutP6N21.1, gramOutP6N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `6`, odd sector. -/
def oddOutLitP6N22 : ℕ := precomputed% 10816 0x841bac4d9de39c4b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP6) (slot (80 * 1260) 45 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `6`, even sector. -/
def evenOutLitP6N22 : ℕ := precomputed% 6400 0x0e27bcc9658c5f94
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP6) (slot (80 * 1257) 45 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N22 : oddOut 6 22 = oddOutLitP6N22 ∧
    evenOut 6 22 = evenOutLitP6N22 := by
  have h0 := oddGramNodesP6_spec 44
  have h1 := oddGramNodesP6_spec 45
  have h2 := evenGramNodesP6_spec 44
  have h3 := evenGramNodesP6_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N22 : slot 128 (25 * (25 + 1)) (oddOut 6 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 22) = 1 := by
  rw [gramOutP6N22.1, gramOutP6N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `6`, odd sector. -/
def oddOutLitP6N23 : ℕ := precomputed% 10816 0x2580a5a4b9dd2bf2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 6 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP6) (slot (80 * 1260) 47 oddGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `6`, even sector. -/
def evenOutLitP6N23 : ℕ := precomputed% 6400 0x7cec60608ca67558
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 6 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP6) (slot (80 * 1257) 47 evenGramNodesP6)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `6` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 6 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP6N23 : oddOut 6 23 = oddOutLitP6N23 ∧
    evenOut 6 23 = evenOutLitP6N23 := by
  have h0 := oddGramNodesP6_spec 46
  have h1 := oddGramNodesP6_spec 47
  have h2 := evenGramNodesP6_spec 46
  have h3 := evenGramNodesP6_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `6`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP6N23 : slot 128 (25 * (25 + 1)) (oddOut 6 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 6 23) = 1 := by
  rw [gramOutP6N23.1, gramOutP6N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `6`, odd sector, plus the
bias. -/
def oddSumLitP6B5 : ℕ := precomputed% 20800 0x8694ce93a13ac114
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 20 : ℤ) * pairsWide 650 oddOutLitP6N20)
      ((gramNodeWeight 6 21 : ℤ) * pairsWide 650 oddOutLitP6N21))
      ((gramNodeWeight 6 22 : ℤ) * pairsWide 650 oddOutLitP6N22))
      ((gramNodeWeight 6 23 : ℤ) * pairsWide 650 oddOutLitP6N23))
    (zBias 256 650)))

/-- On panel `6`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP6B5 : (oddSumLitP6B5 : ℤ) =
    (gramNodeWeight 6 20 : ℤ) * pairsWide 650 (oddOut 6 20) +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 650 (oddOut 6 21) +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 650 (oddOut 6 22) +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 650 (oddOut 6 23) + zBias 256 650 := by
  rw [gramOutP6N20.1, gramOutP6N21.1, gramOutP6N22.1, gramOutP6N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `6`, even sector, plus the
bias. -/
def evenSumLitP6B5 : ℕ := precomputed% 12160 0x6bc29270ad8fdcf9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 6 20 : ℤ) * pairsWide 380 evenOutLitP6N20)
      ((gramNodeWeight 6 21 : ℤ) * pairsWide 380 evenOutLitP6N21))
      ((gramNodeWeight 6 22 : ℤ) * pairsWide 380 evenOutLitP6N22))
      ((gramNodeWeight 6 23 : ℤ) * pairsWide 380 evenOutLitP6N23))
    (zBias 256 380)))

/-- On panel `6`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP6B5 : (evenSumLitP6B5 : ℤ) =
    (gramNodeWeight 6 20 : ℤ) * pairsWide 380 (evenOut 6 20) +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 380 (evenOut 6 21) +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 380 (evenOut 6 22) +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 380 (evenOut 6 23) + zBias 256 380 := by
  rw [gramOutP6N20.2, gramOutP6N21.2, gramOutP6N22.2, gramOutP6N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
