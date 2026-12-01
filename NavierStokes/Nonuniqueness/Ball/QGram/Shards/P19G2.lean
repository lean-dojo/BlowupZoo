/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `19`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `19`, odd sector. -/
def oddOutLitP19N16 : ℕ := precomputed% 10816 0x5150737cb45f7c78
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP19) (slot (80 * 1260) 33 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `19`, even sector. -/
def evenOutLitP19N16 : ℕ := precomputed% 6400 0x76db462ba2cb9593
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP19) (slot (80 * 1257) 33 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N16 : oddOut 19 16 = oddOutLitP19N16 ∧
    evenOut 19 16 = evenOutLitP19N16 := by
  have h0 := oddGramNodesP19_spec 32
  have h1 := oddGramNodesP19_spec 33
  have h2 := evenGramNodesP19_spec 32
  have h3 := evenGramNodesP19_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N16 : slot 128 (25 * (25 + 1)) (oddOut 19 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 16) = 1 := by
  rw [gramOutP19N16.1, gramOutP19N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `19`, odd sector. -/
def oddOutLitP19N17 : ℕ := precomputed% 10816 0xdeb1c19760518703
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP19) (slot (80 * 1260) 35 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `19`, even sector. -/
def evenOutLitP19N17 : ℕ := precomputed% 6400 0x94cb0be38ca2b85e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP19) (slot (80 * 1257) 35 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N17 : oddOut 19 17 = oddOutLitP19N17 ∧
    evenOut 19 17 = evenOutLitP19N17 := by
  have h0 := oddGramNodesP19_spec 34
  have h1 := oddGramNodesP19_spec 35
  have h2 := evenGramNodesP19_spec 34
  have h3 := evenGramNodesP19_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N17 : slot 128 (25 * (25 + 1)) (oddOut 19 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 17) = 1 := by
  rw [gramOutP19N17.1, gramOutP19N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `19`, odd sector. -/
def oddOutLitP19N18 : ℕ := precomputed% 10816 0x03202fc441db57f8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP19) (slot (80 * 1260) 37 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `19`, even sector. -/
def evenOutLitP19N18 : ℕ := precomputed% 6400 0xaa51523a39c946c8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP19) (slot (80 * 1257) 37 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N18 : oddOut 19 18 = oddOutLitP19N18 ∧
    evenOut 19 18 = evenOutLitP19N18 := by
  have h0 := oddGramNodesP19_spec 36
  have h1 := oddGramNodesP19_spec 37
  have h2 := evenGramNodesP19_spec 36
  have h3 := evenGramNodesP19_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N18 : slot 128 (25 * (25 + 1)) (oddOut 19 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 18) = 1 := by
  rw [gramOutP19N18.1, gramOutP19N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `19`, odd sector. -/
def oddOutLitP19N19 : ℕ := precomputed% 10816 0x6a4670af347c047d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP19) (slot (80 * 1260) 39 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `19`, even sector. -/
def evenOutLitP19N19 : ℕ := precomputed% 6400 0x1fef69be7cc64621
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP19) (slot (80 * 1257) 39 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N19 : oddOut 19 19 = oddOutLitP19N19 ∧
    evenOut 19 19 = evenOutLitP19N19 := by
  have h0 := oddGramNodesP19_spec 38
  have h1 := oddGramNodesP19_spec 39
  have h2 := evenGramNodesP19_spec 38
  have h3 := evenGramNodesP19_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N19 : slot 128 (25 * (25 + 1)) (oddOut 19 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 19) = 1 := by
  rw [gramOutP19N19.1, gramOutP19N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B4 : ℕ := precomputed% 20800 0x3ca6fcec4ba02c22
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 16 : ℤ) * pairsWide 650 oddOutLitP19N16)
      ((gramNodeWeight 19 17 : ℤ) * pairsWide 650 oddOutLitP19N17))
      ((gramNodeWeight 19 18 : ℤ) * pairsWide 650 oddOutLitP19N18))
      ((gramNodeWeight 19 19 : ℤ) * pairsWide 650 oddOutLitP19N19))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B4 : (oddSumLitP19B4 : ℤ) =
    (gramNodeWeight 19 16 : ℤ) * pairsWide 650 (oddOut 19 16) +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 650 (oddOut 19 17) +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 650 (oddOut 19 18) +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 650 (oddOut 19 19) + zBias 256 650 := by
  rw [gramOutP19N16.1, gramOutP19N17.1, gramOutP19N18.1, gramOutP19N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B4 : ℕ := precomputed% 12160 0xec17d49eb7e0a759
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 16 : ℤ) * pairsWide 380 evenOutLitP19N16)
      ((gramNodeWeight 19 17 : ℤ) * pairsWide 380 evenOutLitP19N17))
      ((gramNodeWeight 19 18 : ℤ) * pairsWide 380 evenOutLitP19N18))
      ((gramNodeWeight 19 19 : ℤ) * pairsWide 380 evenOutLitP19N19))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B4 : (evenSumLitP19B4 : ℤ) =
    (gramNodeWeight 19 16 : ℤ) * pairsWide 380 (evenOut 19 16) +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 380 (evenOut 19 17) +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 380 (evenOut 19 18) +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 380 (evenOut 19 19) + zBias 256 380 := by
  rw [gramOutP19N16.2, gramOutP19N17.2, gramOutP19N18.2, gramOutP19N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `19`, odd sector. -/
def oddOutLitP19N20 : ℕ := precomputed% 10816 0x79555e7726d036d9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP19) (slot (80 * 1260) 41 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `19`, even sector. -/
def evenOutLitP19N20 : ℕ := precomputed% 6400 0x8619e10976cd7d82
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP19) (slot (80 * 1257) 41 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N20 : oddOut 19 20 = oddOutLitP19N20 ∧
    evenOut 19 20 = evenOutLitP19N20 := by
  have h0 := oddGramNodesP19_spec 40
  have h1 := oddGramNodesP19_spec 41
  have h2 := evenGramNodesP19_spec 40
  have h3 := evenGramNodesP19_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N20 : slot 128 (25 * (25 + 1)) (oddOut 19 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 20) = 1 := by
  rw [gramOutP19N20.1, gramOutP19N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `19`, odd sector. -/
def oddOutLitP19N21 : ℕ := precomputed% 10816 0x10c0461cfefba7f2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP19) (slot (80 * 1260) 43 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `19`, even sector. -/
def evenOutLitP19N21 : ℕ := precomputed% 6400 0xe48065e628a57050
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP19) (slot (80 * 1257) 43 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N21 : oddOut 19 21 = oddOutLitP19N21 ∧
    evenOut 19 21 = evenOutLitP19N21 := by
  have h0 := oddGramNodesP19_spec 42
  have h1 := oddGramNodesP19_spec 43
  have h2 := evenGramNodesP19_spec 42
  have h3 := evenGramNodesP19_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N21 : slot 128 (25 * (25 + 1)) (oddOut 19 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 21) = 1 := by
  rw [gramOutP19N21.1, gramOutP19N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `19`, odd sector. -/
def oddOutLitP19N22 : ℕ := precomputed% 10816 0xd6d207b4743a123e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP19) (slot (80 * 1260) 45 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `19`, even sector. -/
def evenOutLitP19N22 : ℕ := precomputed% 6400 0xe74bef04412fafb7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP19) (slot (80 * 1257) 45 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N22 : oddOut 19 22 = oddOutLitP19N22 ∧
    evenOut 19 22 = evenOutLitP19N22 := by
  have h0 := oddGramNodesP19_spec 44
  have h1 := oddGramNodesP19_spec 45
  have h2 := evenGramNodesP19_spec 44
  have h3 := evenGramNodesP19_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N22 : slot 128 (25 * (25 + 1)) (oddOut 19 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 22) = 1 := by
  rw [gramOutP19N22.1, gramOutP19N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `19`, odd sector. -/
def oddOutLitP19N23 : ℕ := precomputed% 10816 0x02abd89919d64e3a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP19) (slot (80 * 1260) 47 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `19`, even sector. -/
def evenOutLitP19N23 : ℕ := precomputed% 6400 0xf65d8defc83672d9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP19) (slot (80 * 1257) 47 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N23 : oddOut 19 23 = oddOutLitP19N23 ∧
    evenOut 19 23 = evenOutLitP19N23 := by
  have h0 := oddGramNodesP19_spec 46
  have h1 := oddGramNodesP19_spec 47
  have h2 := evenGramNodesP19_spec 46
  have h3 := evenGramNodesP19_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N23 : slot 128 (25 * (25 + 1)) (oddOut 19 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 23) = 1 := by
  rw [gramOutP19N23.1, gramOutP19N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B5 : ℕ := precomputed% 20800 0x7b2d45777d5ccbce
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 20 : ℤ) * pairsWide 650 oddOutLitP19N20)
      ((gramNodeWeight 19 21 : ℤ) * pairsWide 650 oddOutLitP19N21))
      ((gramNodeWeight 19 22 : ℤ) * pairsWide 650 oddOutLitP19N22))
      ((gramNodeWeight 19 23 : ℤ) * pairsWide 650 oddOutLitP19N23))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B5 : (oddSumLitP19B5 : ℤ) =
    (gramNodeWeight 19 20 : ℤ) * pairsWide 650 (oddOut 19 20) +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 650 (oddOut 19 21) +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 650 (oddOut 19 22) +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 650 (oddOut 19 23) + zBias 256 650 := by
  rw [gramOutP19N20.1, gramOutP19N21.1, gramOutP19N22.1, gramOutP19N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B5 : ℕ := precomputed% 12160 0x59f1fde307623653
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 20 : ℤ) * pairsWide 380 evenOutLitP19N20)
      ((gramNodeWeight 19 21 : ℤ) * pairsWide 380 evenOutLitP19N21))
      ((gramNodeWeight 19 22 : ℤ) * pairsWide 380 evenOutLitP19N22))
      ((gramNodeWeight 19 23 : ℤ) * pairsWide 380 evenOutLitP19N23))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B5 : (evenSumLitP19B5 : ℤ) =
    (gramNodeWeight 19 20 : ℤ) * pairsWide 380 (evenOut 19 20) +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 380 (evenOut 19 21) +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 380 (evenOut 19 22) +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 380 (evenOut 19 23) + zBias 256 380 := by
  rw [gramOutP19N20.2, gramOutP19N21.2, gramOutP19N22.2, gramOutP19N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
