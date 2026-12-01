/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `3`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `3`, odd sector. -/
def oddOutLitP3N16 : ℕ := precomputed% 10816 0x35a16c00039ca2f1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP3) (slot (80 * 1260) 33 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `3`, even sector. -/
def evenOutLitP3N16 : ℕ := precomputed% 6400 0x53b98c1f1d080996
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP3) (slot (80 * 1257) 33 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N16 : oddOut 3 16 = oddOutLitP3N16 ∧
    evenOut 3 16 = evenOutLitP3N16 := by
  have h0 := oddGramNodesP3_spec 32
  have h1 := oddGramNodesP3_spec 33
  have h2 := evenGramNodesP3_spec 32
  have h3 := evenGramNodesP3_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N16 : slot 128 (25 * (25 + 1)) (oddOut 3 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 16) = 1 := by
  rw [gramOutP3N16.1, gramOutP3N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `3`, odd sector. -/
def oddOutLitP3N17 : ℕ := precomputed% 10816 0x63cdd12674f3b560
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP3) (slot (80 * 1260) 35 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `3`, even sector. -/
def evenOutLitP3N17 : ℕ := precomputed% 6400 0x7c2045a003ec0853
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP3) (slot (80 * 1257) 35 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N17 : oddOut 3 17 = oddOutLitP3N17 ∧
    evenOut 3 17 = evenOutLitP3N17 := by
  have h0 := oddGramNodesP3_spec 34
  have h1 := oddGramNodesP3_spec 35
  have h2 := evenGramNodesP3_spec 34
  have h3 := evenGramNodesP3_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N17 : slot 128 (25 * (25 + 1)) (oddOut 3 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 17) = 1 := by
  rw [gramOutP3N17.1, gramOutP3N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `3`, odd sector. -/
def oddOutLitP3N18 : ℕ := precomputed% 10816 0xcfd86d6f9a43e664
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP3) (slot (80 * 1260) 37 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `3`, even sector. -/
def evenOutLitP3N18 : ℕ := precomputed% 6400 0xf4ba1eeb78357e98
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP3) (slot (80 * 1257) 37 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N18 : oddOut 3 18 = oddOutLitP3N18 ∧
    evenOut 3 18 = evenOutLitP3N18 := by
  have h0 := oddGramNodesP3_spec 36
  have h1 := oddGramNodesP3_spec 37
  have h2 := evenGramNodesP3_spec 36
  have h3 := evenGramNodesP3_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N18 : slot 128 (25 * (25 + 1)) (oddOut 3 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 18) = 1 := by
  rw [gramOutP3N18.1, gramOutP3N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `3`, odd sector. -/
def oddOutLitP3N19 : ℕ := precomputed% 10816 0x761683612332341a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP3) (slot (80 * 1260) 39 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `3`, even sector. -/
def evenOutLitP3N19 : ℕ := precomputed% 6400 0x70a08c4cfc3785e6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP3) (slot (80 * 1257) 39 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N19 : oddOut 3 19 = oddOutLitP3N19 ∧
    evenOut 3 19 = evenOutLitP3N19 := by
  have h0 := oddGramNodesP3_spec 38
  have h1 := oddGramNodesP3_spec 39
  have h2 := evenGramNodesP3_spec 38
  have h3 := evenGramNodesP3_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N19 : slot 128 (25 * (25 + 1)) (oddOut 3 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 19) = 1 := by
  rw [gramOutP3N19.1, gramOutP3N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `3`, odd sector, plus the
bias. -/
def oddSumLitP3B4 : ℕ := precomputed% 20800 0x2fadd8aa4b4b6a6a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 16 : ℤ) * pairsWide 650 oddOutLitP3N16)
      ((gramNodeWeight 3 17 : ℤ) * pairsWide 650 oddOutLitP3N17))
      ((gramNodeWeight 3 18 : ℤ) * pairsWide 650 oddOutLitP3N18))
      ((gramNodeWeight 3 19 : ℤ) * pairsWide 650 oddOutLitP3N19))
    (zBias 256 650)))

/-- On panel `3`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP3B4 : (oddSumLitP3B4 : ℤ) =
    (gramNodeWeight 3 16 : ℤ) * pairsWide 650 (oddOut 3 16) +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 650 (oddOut 3 17) +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 650 (oddOut 3 18) +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 650 (oddOut 3 19) + zBias 256 650 := by
  rw [gramOutP3N16.1, gramOutP3N17.1, gramOutP3N18.1, gramOutP3N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `3`, even sector, plus the
bias. -/
def evenSumLitP3B4 : ℕ := precomputed% 12160 0x5481de28a9614383
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 16 : ℤ) * pairsWide 380 evenOutLitP3N16)
      ((gramNodeWeight 3 17 : ℤ) * pairsWide 380 evenOutLitP3N17))
      ((gramNodeWeight 3 18 : ℤ) * pairsWide 380 evenOutLitP3N18))
      ((gramNodeWeight 3 19 : ℤ) * pairsWide 380 evenOutLitP3N19))
    (zBias 256 380)))

/-- On panel `3`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP3B4 : (evenSumLitP3B4 : ℤ) =
    (gramNodeWeight 3 16 : ℤ) * pairsWide 380 (evenOut 3 16) +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 380 (evenOut 3 17) +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 380 (evenOut 3 18) +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 380 (evenOut 3 19) + zBias 256 380 := by
  rw [gramOutP3N16.2, gramOutP3N17.2, gramOutP3N18.2, gramOutP3N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `3`, odd sector. -/
def oddOutLitP3N20 : ℕ := precomputed% 10816 0x2e7fd02b02c52439
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP3) (slot (80 * 1260) 41 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `3`, even sector. -/
def evenOutLitP3N20 : ℕ := precomputed% 6400 0x9f7bfb86c72f43fd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP3) (slot (80 * 1257) 41 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N20 : oddOut 3 20 = oddOutLitP3N20 ∧
    evenOut 3 20 = evenOutLitP3N20 := by
  have h0 := oddGramNodesP3_spec 40
  have h1 := oddGramNodesP3_spec 41
  have h2 := evenGramNodesP3_spec 40
  have h3 := evenGramNodesP3_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N20 : slot 128 (25 * (25 + 1)) (oddOut 3 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 20) = 1 := by
  rw [gramOutP3N20.1, gramOutP3N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `3`, odd sector. -/
def oddOutLitP3N21 : ℕ := precomputed% 10816 0xbdb0d5cbf7ee679e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP3) (slot (80 * 1260) 43 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `3`, even sector. -/
def evenOutLitP3N21 : ℕ := precomputed% 6400 0xd6195791fe4ec615
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP3) (slot (80 * 1257) 43 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N21 : oddOut 3 21 = oddOutLitP3N21 ∧
    evenOut 3 21 = evenOutLitP3N21 := by
  have h0 := oddGramNodesP3_spec 42
  have h1 := oddGramNodesP3_spec 43
  have h2 := evenGramNodesP3_spec 42
  have h3 := evenGramNodesP3_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N21 : slot 128 (25 * (25 + 1)) (oddOut 3 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 21) = 1 := by
  rw [gramOutP3N21.1, gramOutP3N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `3`, odd sector. -/
def oddOutLitP3N22 : ℕ := precomputed% 10816 0x82874db6b02465cc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP3) (slot (80 * 1260) 45 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `3`, even sector. -/
def evenOutLitP3N22 : ℕ := precomputed% 6400 0x2d043854114aee0b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP3) (slot (80 * 1257) 45 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N22 : oddOut 3 22 = oddOutLitP3N22 ∧
    evenOut 3 22 = evenOutLitP3N22 := by
  have h0 := oddGramNodesP3_spec 44
  have h1 := oddGramNodesP3_spec 45
  have h2 := evenGramNodesP3_spec 44
  have h3 := evenGramNodesP3_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N22 : slot 128 (25 * (25 + 1)) (oddOut 3 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 22) = 1 := by
  rw [gramOutP3N22.1, gramOutP3N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `3`, odd sector. -/
def oddOutLitP3N23 : ℕ := precomputed% 10816 0xe3bb0bbb1aba7fce
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 3 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP3) (slot (80 * 1260) 47 oddGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `3`, even sector. -/
def evenOutLitP3N23 : ℕ := precomputed% 6400 0xff61892d2e27fa4d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 3 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP3) (slot (80 * 1257) 47 evenGramNodesP3)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `3` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 3 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP3N23 : oddOut 3 23 = oddOutLitP3N23 ∧
    evenOut 3 23 = evenOutLitP3N23 := by
  have h0 := oddGramNodesP3_spec 46
  have h1 := oddGramNodesP3_spec 47
  have h2 := evenGramNodesP3_spec 46
  have h3 := evenGramNodesP3_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `3`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP3N23 : slot 128 (25 * (25 + 1)) (oddOut 3 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 3 23) = 1 := by
  rw [gramOutP3N23.1, gramOutP3N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `3`, odd sector, plus the
bias. -/
def oddSumLitP3B5 : ℕ := precomputed% 20800 0x10de081866bdd195
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 20 : ℤ) * pairsWide 650 oddOutLitP3N20)
      ((gramNodeWeight 3 21 : ℤ) * pairsWide 650 oddOutLitP3N21))
      ((gramNodeWeight 3 22 : ℤ) * pairsWide 650 oddOutLitP3N22))
      ((gramNodeWeight 3 23 : ℤ) * pairsWide 650 oddOutLitP3N23))
    (zBias 256 650)))

/-- On panel `3`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP3B5 : (oddSumLitP3B5 : ℤ) =
    (gramNodeWeight 3 20 : ℤ) * pairsWide 650 (oddOut 3 20) +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 650 (oddOut 3 21) +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 650 (oddOut 3 22) +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 650 (oddOut 3 23) + zBias 256 650 := by
  rw [gramOutP3N20.1, gramOutP3N21.1, gramOutP3N22.1, gramOutP3N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `3`, even sector, plus the
bias. -/
def evenSumLitP3B5 : ℕ := precomputed% 12160 0x47238170b5e00ab9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 3 20 : ℤ) * pairsWide 380 evenOutLitP3N20)
      ((gramNodeWeight 3 21 : ℤ) * pairsWide 380 evenOutLitP3N21))
      ((gramNodeWeight 3 22 : ℤ) * pairsWide 380 evenOutLitP3N22))
      ((gramNodeWeight 3 23 : ℤ) * pairsWide 380 evenOutLitP3N23))
    (zBias 256 380)))

/-- On panel `3`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP3B5 : (evenSumLitP3B5 : ℤ) =
    (gramNodeWeight 3 20 : ℤ) * pairsWide 380 (evenOut 3 20) +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 380 (evenOut 3 21) +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 380 (evenOut 3 22) +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 380 (evenOut 3 23) + zBias 256 380 := by
  rw [gramOutP3N20.2, gramOutP3N21.2, gramOutP3N22.2, gramOutP3N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
