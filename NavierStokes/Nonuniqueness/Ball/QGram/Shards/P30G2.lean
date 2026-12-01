/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `30`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `30`, odd sector. -/
def oddOutLitP30N16 : ℕ := precomputed% 10816 0x1151d3abb5821bb7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP30) (slot (80 * 1260) 33 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `30`, even sector. -/
def evenOutLitP30N16 : ℕ := precomputed% 6400 0x2cd3fadf5e654817
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP30) (slot (80 * 1257) 33 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N16 : oddOut 30 16 = oddOutLitP30N16 ∧
    evenOut 30 16 = evenOutLitP30N16 := by
  have h0 := oddGramNodesP30_spec 32
  have h1 := oddGramNodesP30_spec 33
  have h2 := evenGramNodesP30_spec 32
  have h3 := evenGramNodesP30_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N16 : slot 128 (25 * (25 + 1)) (oddOut 30 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 16) = 1 := by
  rw [gramOutP30N16.1, gramOutP30N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `30`, odd sector. -/
def oddOutLitP30N17 : ℕ := precomputed% 10816 0x9e5c66afc391f987
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP30) (slot (80 * 1260) 35 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `30`, even sector. -/
def evenOutLitP30N17 : ℕ := precomputed% 6400 0xda2db284a395e9da
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP30) (slot (80 * 1257) 35 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N17 : oddOut 30 17 = oddOutLitP30N17 ∧
    evenOut 30 17 = evenOutLitP30N17 := by
  have h0 := oddGramNodesP30_spec 34
  have h1 := oddGramNodesP30_spec 35
  have h2 := evenGramNodesP30_spec 34
  have h3 := evenGramNodesP30_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N17 : slot 128 (25 * (25 + 1)) (oddOut 30 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 17) = 1 := by
  rw [gramOutP30N17.1, gramOutP30N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `30`, odd sector. -/
def oddOutLitP30N18 : ℕ := precomputed% 10816 0x98373768d2f53472
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP30) (slot (80 * 1260) 37 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `30`, even sector. -/
def evenOutLitP30N18 : ℕ := precomputed% 6400 0x44ac3d6199c1268f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP30) (slot (80 * 1257) 37 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N18 : oddOut 30 18 = oddOutLitP30N18 ∧
    evenOut 30 18 = evenOutLitP30N18 := by
  have h0 := oddGramNodesP30_spec 36
  have h1 := oddGramNodesP30_spec 37
  have h2 := evenGramNodesP30_spec 36
  have h3 := evenGramNodesP30_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N18 : slot 128 (25 * (25 + 1)) (oddOut 30 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 18) = 1 := by
  rw [gramOutP30N18.1, gramOutP30N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `30`, odd sector. -/
def oddOutLitP30N19 : ℕ := precomputed% 10816 0xba9dfbf3ec6daf90
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP30) (slot (80 * 1260) 39 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `30`, even sector. -/
def evenOutLitP30N19 : ℕ := precomputed% 6400 0xc18aa4fd8f48a469
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP30) (slot (80 * 1257) 39 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N19 : oddOut 30 19 = oddOutLitP30N19 ∧
    evenOut 30 19 = evenOutLitP30N19 := by
  have h0 := oddGramNodesP30_spec 38
  have h1 := oddGramNodesP30_spec 39
  have h2 := evenGramNodesP30_spec 38
  have h3 := evenGramNodesP30_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N19 : slot 128 (25 * (25 + 1)) (oddOut 30 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 19) = 1 := by
  rw [gramOutP30N19.1, gramOutP30N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B4 : ℕ := precomputed% 20800 0xa25b81e45e1d22a4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 16 : ℤ) * pairsWide 650 oddOutLitP30N16)
      ((gramNodeWeight 30 17 : ℤ) * pairsWide 650 oddOutLitP30N17))
      ((gramNodeWeight 30 18 : ℤ) * pairsWide 650 oddOutLitP30N18))
      ((gramNodeWeight 30 19 : ℤ) * pairsWide 650 oddOutLitP30N19))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B4 : (oddSumLitP30B4 : ℤ) =
    (gramNodeWeight 30 16 : ℤ) * pairsWide 650 (oddOut 30 16) +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 650 (oddOut 30 17) +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 650 (oddOut 30 18) +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 650 (oddOut 30 19) + zBias 256 650 := by
  rw [gramOutP30N16.1, gramOutP30N17.1, gramOutP30N18.1, gramOutP30N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B4 : ℕ := precomputed% 12160 0x8f8b49830c089377
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 16 : ℤ) * pairsWide 380 evenOutLitP30N16)
      ((gramNodeWeight 30 17 : ℤ) * pairsWide 380 evenOutLitP30N17))
      ((gramNodeWeight 30 18 : ℤ) * pairsWide 380 evenOutLitP30N18))
      ((gramNodeWeight 30 19 : ℤ) * pairsWide 380 evenOutLitP30N19))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B4 : (evenSumLitP30B4 : ℤ) =
    (gramNodeWeight 30 16 : ℤ) * pairsWide 380 (evenOut 30 16) +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 380 (evenOut 30 17) +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 380 (evenOut 30 18) +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 380 (evenOut 30 19) + zBias 256 380 := by
  rw [gramOutP30N16.2, gramOutP30N17.2, gramOutP30N18.2, gramOutP30N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `30`, odd sector. -/
def oddOutLitP30N20 : ℕ := precomputed% 10816 0xf968b9dcd2aa7a07
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP30) (slot (80 * 1260) 41 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `30`, even sector. -/
def evenOutLitP30N20 : ℕ := precomputed% 6400 0x820813ddb0f5ed15
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP30) (slot (80 * 1257) 41 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N20 : oddOut 30 20 = oddOutLitP30N20 ∧
    evenOut 30 20 = evenOutLitP30N20 := by
  have h0 := oddGramNodesP30_spec 40
  have h1 := oddGramNodesP30_spec 41
  have h2 := evenGramNodesP30_spec 40
  have h3 := evenGramNodesP30_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N20 : slot 128 (25 * (25 + 1)) (oddOut 30 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 20) = 1 := by
  rw [gramOutP30N20.1, gramOutP30N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `30`, odd sector. -/
def oddOutLitP30N21 : ℕ := precomputed% 10816 0x12ea931626c7faa9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP30) (slot (80 * 1260) 43 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `30`, even sector. -/
def evenOutLitP30N21 : ℕ := precomputed% 6400 0x43e29125fa33c4a7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP30) (slot (80 * 1257) 43 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N21 : oddOut 30 21 = oddOutLitP30N21 ∧
    evenOut 30 21 = evenOutLitP30N21 := by
  have h0 := oddGramNodesP30_spec 42
  have h1 := oddGramNodesP30_spec 43
  have h2 := evenGramNodesP30_spec 42
  have h3 := evenGramNodesP30_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N21 : slot 128 (25 * (25 + 1)) (oddOut 30 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 21) = 1 := by
  rw [gramOutP30N21.1, gramOutP30N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `30`, odd sector. -/
def oddOutLitP30N22 : ℕ := precomputed% 10816 0x1eb989b290012368
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP30) (slot (80 * 1260) 45 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `30`, even sector. -/
def evenOutLitP30N22 : ℕ := precomputed% 6400 0x6417cb593b93f1c1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP30) (slot (80 * 1257) 45 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N22 : oddOut 30 22 = oddOutLitP30N22 ∧
    evenOut 30 22 = evenOutLitP30N22 := by
  have h0 := oddGramNodesP30_spec 44
  have h1 := oddGramNodesP30_spec 45
  have h2 := evenGramNodesP30_spec 44
  have h3 := evenGramNodesP30_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N22 : slot 128 (25 * (25 + 1)) (oddOut 30 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 22) = 1 := by
  rw [gramOutP30N22.1, gramOutP30N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `30`, odd sector. -/
def oddOutLitP30N23 : ℕ := precomputed% 10816 0x510224bec1108778
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 30 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP30) (slot (80 * 1260) 47 oddGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `30`, even sector. -/
def evenOutLitP30N23 : ℕ := precomputed% 6400 0xc5d5782a6a7f5750
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 30 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP30) (slot (80 * 1257) 47 evenGramNodesP30)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `30` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 30 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP30N23 : oddOut 30 23 = oddOutLitP30N23 ∧
    evenOut 30 23 = evenOutLitP30N23 := by
  have h0 := oddGramNodesP30_spec 46
  have h1 := oddGramNodesP30_spec 47
  have h2 := evenGramNodesP30_spec 46
  have h3 := evenGramNodesP30_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `30`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP30N23 : slot 128 (25 * (25 + 1)) (oddOut 30 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 30 23) = 1 := by
  rw [gramOutP30N23.1, gramOutP30N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `30`, odd sector, plus the
bias. -/
def oddSumLitP30B5 : ℕ := precomputed% 20800 0x8f5a8cf9717d5557
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 20 : ℤ) * pairsWide 650 oddOutLitP30N20)
      ((gramNodeWeight 30 21 : ℤ) * pairsWide 650 oddOutLitP30N21))
      ((gramNodeWeight 30 22 : ℤ) * pairsWide 650 oddOutLitP30N22))
      ((gramNodeWeight 30 23 : ℤ) * pairsWide 650 oddOutLitP30N23))
    (zBias 256 650)))

/-- On panel `30`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP30B5 : (oddSumLitP30B5 : ℤ) =
    (gramNodeWeight 30 20 : ℤ) * pairsWide 650 (oddOut 30 20) +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 650 (oddOut 30 21) +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 650 (oddOut 30 22) +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 650 (oddOut 30 23) + zBias 256 650 := by
  rw [gramOutP30N20.1, gramOutP30N21.1, gramOutP30N22.1, gramOutP30N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `30`, even sector, plus the
bias. -/
def evenSumLitP30B5 : ℕ := precomputed% 12160 0x975cd7a5f0412c1d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 30 20 : ℤ) * pairsWide 380 evenOutLitP30N20)
      ((gramNodeWeight 30 21 : ℤ) * pairsWide 380 evenOutLitP30N21))
      ((gramNodeWeight 30 22 : ℤ) * pairsWide 380 evenOutLitP30N22))
      ((gramNodeWeight 30 23 : ℤ) * pairsWide 380 evenOutLitP30N23))
    (zBias 256 380)))

/-- On panel `30`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP30B5 : (evenSumLitP30B5 : ℤ) =
    (gramNodeWeight 30 20 : ℤ) * pairsWide 380 (evenOut 30 20) +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 380 (evenOut 30 21) +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 380 (evenOut 30 22) +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 380 (evenOut 30 23) + zBias 256 380 := by
  rw [gramOutP30N20.2, gramOutP30N21.2, gramOutP30N22.2, gramOutP30N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
