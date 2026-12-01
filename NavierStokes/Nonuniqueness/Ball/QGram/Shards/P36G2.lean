/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `36`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `36`, odd sector. -/
def oddOutLitP36N16 : ℕ := precomputed% 10816 0xceedbe0236d86091
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP36) (slot (80 * 1260) 33 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `36`, even sector. -/
def evenOutLitP36N16 : ℕ := precomputed% 6400 0x41e7f3c8963ad946
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP36) (slot (80 * 1257) 33 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N16 : oddOut 36 16 = oddOutLitP36N16 ∧
    evenOut 36 16 = evenOutLitP36N16 := by
  have h0 := oddGramNodesP36_spec 32
  have h1 := oddGramNodesP36_spec 33
  have h2 := evenGramNodesP36_spec 32
  have h3 := evenGramNodesP36_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N16 : slot 128 (25 * (25 + 1)) (oddOut 36 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 16) = 1 := by
  rw [gramOutP36N16.1, gramOutP36N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `36`, odd sector. -/
def oddOutLitP36N17 : ℕ := precomputed% 10816 0x59124ca693a78d5f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP36) (slot (80 * 1260) 35 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `36`, even sector. -/
def evenOutLitP36N17 : ℕ := precomputed% 6400 0xb7b5120720091243
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP36) (slot (80 * 1257) 35 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N17 : oddOut 36 17 = oddOutLitP36N17 ∧
    evenOut 36 17 = evenOutLitP36N17 := by
  have h0 := oddGramNodesP36_spec 34
  have h1 := oddGramNodesP36_spec 35
  have h2 := evenGramNodesP36_spec 34
  have h3 := evenGramNodesP36_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N17 : slot 128 (25 * (25 + 1)) (oddOut 36 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 17) = 1 := by
  rw [gramOutP36N17.1, gramOutP36N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `36`, odd sector. -/
def oddOutLitP36N18 : ℕ := precomputed% 10816 0x101434055ba1a084
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP36) (slot (80 * 1260) 37 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `36`, even sector. -/
def evenOutLitP36N18 : ℕ := precomputed% 6400 0x7063747bdb3f654a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP36) (slot (80 * 1257) 37 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N18 : oddOut 36 18 = oddOutLitP36N18 ∧
    evenOut 36 18 = evenOutLitP36N18 := by
  have h0 := oddGramNodesP36_spec 36
  have h1 := oddGramNodesP36_spec 37
  have h2 := evenGramNodesP36_spec 36
  have h3 := evenGramNodesP36_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N18 : slot 128 (25 * (25 + 1)) (oddOut 36 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 18) = 1 := by
  rw [gramOutP36N18.1, gramOutP36N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `36`, odd sector. -/
def oddOutLitP36N19 : ℕ := precomputed% 10816 0xffd541c8fb858eb6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP36) (slot (80 * 1260) 39 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `36`, even sector. -/
def evenOutLitP36N19 : ℕ := precomputed% 6400 0x72b082add7e17d9f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP36) (slot (80 * 1257) 39 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N19 : oddOut 36 19 = oddOutLitP36N19 ∧
    evenOut 36 19 = evenOutLitP36N19 := by
  have h0 := oddGramNodesP36_spec 38
  have h1 := oddGramNodesP36_spec 39
  have h2 := evenGramNodesP36_spec 38
  have h3 := evenGramNodesP36_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N19 : slot 128 (25 * (25 + 1)) (oddOut 36 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 19) = 1 := by
  rw [gramOutP36N19.1, gramOutP36N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B4 : ℕ := precomputed% 20800 0x8ddd2c44ec3a6a0b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 16 : ℤ) * pairsWide 650 oddOutLitP36N16)
      ((gramNodeWeight 36 17 : ℤ) * pairsWide 650 oddOutLitP36N17))
      ((gramNodeWeight 36 18 : ℤ) * pairsWide 650 oddOutLitP36N18))
      ((gramNodeWeight 36 19 : ℤ) * pairsWide 650 oddOutLitP36N19))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B4 : (oddSumLitP36B4 : ℤ) =
    (gramNodeWeight 36 16 : ℤ) * pairsWide 650 (oddOut 36 16) +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 650 (oddOut 36 17) +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 650 (oddOut 36 18) +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 650 (oddOut 36 19) + zBias 256 650 := by
  rw [gramOutP36N16.1, gramOutP36N17.1, gramOutP36N18.1, gramOutP36N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B4 : ℕ := precomputed% 12160 0x6acbecba08d1bda2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 16 : ℤ) * pairsWide 380 evenOutLitP36N16)
      ((gramNodeWeight 36 17 : ℤ) * pairsWide 380 evenOutLitP36N17))
      ((gramNodeWeight 36 18 : ℤ) * pairsWide 380 evenOutLitP36N18))
      ((gramNodeWeight 36 19 : ℤ) * pairsWide 380 evenOutLitP36N19))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B4 : (evenSumLitP36B4 : ℤ) =
    (gramNodeWeight 36 16 : ℤ) * pairsWide 380 (evenOut 36 16) +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 380 (evenOut 36 17) +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 380 (evenOut 36 18) +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 380 (evenOut 36 19) + zBias 256 380 := by
  rw [gramOutP36N16.2, gramOutP36N17.2, gramOutP36N18.2, gramOutP36N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `36`, odd sector. -/
def oddOutLitP36N20 : ℕ := precomputed% 10816 0xcf2ca9706428a98b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP36) (slot (80 * 1260) 41 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `36`, even sector. -/
def evenOutLitP36N20 : ℕ := precomputed% 6400 0x80d8c999154c412f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP36) (slot (80 * 1257) 41 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N20 : oddOut 36 20 = oddOutLitP36N20 ∧
    evenOut 36 20 = evenOutLitP36N20 := by
  have h0 := oddGramNodesP36_spec 40
  have h1 := oddGramNodesP36_spec 41
  have h2 := evenGramNodesP36_spec 40
  have h3 := evenGramNodesP36_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N20 : slot 128 (25 * (25 + 1)) (oddOut 36 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 20) = 1 := by
  rw [gramOutP36N20.1, gramOutP36N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `36`, odd sector. -/
def oddOutLitP36N21 : ℕ := precomputed% 10816 0x0373d2e4f611e0a0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP36) (slot (80 * 1260) 43 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `36`, even sector. -/
def evenOutLitP36N21 : ℕ := precomputed% 6400 0x932bfd85bce3b10e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP36) (slot (80 * 1257) 43 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N21 : oddOut 36 21 = oddOutLitP36N21 ∧
    evenOut 36 21 = evenOutLitP36N21 := by
  have h0 := oddGramNodesP36_spec 42
  have h1 := oddGramNodesP36_spec 43
  have h2 := evenGramNodesP36_spec 42
  have h3 := evenGramNodesP36_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N21 : slot 128 (25 * (25 + 1)) (oddOut 36 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 21) = 1 := by
  rw [gramOutP36N21.1, gramOutP36N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `36`, odd sector. -/
def oddOutLitP36N22 : ℕ := precomputed% 10816 0x22d0c07315eb3506
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP36) (slot (80 * 1260) 45 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `36`, even sector. -/
def evenOutLitP36N22 : ℕ := precomputed% 6400 0x32e90313848000ee
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP36) (slot (80 * 1257) 45 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N22 : oddOut 36 22 = oddOutLitP36N22 ∧
    evenOut 36 22 = evenOutLitP36N22 := by
  have h0 := oddGramNodesP36_spec 44
  have h1 := oddGramNodesP36_spec 45
  have h2 := evenGramNodesP36_spec 44
  have h3 := evenGramNodesP36_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N22 : slot 128 (25 * (25 + 1)) (oddOut 36 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 22) = 1 := by
  rw [gramOutP36N22.1, gramOutP36N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `36`, odd sector. -/
def oddOutLitP36N23 : ℕ := precomputed% 10816 0x5ec7480dadb8b700
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 36 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP36) (slot (80 * 1260) 47 oddGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `36`, even sector. -/
def evenOutLitP36N23 : ℕ := precomputed% 6400 0x69a63ddeffbcf2c1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 36 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP36) (slot (80 * 1257) 47 evenGramNodesP36)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `36` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 36 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP36N23 : oddOut 36 23 = oddOutLitP36N23 ∧
    evenOut 36 23 = evenOutLitP36N23 := by
  have h0 := oddGramNodesP36_spec 46
  have h1 := oddGramNodesP36_spec 47
  have h2 := evenGramNodesP36_spec 46
  have h3 := evenGramNodesP36_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `36`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP36N23 : slot 128 (25 * (25 + 1)) (oddOut 36 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 36 23) = 1 := by
  rw [gramOutP36N23.1, gramOutP36N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `36`, odd sector, plus the
bias. -/
def oddSumLitP36B5 : ℕ := precomputed% 20800 0x610a8a37a0b9fe60
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 20 : ℤ) * pairsWide 650 oddOutLitP36N20)
      ((gramNodeWeight 36 21 : ℤ) * pairsWide 650 oddOutLitP36N21))
      ((gramNodeWeight 36 22 : ℤ) * pairsWide 650 oddOutLitP36N22))
      ((gramNodeWeight 36 23 : ℤ) * pairsWide 650 oddOutLitP36N23))
    (zBias 256 650)))

/-- On panel `36`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP36B5 : (oddSumLitP36B5 : ℤ) =
    (gramNodeWeight 36 20 : ℤ) * pairsWide 650 (oddOut 36 20) +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 650 (oddOut 36 21) +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 650 (oddOut 36 22) +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 650 (oddOut 36 23) + zBias 256 650 := by
  rw [gramOutP36N20.1, gramOutP36N21.1, gramOutP36N22.1, gramOutP36N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `36`, even sector, plus the
bias. -/
def evenSumLitP36B5 : ℕ := precomputed% 12160 0x35ae068b21c4ab5b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 36 20 : ℤ) * pairsWide 380 evenOutLitP36N20)
      ((gramNodeWeight 36 21 : ℤ) * pairsWide 380 evenOutLitP36N21))
      ((gramNodeWeight 36 22 : ℤ) * pairsWide 380 evenOutLitP36N22))
      ((gramNodeWeight 36 23 : ℤ) * pairsWide 380 evenOutLitP36N23))
    (zBias 256 380)))

/-- On panel `36`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP36B5 : (evenSumLitP36B5 : ℤ) =
    (gramNodeWeight 36 20 : ℤ) * pairsWide 380 (evenOut 36 20) +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 380 (evenOut 36 21) +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 380 (evenOut 36 22) +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 380 (evenOut 36 23) + zBias 256 380 := by
  rw [gramOutP36N20.2, gramOutP36N21.2, gramOutP36N22.2, gramOutP36N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
