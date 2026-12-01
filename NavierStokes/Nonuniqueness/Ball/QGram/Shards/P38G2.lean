/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `38`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `38`, odd sector. -/
def oddOutLitP38N16 : ℕ := precomputed% 10816 0xcbcc889726fe0561
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP38) (slot (80 * 1260) 33 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `38`, even sector. -/
def evenOutLitP38N16 : ℕ := precomputed% 6400 0x58ff57dfc7c1e00d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP38) (slot (80 * 1257) 33 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N16 : oddOut 38 16 = oddOutLitP38N16 ∧
    evenOut 38 16 = evenOutLitP38N16 := by
  have h0 := oddGramNodesP38_spec 32
  have h1 := oddGramNodesP38_spec 33
  have h2 := evenGramNodesP38_spec 32
  have h3 := evenGramNodesP38_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N16 : slot 128 (25 * (25 + 1)) (oddOut 38 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 16) = 1 := by
  rw [gramOutP38N16.1, gramOutP38N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `38`, odd sector. -/
def oddOutLitP38N17 : ℕ := precomputed% 10816 0x934f5431d7066175
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP38) (slot (80 * 1260) 35 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `38`, even sector. -/
def evenOutLitP38N17 : ℕ := precomputed% 6400 0x666fd434dcea622b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP38) (slot (80 * 1257) 35 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N17 : oddOut 38 17 = oddOutLitP38N17 ∧
    evenOut 38 17 = evenOutLitP38N17 := by
  have h0 := oddGramNodesP38_spec 34
  have h1 := oddGramNodesP38_spec 35
  have h2 := evenGramNodesP38_spec 34
  have h3 := evenGramNodesP38_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N17 : slot 128 (25 * (25 + 1)) (oddOut 38 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 17) = 1 := by
  rw [gramOutP38N17.1, gramOutP38N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `38`, odd sector. -/
def oddOutLitP38N18 : ℕ := precomputed% 10816 0xc5997785bd530f66
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP38) (slot (80 * 1260) 37 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `38`, even sector. -/
def evenOutLitP38N18 : ℕ := precomputed% 6400 0x6d045447d02136c2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP38) (slot (80 * 1257) 37 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N18 : oddOut 38 18 = oddOutLitP38N18 ∧
    evenOut 38 18 = evenOutLitP38N18 := by
  have h0 := oddGramNodesP38_spec 36
  have h1 := oddGramNodesP38_spec 37
  have h2 := evenGramNodesP38_spec 36
  have h3 := evenGramNodesP38_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N18 : slot 128 (25 * (25 + 1)) (oddOut 38 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 18) = 1 := by
  rw [gramOutP38N18.1, gramOutP38N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `38`, odd sector. -/
def oddOutLitP38N19 : ℕ := precomputed% 10816 0x18605c2630d8a2c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP38) (slot (80 * 1260) 39 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `38`, even sector. -/
def evenOutLitP38N19 : ℕ := precomputed% 6400 0x31f37c99968524eb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP38) (slot (80 * 1257) 39 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N19 : oddOut 38 19 = oddOutLitP38N19 ∧
    evenOut 38 19 = evenOutLitP38N19 := by
  have h0 := oddGramNodesP38_spec 38
  have h1 := oddGramNodesP38_spec 39
  have h2 := evenGramNodesP38_spec 38
  have h3 := evenGramNodesP38_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N19 : slot 128 (25 * (25 + 1)) (oddOut 38 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 19) = 1 := by
  rw [gramOutP38N19.1, gramOutP38N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B4 : ℕ := precomputed% 20800 0x44b5290200db6c50
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 16 : ℤ) * pairsWide 650 oddOutLitP38N16)
      ((gramNodeWeight 38 17 : ℤ) * pairsWide 650 oddOutLitP38N17))
      ((gramNodeWeight 38 18 : ℤ) * pairsWide 650 oddOutLitP38N18))
      ((gramNodeWeight 38 19 : ℤ) * pairsWide 650 oddOutLitP38N19))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B4 : (oddSumLitP38B4 : ℤ) =
    (gramNodeWeight 38 16 : ℤ) * pairsWide 650 (oddOut 38 16) +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 650 (oddOut 38 17) +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 650 (oddOut 38 18) +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 650 (oddOut 38 19) + zBias 256 650 := by
  rw [gramOutP38N16.1, gramOutP38N17.1, gramOutP38N18.1, gramOutP38N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B4 : ℕ := precomputed% 12160 0xef4432845f3392c6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 16 : ℤ) * pairsWide 380 evenOutLitP38N16)
      ((gramNodeWeight 38 17 : ℤ) * pairsWide 380 evenOutLitP38N17))
      ((gramNodeWeight 38 18 : ℤ) * pairsWide 380 evenOutLitP38N18))
      ((gramNodeWeight 38 19 : ℤ) * pairsWide 380 evenOutLitP38N19))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B4 : (evenSumLitP38B4 : ℤ) =
    (gramNodeWeight 38 16 : ℤ) * pairsWide 380 (evenOut 38 16) +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 380 (evenOut 38 17) +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 380 (evenOut 38 18) +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 380 (evenOut 38 19) + zBias 256 380 := by
  rw [gramOutP38N16.2, gramOutP38N17.2, gramOutP38N18.2, gramOutP38N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `38`, odd sector. -/
def oddOutLitP38N20 : ℕ := precomputed% 10816 0xc021a1f81c4b1ba7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP38) (slot (80 * 1260) 41 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `38`, even sector. -/
def evenOutLitP38N20 : ℕ := precomputed% 6400 0x5b5d958b416d67b5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP38) (slot (80 * 1257) 41 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N20 : oddOut 38 20 = oddOutLitP38N20 ∧
    evenOut 38 20 = evenOutLitP38N20 := by
  have h0 := oddGramNodesP38_spec 40
  have h1 := oddGramNodesP38_spec 41
  have h2 := evenGramNodesP38_spec 40
  have h3 := evenGramNodesP38_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N20 : slot 128 (25 * (25 + 1)) (oddOut 38 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 20) = 1 := by
  rw [gramOutP38N20.1, gramOutP38N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `38`, odd sector. -/
def oddOutLitP38N21 : ℕ := precomputed% 10816 0xfb5aac96af01750f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP38) (slot (80 * 1260) 43 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `38`, even sector. -/
def evenOutLitP38N21 : ℕ := precomputed% 6400 0xc7a2efed8d82899b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP38) (slot (80 * 1257) 43 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N21 : oddOut 38 21 = oddOutLitP38N21 ∧
    evenOut 38 21 = evenOutLitP38N21 := by
  have h0 := oddGramNodesP38_spec 42
  have h1 := oddGramNodesP38_spec 43
  have h2 := evenGramNodesP38_spec 42
  have h3 := evenGramNodesP38_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N21 : slot 128 (25 * (25 + 1)) (oddOut 38 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 21) = 1 := by
  rw [gramOutP38N21.1, gramOutP38N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `38`, odd sector. -/
def oddOutLitP38N22 : ℕ := precomputed% 10816 0x5631521eeb04b7d4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP38) (slot (80 * 1260) 45 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `38`, even sector. -/
def evenOutLitP38N22 : ℕ := precomputed% 6400 0xd5e6ad26faa5a4c2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP38) (slot (80 * 1257) 45 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N22 : oddOut 38 22 = oddOutLitP38N22 ∧
    evenOut 38 22 = evenOutLitP38N22 := by
  have h0 := oddGramNodesP38_spec 44
  have h1 := oddGramNodesP38_spec 45
  have h2 := evenGramNodesP38_spec 44
  have h3 := evenGramNodesP38_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N22 : slot 128 (25 * (25 + 1)) (oddOut 38 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 22) = 1 := by
  rw [gramOutP38N22.1, gramOutP38N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `38`, odd sector. -/
def oddOutLitP38N23 : ℕ := precomputed% 10816 0x21ab66bcbe51fc33
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 38 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP38) (slot (80 * 1260) 47 oddGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `38`, even sector. -/
def evenOutLitP38N23 : ℕ := precomputed% 6400 0x9eb3a8b1da3c3665
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 38 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP38) (slot (80 * 1257) 47 evenGramNodesP38)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `38` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 38 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP38N23 : oddOut 38 23 = oddOutLitP38N23 ∧
    evenOut 38 23 = evenOutLitP38N23 := by
  have h0 := oddGramNodesP38_spec 46
  have h1 := oddGramNodesP38_spec 47
  have h2 := evenGramNodesP38_spec 46
  have h3 := evenGramNodesP38_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `38`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP38N23 : slot 128 (25 * (25 + 1)) (oddOut 38 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 38 23) = 1 := by
  rw [gramOutP38N23.1, gramOutP38N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `38`, odd sector, plus the
bias. -/
def oddSumLitP38B5 : ℕ := precomputed% 20800 0x08543a2e7148be51
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 20 : ℤ) * pairsWide 650 oddOutLitP38N20)
      ((gramNodeWeight 38 21 : ℤ) * pairsWide 650 oddOutLitP38N21))
      ((gramNodeWeight 38 22 : ℤ) * pairsWide 650 oddOutLitP38N22))
      ((gramNodeWeight 38 23 : ℤ) * pairsWide 650 oddOutLitP38N23))
    (zBias 256 650)))

/-- On panel `38`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP38B5 : (oddSumLitP38B5 : ℤ) =
    (gramNodeWeight 38 20 : ℤ) * pairsWide 650 (oddOut 38 20) +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 650 (oddOut 38 21) +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 650 (oddOut 38 22) +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 650 (oddOut 38 23) + zBias 256 650 := by
  rw [gramOutP38N20.1, gramOutP38N21.1, gramOutP38N22.1, gramOutP38N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `38`, even sector, plus the
bias. -/
def evenSumLitP38B5 : ℕ := precomputed% 12160 0x6ad207287f2a28d2
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 38 20 : ℤ) * pairsWide 380 evenOutLitP38N20)
      ((gramNodeWeight 38 21 : ℤ) * pairsWide 380 evenOutLitP38N21))
      ((gramNodeWeight 38 22 : ℤ) * pairsWide 380 evenOutLitP38N22))
      ((gramNodeWeight 38 23 : ℤ) * pairsWide 380 evenOutLitP38N23))
    (zBias 256 380)))

/-- On panel `38`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP38B5 : (evenSumLitP38B5 : ℤ) =
    (gramNodeWeight 38 20 : ℤ) * pairsWide 380 (evenOut 38 20) +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 380 (evenOut 38 21) +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 380 (evenOut 38 22) +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 380 (evenOut 38 23) + zBias 256 380 := by
  rw [gramOutP38N20.2, gramOutP38N21.2, gramOutP38N22.2, gramOutP38N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
