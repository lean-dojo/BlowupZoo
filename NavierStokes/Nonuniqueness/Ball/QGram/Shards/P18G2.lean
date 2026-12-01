/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `18`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `18`, odd sector. -/
def oddOutLitP18N16 : ℕ := precomputed% 10816 0xe3e02490d542c0bf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP18) (slot (80 * 1260) 33 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `18`, even sector. -/
def evenOutLitP18N16 : ℕ := precomputed% 6400 0x83968ece02c9b3f3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP18) (slot (80 * 1257) 33 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N16 : oddOut 18 16 = oddOutLitP18N16 ∧
    evenOut 18 16 = evenOutLitP18N16 := by
  have h0 := oddGramNodesP18_spec 32
  have h1 := oddGramNodesP18_spec 33
  have h2 := evenGramNodesP18_spec 32
  have h3 := evenGramNodesP18_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N16 : slot 128 (25 * (25 + 1)) (oddOut 18 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 16) = 1 := by
  rw [gramOutP18N16.1, gramOutP18N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `18`, odd sector. -/
def oddOutLitP18N17 : ℕ := precomputed% 10816 0xd1b601eb214b3efc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP18) (slot (80 * 1260) 35 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `18`, even sector. -/
def evenOutLitP18N17 : ℕ := precomputed% 6400 0xa35bb8b7e5010b32
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP18) (slot (80 * 1257) 35 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N17 : oddOut 18 17 = oddOutLitP18N17 ∧
    evenOut 18 17 = evenOutLitP18N17 := by
  have h0 := oddGramNodesP18_spec 34
  have h1 := oddGramNodesP18_spec 35
  have h2 := evenGramNodesP18_spec 34
  have h3 := evenGramNodesP18_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N17 : slot 128 (25 * (25 + 1)) (oddOut 18 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 17) = 1 := by
  rw [gramOutP18N17.1, gramOutP18N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `18`, odd sector. -/
def oddOutLitP18N18 : ℕ := precomputed% 10816 0xb03ddac968dddef4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP18) (slot (80 * 1260) 37 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `18`, even sector. -/
def evenOutLitP18N18 : ℕ := precomputed% 6400 0x6a8976410725f241
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP18) (slot (80 * 1257) 37 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N18 : oddOut 18 18 = oddOutLitP18N18 ∧
    evenOut 18 18 = evenOutLitP18N18 := by
  have h0 := oddGramNodesP18_spec 36
  have h1 := oddGramNodesP18_spec 37
  have h2 := evenGramNodesP18_spec 36
  have h3 := evenGramNodesP18_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N18 : slot 128 (25 * (25 + 1)) (oddOut 18 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 18) = 1 := by
  rw [gramOutP18N18.1, gramOutP18N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `18`, odd sector. -/
def oddOutLitP18N19 : ℕ := precomputed% 10816 0x2741594525457c9e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP18) (slot (80 * 1260) 39 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `18`, even sector. -/
def evenOutLitP18N19 : ℕ := precomputed% 6400 0x29c12ec9d23b9203
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP18) (slot (80 * 1257) 39 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N19 : oddOut 18 19 = oddOutLitP18N19 ∧
    evenOut 18 19 = evenOutLitP18N19 := by
  have h0 := oddGramNodesP18_spec 38
  have h1 := oddGramNodesP18_spec 39
  have h2 := evenGramNodesP18_spec 38
  have h3 := evenGramNodesP18_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N19 : slot 128 (25 * (25 + 1)) (oddOut 18 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 19) = 1 := by
  rw [gramOutP18N19.1, gramOutP18N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B4 : ℕ := precomputed% 20800 0xc9f8dfc74e429b7d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 16 : ℤ) * pairsWide 650 oddOutLitP18N16)
      ((gramNodeWeight 18 17 : ℤ) * pairsWide 650 oddOutLitP18N17))
      ((gramNodeWeight 18 18 : ℤ) * pairsWide 650 oddOutLitP18N18))
      ((gramNodeWeight 18 19 : ℤ) * pairsWide 650 oddOutLitP18N19))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B4 : (oddSumLitP18B4 : ℤ) =
    (gramNodeWeight 18 16 : ℤ) * pairsWide 650 (oddOut 18 16) +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 650 (oddOut 18 17) +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 650 (oddOut 18 18) +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 650 (oddOut 18 19) + zBias 256 650 := by
  rw [gramOutP18N16.1, gramOutP18N17.1, gramOutP18N18.1, gramOutP18N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B4 : ℕ := precomputed% 12160 0xb5f719675fd72288
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 16 : ℤ) * pairsWide 380 evenOutLitP18N16)
      ((gramNodeWeight 18 17 : ℤ) * pairsWide 380 evenOutLitP18N17))
      ((gramNodeWeight 18 18 : ℤ) * pairsWide 380 evenOutLitP18N18))
      ((gramNodeWeight 18 19 : ℤ) * pairsWide 380 evenOutLitP18N19))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B4 : (evenSumLitP18B4 : ℤ) =
    (gramNodeWeight 18 16 : ℤ) * pairsWide 380 (evenOut 18 16) +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 380 (evenOut 18 17) +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 380 (evenOut 18 18) +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 380 (evenOut 18 19) + zBias 256 380 := by
  rw [gramOutP18N16.2, gramOutP18N17.2, gramOutP18N18.2, gramOutP18N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `18`, odd sector. -/
def oddOutLitP18N20 : ℕ := precomputed% 10816 0x87175c0565e82915
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP18) (slot (80 * 1260) 41 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `18`, even sector. -/
def evenOutLitP18N20 : ℕ := precomputed% 6400 0xfe62386f78027a14
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP18) (slot (80 * 1257) 41 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N20 : oddOut 18 20 = oddOutLitP18N20 ∧
    evenOut 18 20 = evenOutLitP18N20 := by
  have h0 := oddGramNodesP18_spec 40
  have h1 := oddGramNodesP18_spec 41
  have h2 := evenGramNodesP18_spec 40
  have h3 := evenGramNodesP18_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N20 : slot 128 (25 * (25 + 1)) (oddOut 18 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 20) = 1 := by
  rw [gramOutP18N20.1, gramOutP18N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `18`, odd sector. -/
def oddOutLitP18N21 : ℕ := precomputed% 10816 0x8b5e3bbdd71b2aaf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP18) (slot (80 * 1260) 43 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `18`, even sector. -/
def evenOutLitP18N21 : ℕ := precomputed% 6400 0x8355a6fd7a066c60
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP18) (slot (80 * 1257) 43 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N21 : oddOut 18 21 = oddOutLitP18N21 ∧
    evenOut 18 21 = evenOutLitP18N21 := by
  have h0 := oddGramNodesP18_spec 42
  have h1 := oddGramNodesP18_spec 43
  have h2 := evenGramNodesP18_spec 42
  have h3 := evenGramNodesP18_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N21 : slot 128 (25 * (25 + 1)) (oddOut 18 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 21) = 1 := by
  rw [gramOutP18N21.1, gramOutP18N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `18`, odd sector. -/
def oddOutLitP18N22 : ℕ := precomputed% 10816 0x273a162ccdd5a769
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP18) (slot (80 * 1260) 45 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `18`, even sector. -/
def evenOutLitP18N22 : ℕ := precomputed% 6400 0x090324131e7c213f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP18) (slot (80 * 1257) 45 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N22 : oddOut 18 22 = oddOutLitP18N22 ∧
    evenOut 18 22 = evenOutLitP18N22 := by
  have h0 := oddGramNodesP18_spec 44
  have h1 := oddGramNodesP18_spec 45
  have h2 := evenGramNodesP18_spec 44
  have h3 := evenGramNodesP18_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N22 : slot 128 (25 * (25 + 1)) (oddOut 18 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 22) = 1 := by
  rw [gramOutP18N22.1, gramOutP18N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `18`, odd sector. -/
def oddOutLitP18N23 : ℕ := precomputed% 10816 0x0fd87b442ac15daf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 18 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP18) (slot (80 * 1260) 47 oddGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `18`, even sector. -/
def evenOutLitP18N23 : ℕ := precomputed% 6400 0x468dd763a6aea784
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 18 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP18) (slot (80 * 1257) 47 evenGramNodesP18)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `18` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 18 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP18N23 : oddOut 18 23 = oddOutLitP18N23 ∧
    evenOut 18 23 = evenOutLitP18N23 := by
  have h0 := oddGramNodesP18_spec 46
  have h1 := oddGramNodesP18_spec 47
  have h2 := evenGramNodesP18_spec 46
  have h3 := evenGramNodesP18_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `18`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP18N23 : slot 128 (25 * (25 + 1)) (oddOut 18 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 18 23) = 1 := by
  rw [gramOutP18N23.1, gramOutP18N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `18`, odd sector, plus the
bias. -/
def oddSumLitP18B5 : ℕ := precomputed% 20800 0x44d6b3e193eb6e37
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 20 : ℤ) * pairsWide 650 oddOutLitP18N20)
      ((gramNodeWeight 18 21 : ℤ) * pairsWide 650 oddOutLitP18N21))
      ((gramNodeWeight 18 22 : ℤ) * pairsWide 650 oddOutLitP18N22))
      ((gramNodeWeight 18 23 : ℤ) * pairsWide 650 oddOutLitP18N23))
    (zBias 256 650)))

/-- On panel `18`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP18B5 : (oddSumLitP18B5 : ℤ) =
    (gramNodeWeight 18 20 : ℤ) * pairsWide 650 (oddOut 18 20) +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 650 (oddOut 18 21) +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 650 (oddOut 18 22) +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 650 (oddOut 18 23) + zBias 256 650 := by
  rw [gramOutP18N20.1, gramOutP18N21.1, gramOutP18N22.1, gramOutP18N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `18`, even sector, plus the
bias. -/
def evenSumLitP18B5 : ℕ := precomputed% 12160 0xf979f7c2cc937e99
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 18 20 : ℤ) * pairsWide 380 evenOutLitP18N20)
      ((gramNodeWeight 18 21 : ℤ) * pairsWide 380 evenOutLitP18N21))
      ((gramNodeWeight 18 22 : ℤ) * pairsWide 380 evenOutLitP18N22))
      ((gramNodeWeight 18 23 : ℤ) * pairsWide 380 evenOutLitP18N23))
    (zBias 256 380)))

/-- On panel `18`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP18B5 : (evenSumLitP18B5 : ℤ) =
    (gramNodeWeight 18 20 : ℤ) * pairsWide 380 (evenOut 18 20) +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 380 (evenOut 18 21) +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 380 (evenOut 18 22) +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 380 (evenOut 18 23) + zBias 256 380 := by
  rw [gramOutP18N20.2, gramOutP18N21.2, gramOutP18N22.2, gramOutP18N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
