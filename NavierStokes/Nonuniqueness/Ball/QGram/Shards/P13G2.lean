/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `13`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `13`, odd sector. -/
def oddOutLitP13N16 : ℕ := precomputed% 10816 0x2c7990c4cb06af16
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP13) (slot (80 * 1260) 33 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `13`, even sector. -/
def evenOutLitP13N16 : ℕ := precomputed% 6400 0xbf7d2e0824a1cb33
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP13) (slot (80 * 1257) 33 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N16 : oddOut 13 16 = oddOutLitP13N16 ∧
    evenOut 13 16 = evenOutLitP13N16 := by
  have h0 := oddGramNodesP13_spec 32
  have h1 := oddGramNodesP13_spec 33
  have h2 := evenGramNodesP13_spec 32
  have h3 := evenGramNodesP13_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N16 : slot 128 (25 * (25 + 1)) (oddOut 13 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 16) = 1 := by
  rw [gramOutP13N16.1, gramOutP13N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `13`, odd sector. -/
def oddOutLitP13N17 : ℕ := precomputed% 10816 0xe640591196d10d62
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP13) (slot (80 * 1260) 35 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `13`, even sector. -/
def evenOutLitP13N17 : ℕ := precomputed% 6400 0xf08a0f2601d2610f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP13) (slot (80 * 1257) 35 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N17 : oddOut 13 17 = oddOutLitP13N17 ∧
    evenOut 13 17 = evenOutLitP13N17 := by
  have h0 := oddGramNodesP13_spec 34
  have h1 := oddGramNodesP13_spec 35
  have h2 := evenGramNodesP13_spec 34
  have h3 := evenGramNodesP13_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N17 : slot 128 (25 * (25 + 1)) (oddOut 13 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 17) = 1 := by
  rw [gramOutP13N17.1, gramOutP13N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `13`, odd sector. -/
def oddOutLitP13N18 : ℕ := precomputed% 10816 0x588d334f7acedbd3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP13) (slot (80 * 1260) 37 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `13`, even sector. -/
def evenOutLitP13N18 : ℕ := precomputed% 6400 0x9866137fafe12b0b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP13) (slot (80 * 1257) 37 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N18 : oddOut 13 18 = oddOutLitP13N18 ∧
    evenOut 13 18 = evenOutLitP13N18 := by
  have h0 := oddGramNodesP13_spec 36
  have h1 := oddGramNodesP13_spec 37
  have h2 := evenGramNodesP13_spec 36
  have h3 := evenGramNodesP13_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N18 : slot 128 (25 * (25 + 1)) (oddOut 13 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 18) = 1 := by
  rw [gramOutP13N18.1, gramOutP13N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `13`, odd sector. -/
def oddOutLitP13N19 : ℕ := precomputed% 10816 0x091c308937302e7f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP13) (slot (80 * 1260) 39 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `13`, even sector. -/
def evenOutLitP13N19 : ℕ := precomputed% 6400 0x978d75964dcd83f9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP13) (slot (80 * 1257) 39 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N19 : oddOut 13 19 = oddOutLitP13N19 ∧
    evenOut 13 19 = evenOutLitP13N19 := by
  have h0 := oddGramNodesP13_spec 38
  have h1 := oddGramNodesP13_spec 39
  have h2 := evenGramNodesP13_spec 38
  have h3 := evenGramNodesP13_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N19 : slot 128 (25 * (25 + 1)) (oddOut 13 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 19) = 1 := by
  rw [gramOutP13N19.1, gramOutP13N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `13`, odd sector, plus the
bias. -/
def oddSumLitP13B4 : ℕ := precomputed% 20800 0xb8d463763a9dbc6c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 16 : ℤ) * pairsWide 650 oddOutLitP13N16)
      ((gramNodeWeight 13 17 : ℤ) * pairsWide 650 oddOutLitP13N17))
      ((gramNodeWeight 13 18 : ℤ) * pairsWide 650 oddOutLitP13N18))
      ((gramNodeWeight 13 19 : ℤ) * pairsWide 650 oddOutLitP13N19))
    (zBias 256 650)))

/-- On panel `13`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP13B4 : (oddSumLitP13B4 : ℤ) =
    (gramNodeWeight 13 16 : ℤ) * pairsWide 650 (oddOut 13 16) +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 650 (oddOut 13 17) +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 650 (oddOut 13 18) +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 650 (oddOut 13 19) + zBias 256 650 := by
  rw [gramOutP13N16.1, gramOutP13N17.1, gramOutP13N18.1, gramOutP13N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `13`, even sector, plus the
bias. -/
def evenSumLitP13B4 : ℕ := precomputed% 12160 0xc74945284d7a76d1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 16 : ℤ) * pairsWide 380 evenOutLitP13N16)
      ((gramNodeWeight 13 17 : ℤ) * pairsWide 380 evenOutLitP13N17))
      ((gramNodeWeight 13 18 : ℤ) * pairsWide 380 evenOutLitP13N18))
      ((gramNodeWeight 13 19 : ℤ) * pairsWide 380 evenOutLitP13N19))
    (zBias 256 380)))

/-- On panel `13`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP13B4 : (evenSumLitP13B4 : ℤ) =
    (gramNodeWeight 13 16 : ℤ) * pairsWide 380 (evenOut 13 16) +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 380 (evenOut 13 17) +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 380 (evenOut 13 18) +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 380 (evenOut 13 19) + zBias 256 380 := by
  rw [gramOutP13N16.2, gramOutP13N17.2, gramOutP13N18.2, gramOutP13N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `13`, odd sector. -/
def oddOutLitP13N20 : ℕ := precomputed% 10816 0x5b6bc8a5d00a14fb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP13) (slot (80 * 1260) 41 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `13`, even sector. -/
def evenOutLitP13N20 : ℕ := precomputed% 6400 0xf3d2c3c9871ca82e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP13) (slot (80 * 1257) 41 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N20 : oddOut 13 20 = oddOutLitP13N20 ∧
    evenOut 13 20 = evenOutLitP13N20 := by
  have h0 := oddGramNodesP13_spec 40
  have h1 := oddGramNodesP13_spec 41
  have h2 := evenGramNodesP13_spec 40
  have h3 := evenGramNodesP13_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N20 : slot 128 (25 * (25 + 1)) (oddOut 13 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 20) = 1 := by
  rw [gramOutP13N20.1, gramOutP13N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `13`, odd sector. -/
def oddOutLitP13N21 : ℕ := precomputed% 10816 0x99382bc92c30ee3e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP13) (slot (80 * 1260) 43 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `13`, even sector. -/
def evenOutLitP13N21 : ℕ := precomputed% 6400 0xffe0231e94733a09
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP13) (slot (80 * 1257) 43 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N21 : oddOut 13 21 = oddOutLitP13N21 ∧
    evenOut 13 21 = evenOutLitP13N21 := by
  have h0 := oddGramNodesP13_spec 42
  have h1 := oddGramNodesP13_spec 43
  have h2 := evenGramNodesP13_spec 42
  have h3 := evenGramNodesP13_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N21 : slot 128 (25 * (25 + 1)) (oddOut 13 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 21) = 1 := by
  rw [gramOutP13N21.1, gramOutP13N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `13`, odd sector. -/
def oddOutLitP13N22 : ℕ := precomputed% 10816 0x88bfc7a431f742c8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP13) (slot (80 * 1260) 45 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `13`, even sector. -/
def evenOutLitP13N22 : ℕ := precomputed% 6400 0xda48063919f9839f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP13) (slot (80 * 1257) 45 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N22 : oddOut 13 22 = oddOutLitP13N22 ∧
    evenOut 13 22 = evenOutLitP13N22 := by
  have h0 := oddGramNodesP13_spec 44
  have h1 := oddGramNodesP13_spec 45
  have h2 := evenGramNodesP13_spec 44
  have h3 := evenGramNodesP13_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N22 : slot 128 (25 * (25 + 1)) (oddOut 13 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 22) = 1 := by
  rw [gramOutP13N22.1, gramOutP13N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `13`, odd sector. -/
def oddOutLitP13N23 : ℕ := precomputed% 10816 0xfde0116caaf5f7f2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 13 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP13) (slot (80 * 1260) 47 oddGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `13`, even sector. -/
def evenOutLitP13N23 : ℕ := precomputed% 6400 0x2adf1f17b148fde3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 13 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP13) (slot (80 * 1257) 47 evenGramNodesP13)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `13` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 13 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP13N23 : oddOut 13 23 = oddOutLitP13N23 ∧
    evenOut 13 23 = evenOutLitP13N23 := by
  have h0 := oddGramNodesP13_spec 46
  have h1 := oddGramNodesP13_spec 47
  have h2 := evenGramNodesP13_spec 46
  have h3 := evenGramNodesP13_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `13`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP13N23 : slot 128 (25 * (25 + 1)) (oddOut 13 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 13 23) = 1 := by
  rw [gramOutP13N23.1, gramOutP13N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `13`, odd sector, plus the
bias. -/
def oddSumLitP13B5 : ℕ := precomputed% 20800 0x9bc860b56dc78a84
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 20 : ℤ) * pairsWide 650 oddOutLitP13N20)
      ((gramNodeWeight 13 21 : ℤ) * pairsWide 650 oddOutLitP13N21))
      ((gramNodeWeight 13 22 : ℤ) * pairsWide 650 oddOutLitP13N22))
      ((gramNodeWeight 13 23 : ℤ) * pairsWide 650 oddOutLitP13N23))
    (zBias 256 650)))

/-- On panel `13`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP13B5 : (oddSumLitP13B5 : ℤ) =
    (gramNodeWeight 13 20 : ℤ) * pairsWide 650 (oddOut 13 20) +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 650 (oddOut 13 21) +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 650 (oddOut 13 22) +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 650 (oddOut 13 23) + zBias 256 650 := by
  rw [gramOutP13N20.1, gramOutP13N21.1, gramOutP13N22.1, gramOutP13N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `13`, even sector, plus the
bias. -/
def evenSumLitP13B5 : ℕ := precomputed% 12160 0x233a0cb725d87ea6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 13 20 : ℤ) * pairsWide 380 evenOutLitP13N20)
      ((gramNodeWeight 13 21 : ℤ) * pairsWide 380 evenOutLitP13N21))
      ((gramNodeWeight 13 22 : ℤ) * pairsWide 380 evenOutLitP13N22))
      ((gramNodeWeight 13 23 : ℤ) * pairsWide 380 evenOutLitP13N23))
    (zBias 256 380)))

/-- On panel `13`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP13B5 : (evenSumLitP13B5 : ℤ) =
    (gramNodeWeight 13 20 : ℤ) * pairsWide 380 (evenOut 13 20) +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 380 (evenOut 13 21) +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 380 (evenOut 13 22) +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 380 (evenOut 13 23) + zBias 256 380 := by
  rw [gramOutP13N20.2, gramOutP13N21.2, gramOutP13N22.2, gramOutP13N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
