/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `15`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `15`, odd sector. -/
def oddOutLitP15N16 : ℕ := precomputed% 10816 0xe36009928ce9688d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP15) (slot (80 * 1260) 33 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `15`, even sector. -/
def evenOutLitP15N16 : ℕ := precomputed% 6400 0xbd2e6425cf20fc33
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP15) (slot (80 * 1257) 33 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N16 : oddOut 15 16 = oddOutLitP15N16 ∧
    evenOut 15 16 = evenOutLitP15N16 := by
  have h0 := oddGramNodesP15_spec 32
  have h1 := oddGramNodesP15_spec 33
  have h2 := evenGramNodesP15_spec 32
  have h3 := evenGramNodesP15_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N16 : slot 128 (25 * (25 + 1)) (oddOut 15 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 16) = 1 := by
  rw [gramOutP15N16.1, gramOutP15N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `15`, odd sector. -/
def oddOutLitP15N17 : ℕ := precomputed% 10816 0xdd9d393af52221d5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP15) (slot (80 * 1260) 35 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `15`, even sector. -/
def evenOutLitP15N17 : ℕ := precomputed% 6400 0x9b0f6b7f6bfc4377
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP15) (slot (80 * 1257) 35 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N17 : oddOut 15 17 = oddOutLitP15N17 ∧
    evenOut 15 17 = evenOutLitP15N17 := by
  have h0 := oddGramNodesP15_spec 34
  have h1 := oddGramNodesP15_spec 35
  have h2 := evenGramNodesP15_spec 34
  have h3 := evenGramNodesP15_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N17 : slot 128 (25 * (25 + 1)) (oddOut 15 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 17) = 1 := by
  rw [gramOutP15N17.1, gramOutP15N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `15`, odd sector. -/
def oddOutLitP15N18 : ℕ := precomputed% 10816 0x0531bdace6b34ab3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP15) (slot (80 * 1260) 37 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `15`, even sector. -/
def evenOutLitP15N18 : ℕ := precomputed% 6400 0x2b609b2a9f3c27c5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP15) (slot (80 * 1257) 37 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N18 : oddOut 15 18 = oddOutLitP15N18 ∧
    evenOut 15 18 = evenOutLitP15N18 := by
  have h0 := oddGramNodesP15_spec 36
  have h1 := oddGramNodesP15_spec 37
  have h2 := evenGramNodesP15_spec 36
  have h3 := evenGramNodesP15_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N18 : slot 128 (25 * (25 + 1)) (oddOut 15 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 18) = 1 := by
  rw [gramOutP15N18.1, gramOutP15N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `15`, odd sector. -/
def oddOutLitP15N19 : ℕ := precomputed% 10816 0xf1a3b7e18b1ca3cf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP15) (slot (80 * 1260) 39 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `15`, even sector. -/
def evenOutLitP15N19 : ℕ := precomputed% 6400 0x5dd0fc708ad84b62
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP15) (slot (80 * 1257) 39 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N19 : oddOut 15 19 = oddOutLitP15N19 ∧
    evenOut 15 19 = evenOutLitP15N19 := by
  have h0 := oddGramNodesP15_spec 38
  have h1 := oddGramNodesP15_spec 39
  have h2 := evenGramNodesP15_spec 38
  have h3 := evenGramNodesP15_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N19 : slot 128 (25 * (25 + 1)) (oddOut 15 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 19) = 1 := by
  rw [gramOutP15N19.1, gramOutP15N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B4 : ℕ := precomputed% 20800 0xd914579b0aa7b6db
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 16 : ℤ) * pairsWide 650 oddOutLitP15N16)
      ((gramNodeWeight 15 17 : ℤ) * pairsWide 650 oddOutLitP15N17))
      ((gramNodeWeight 15 18 : ℤ) * pairsWide 650 oddOutLitP15N18))
      ((gramNodeWeight 15 19 : ℤ) * pairsWide 650 oddOutLitP15N19))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B4 : (oddSumLitP15B4 : ℤ) =
    (gramNodeWeight 15 16 : ℤ) * pairsWide 650 (oddOut 15 16) +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 650 (oddOut 15 17) +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 650 (oddOut 15 18) +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 650 (oddOut 15 19) + zBias 256 650 := by
  rw [gramOutP15N16.1, gramOutP15N17.1, gramOutP15N18.1, gramOutP15N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B4 : ℕ := precomputed% 12160 0x0edd2fa743a4ddf0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 16 : ℤ) * pairsWide 380 evenOutLitP15N16)
      ((gramNodeWeight 15 17 : ℤ) * pairsWide 380 evenOutLitP15N17))
      ((gramNodeWeight 15 18 : ℤ) * pairsWide 380 evenOutLitP15N18))
      ((gramNodeWeight 15 19 : ℤ) * pairsWide 380 evenOutLitP15N19))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B4 : (evenSumLitP15B4 : ℤ) =
    (gramNodeWeight 15 16 : ℤ) * pairsWide 380 (evenOut 15 16) +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 380 (evenOut 15 17) +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 380 (evenOut 15 18) +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 380 (evenOut 15 19) + zBias 256 380 := by
  rw [gramOutP15N16.2, gramOutP15N17.2, gramOutP15N18.2, gramOutP15N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `15`, odd sector. -/
def oddOutLitP15N20 : ℕ := precomputed% 10816 0xd47776681793a77f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP15) (slot (80 * 1260) 41 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `15`, even sector. -/
def evenOutLitP15N20 : ℕ := precomputed% 6400 0xe5ac859a622d3205
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP15) (slot (80 * 1257) 41 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N20 : oddOut 15 20 = oddOutLitP15N20 ∧
    evenOut 15 20 = evenOutLitP15N20 := by
  have h0 := oddGramNodesP15_spec 40
  have h1 := oddGramNodesP15_spec 41
  have h2 := evenGramNodesP15_spec 40
  have h3 := evenGramNodesP15_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N20 : slot 128 (25 * (25 + 1)) (oddOut 15 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 20) = 1 := by
  rw [gramOutP15N20.1, gramOutP15N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `15`, odd sector. -/
def oddOutLitP15N21 : ℕ := precomputed% 10816 0x6a2cc4165603826b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP15) (slot (80 * 1260) 43 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `15`, even sector. -/
def evenOutLitP15N21 : ℕ := precomputed% 6400 0x34eef25e82866504
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP15) (slot (80 * 1257) 43 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N21 : oddOut 15 21 = oddOutLitP15N21 ∧
    evenOut 15 21 = evenOutLitP15N21 := by
  have h0 := oddGramNodesP15_spec 42
  have h1 := oddGramNodesP15_spec 43
  have h2 := evenGramNodesP15_spec 42
  have h3 := evenGramNodesP15_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N21 : slot 128 (25 * (25 + 1)) (oddOut 15 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 21) = 1 := by
  rw [gramOutP15N21.1, gramOutP15N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `15`, odd sector. -/
def oddOutLitP15N22 : ℕ := precomputed% 10816 0x3feabb6d16c10657
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP15) (slot (80 * 1260) 45 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `15`, even sector. -/
def evenOutLitP15N22 : ℕ := precomputed% 6400 0x2bc7855212cfab1c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP15) (slot (80 * 1257) 45 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N22 : oddOut 15 22 = oddOutLitP15N22 ∧
    evenOut 15 22 = evenOutLitP15N22 := by
  have h0 := oddGramNodesP15_spec 44
  have h1 := oddGramNodesP15_spec 45
  have h2 := evenGramNodesP15_spec 44
  have h3 := evenGramNodesP15_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N22 : slot 128 (25 * (25 + 1)) (oddOut 15 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 22) = 1 := by
  rw [gramOutP15N22.1, gramOutP15N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `15`, odd sector. -/
def oddOutLitP15N23 : ℕ := precomputed% 10816 0x9e04f92c1e936140
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP15) (slot (80 * 1260) 47 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `15`, even sector. -/
def evenOutLitP15N23 : ℕ := precomputed% 6400 0x2cd344d06e175c19
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP15) (slot (80 * 1257) 47 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N23 : oddOut 15 23 = oddOutLitP15N23 ∧
    evenOut 15 23 = evenOutLitP15N23 := by
  have h0 := oddGramNodesP15_spec 46
  have h1 := oddGramNodesP15_spec 47
  have h2 := evenGramNodesP15_spec 46
  have h3 := evenGramNodesP15_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N23 : slot 128 (25 * (25 + 1)) (oddOut 15 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 23) = 1 := by
  rw [gramOutP15N23.1, gramOutP15N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B5 : ℕ := precomputed% 20800 0xf939e64b79a57496
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 20 : ℤ) * pairsWide 650 oddOutLitP15N20)
      ((gramNodeWeight 15 21 : ℤ) * pairsWide 650 oddOutLitP15N21))
      ((gramNodeWeight 15 22 : ℤ) * pairsWide 650 oddOutLitP15N22))
      ((gramNodeWeight 15 23 : ℤ) * pairsWide 650 oddOutLitP15N23))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B5 : (oddSumLitP15B5 : ℤ) =
    (gramNodeWeight 15 20 : ℤ) * pairsWide 650 (oddOut 15 20) +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 650 (oddOut 15 21) +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 650 (oddOut 15 22) +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 650 (oddOut 15 23) + zBias 256 650 := by
  rw [gramOutP15N20.1, gramOutP15N21.1, gramOutP15N22.1, gramOutP15N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B5 : ℕ := precomputed% 12160 0x38c15b89786c880c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 20 : ℤ) * pairsWide 380 evenOutLitP15N20)
      ((gramNodeWeight 15 21 : ℤ) * pairsWide 380 evenOutLitP15N21))
      ((gramNodeWeight 15 22 : ℤ) * pairsWide 380 evenOutLitP15N22))
      ((gramNodeWeight 15 23 : ℤ) * pairsWide 380 evenOutLitP15N23))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B5 : (evenSumLitP15B5 : ℤ) =
    (gramNodeWeight 15 20 : ℤ) * pairsWide 380 (evenOut 15 20) +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 380 (evenOut 15 21) +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 380 (evenOut 15 22) +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 380 (evenOut 15 23) + zBias 256 380 := by
  rw [gramOutP15N20.2, gramOutP15N21.2, gramOutP15N22.2, gramOutP15N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
