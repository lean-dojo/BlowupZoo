/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `39`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `39`, odd sector. -/
def oddOutLitP39N16 : ℕ := precomputed% 10816 0x5b07d192ddf687eb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP39) (slot (80 * 1260) 33 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `39`, even sector. -/
def evenOutLitP39N16 : ℕ := precomputed% 6400 0x3cab33487b0e5f6e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP39) (slot (80 * 1257) 33 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N16 : oddOut 39 16 = oddOutLitP39N16 ∧
    evenOut 39 16 = evenOutLitP39N16 := by
  have h0 := oddGramNodesP39_spec 32
  have h1 := oddGramNodesP39_spec 33
  have h2 := evenGramNodesP39_spec 32
  have h3 := evenGramNodesP39_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N16 : slot 128 (25 * (25 + 1)) (oddOut 39 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 16) = 1 := by
  rw [gramOutP39N16.1, gramOutP39N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `39`, odd sector. -/
def oddOutLitP39N17 : ℕ := precomputed% 10816 0xd4904816be103747
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP39) (slot (80 * 1260) 35 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `39`, even sector. -/
def evenOutLitP39N17 : ℕ := precomputed% 6400 0x9ce8ea3cf939339d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP39) (slot (80 * 1257) 35 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N17 : oddOut 39 17 = oddOutLitP39N17 ∧
    evenOut 39 17 = evenOutLitP39N17 := by
  have h0 := oddGramNodesP39_spec 34
  have h1 := oddGramNodesP39_spec 35
  have h2 := evenGramNodesP39_spec 34
  have h3 := evenGramNodesP39_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N17 : slot 128 (25 * (25 + 1)) (oddOut 39 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 17) = 1 := by
  rw [gramOutP39N17.1, gramOutP39N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `39`, odd sector. -/
def oddOutLitP39N18 : ℕ := precomputed% 10816 0x8b6a941ea2a01213
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP39) (slot (80 * 1260) 37 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `39`, even sector. -/
def evenOutLitP39N18 : ℕ := precomputed% 6400 0x74cd0988b04f7b13
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP39) (slot (80 * 1257) 37 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N18 : oddOut 39 18 = oddOutLitP39N18 ∧
    evenOut 39 18 = evenOutLitP39N18 := by
  have h0 := oddGramNodesP39_spec 36
  have h1 := oddGramNodesP39_spec 37
  have h2 := evenGramNodesP39_spec 36
  have h3 := evenGramNodesP39_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N18 : slot 128 (25 * (25 + 1)) (oddOut 39 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 18) = 1 := by
  rw [gramOutP39N18.1, gramOutP39N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `39`, odd sector. -/
def oddOutLitP39N19 : ℕ := precomputed% 10816 0x8e877c88cceb1208
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP39) (slot (80 * 1260) 39 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `39`, even sector. -/
def evenOutLitP39N19 : ℕ := precomputed% 6400 0x0af614401d1fd3be
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP39) (slot (80 * 1257) 39 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N19 : oddOut 39 19 = oddOutLitP39N19 ∧
    evenOut 39 19 = evenOutLitP39N19 := by
  have h0 := oddGramNodesP39_spec 38
  have h1 := oddGramNodesP39_spec 39
  have h2 := evenGramNodesP39_spec 38
  have h3 := evenGramNodesP39_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N19 : slot 128 (25 * (25 + 1)) (oddOut 39 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 19) = 1 := by
  rw [gramOutP39N19.1, gramOutP39N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B4 : ℕ := precomputed% 20800 0xdef121f3c360a2c6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 16 : ℤ) * pairsWide 650 oddOutLitP39N16)
      ((gramNodeWeight 39 17 : ℤ) * pairsWide 650 oddOutLitP39N17))
      ((gramNodeWeight 39 18 : ℤ) * pairsWide 650 oddOutLitP39N18))
      ((gramNodeWeight 39 19 : ℤ) * pairsWide 650 oddOutLitP39N19))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B4 : (oddSumLitP39B4 : ℤ) =
    (gramNodeWeight 39 16 : ℤ) * pairsWide 650 (oddOut 39 16) +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 650 (oddOut 39 17) +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 650 (oddOut 39 18) +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 650 (oddOut 39 19) + zBias 256 650 := by
  rw [gramOutP39N16.1, gramOutP39N17.1, gramOutP39N18.1, gramOutP39N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B4 : ℕ := precomputed% 12160 0xb14444297cee7442
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 16 : ℤ) * pairsWide 380 evenOutLitP39N16)
      ((gramNodeWeight 39 17 : ℤ) * pairsWide 380 evenOutLitP39N17))
      ((gramNodeWeight 39 18 : ℤ) * pairsWide 380 evenOutLitP39N18))
      ((gramNodeWeight 39 19 : ℤ) * pairsWide 380 evenOutLitP39N19))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B4 : (evenSumLitP39B4 : ℤ) =
    (gramNodeWeight 39 16 : ℤ) * pairsWide 380 (evenOut 39 16) +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 380 (evenOut 39 17) +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 380 (evenOut 39 18) +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 380 (evenOut 39 19) + zBias 256 380 := by
  rw [gramOutP39N16.2, gramOutP39N17.2, gramOutP39N18.2, gramOutP39N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `39`, odd sector. -/
def oddOutLitP39N20 : ℕ := precomputed% 10816 0xca3ad56f13328235
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP39) (slot (80 * 1260) 41 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `39`, even sector. -/
def evenOutLitP39N20 : ℕ := precomputed% 6400 0x4cdbb9499bb7fd18
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP39) (slot (80 * 1257) 41 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N20 : oddOut 39 20 = oddOutLitP39N20 ∧
    evenOut 39 20 = evenOutLitP39N20 := by
  have h0 := oddGramNodesP39_spec 40
  have h1 := oddGramNodesP39_spec 41
  have h2 := evenGramNodesP39_spec 40
  have h3 := evenGramNodesP39_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N20 : slot 128 (25 * (25 + 1)) (oddOut 39 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 20) = 1 := by
  rw [gramOutP39N20.1, gramOutP39N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `39`, odd sector. -/
def oddOutLitP39N21 : ℕ := precomputed% 10816 0x62f387e059937834
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP39) (slot (80 * 1260) 43 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `39`, even sector. -/
def evenOutLitP39N21 : ℕ := precomputed% 6400 0x15c0313691528ef6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP39) (slot (80 * 1257) 43 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N21 : oddOut 39 21 = oddOutLitP39N21 ∧
    evenOut 39 21 = evenOutLitP39N21 := by
  have h0 := oddGramNodesP39_spec 42
  have h1 := oddGramNodesP39_spec 43
  have h2 := evenGramNodesP39_spec 42
  have h3 := evenGramNodesP39_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N21 : slot 128 (25 * (25 + 1)) (oddOut 39 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 21) = 1 := by
  rw [gramOutP39N21.1, gramOutP39N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `39`, odd sector. -/
def oddOutLitP39N22 : ℕ := precomputed% 10816 0xfb51761211d179fe
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP39) (slot (80 * 1260) 45 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `39`, even sector. -/
def evenOutLitP39N22 : ℕ := precomputed% 6400 0xc837fece87591031
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP39) (slot (80 * 1257) 45 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N22 : oddOut 39 22 = oddOutLitP39N22 ∧
    evenOut 39 22 = evenOutLitP39N22 := by
  have h0 := oddGramNodesP39_spec 44
  have h1 := oddGramNodesP39_spec 45
  have h2 := evenGramNodesP39_spec 44
  have h3 := evenGramNodesP39_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N22 : slot 128 (25 * (25 + 1)) (oddOut 39 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 22) = 1 := by
  rw [gramOutP39N22.1, gramOutP39N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `39`, odd sector. -/
def oddOutLitP39N23 : ℕ := precomputed% 10816 0x95d1057e57ce4c2b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP39) (slot (80 * 1260) 47 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `39`, even sector. -/
def evenOutLitP39N23 : ℕ := precomputed% 6400 0x1894c48298007731
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP39) (slot (80 * 1257) 47 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N23 : oddOut 39 23 = oddOutLitP39N23 ∧
    evenOut 39 23 = evenOutLitP39N23 := by
  have h0 := oddGramNodesP39_spec 46
  have h1 := oddGramNodesP39_spec 47
  have h2 := evenGramNodesP39_spec 46
  have h3 := evenGramNodesP39_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N23 : slot 128 (25 * (25 + 1)) (oddOut 39 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 23) = 1 := by
  rw [gramOutP39N23.1, gramOutP39N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B5 : ℕ := precomputed% 20800 0xc82d0dd2391f5a97
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 20 : ℤ) * pairsWide 650 oddOutLitP39N20)
      ((gramNodeWeight 39 21 : ℤ) * pairsWide 650 oddOutLitP39N21))
      ((gramNodeWeight 39 22 : ℤ) * pairsWide 650 oddOutLitP39N22))
      ((gramNodeWeight 39 23 : ℤ) * pairsWide 650 oddOutLitP39N23))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B5 : (oddSumLitP39B5 : ℤ) =
    (gramNodeWeight 39 20 : ℤ) * pairsWide 650 (oddOut 39 20) +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 650 (oddOut 39 21) +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 650 (oddOut 39 22) +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 650 (oddOut 39 23) + zBias 256 650 := by
  rw [gramOutP39N20.1, gramOutP39N21.1, gramOutP39N22.1, gramOutP39N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B5 : ℕ := precomputed% 12160 0x88545250dce18f3e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 20 : ℤ) * pairsWide 380 evenOutLitP39N20)
      ((gramNodeWeight 39 21 : ℤ) * pairsWide 380 evenOutLitP39N21))
      ((gramNodeWeight 39 22 : ℤ) * pairsWide 380 evenOutLitP39N22))
      ((gramNodeWeight 39 23 : ℤ) * pairsWide 380 evenOutLitP39N23))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B5 : (evenSumLitP39B5 : ℤ) =
    (gramNodeWeight 39 20 : ℤ) * pairsWide 380 (evenOut 39 20) +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 380 (evenOut 39 21) +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 380 (evenOut 39 22) +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 380 (evenOut 39 23) + zBias 256 380 := by
  rw [gramOutP39N20.2, gramOutP39N21.2, gramOutP39N22.2, gramOutP39N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
