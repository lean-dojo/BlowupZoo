/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `7`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `7`, odd sector. -/
def oddOutLitP7N16 : ℕ := precomputed% 10816 0x79a7474d16f1da46
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP7) (slot (80 * 1260) 33 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `7`, even sector. -/
def evenOutLitP7N16 : ℕ := precomputed% 6400 0x0bf254c38d03ebad
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP7) (slot (80 * 1257) 33 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N16 : oddOut 7 16 = oddOutLitP7N16 ∧
    evenOut 7 16 = evenOutLitP7N16 := by
  have h0 := oddGramNodesP7_spec 32
  have h1 := oddGramNodesP7_spec 33
  have h2 := evenGramNodesP7_spec 32
  have h3 := evenGramNodesP7_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N16 : slot 128 (25 * (25 + 1)) (oddOut 7 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 16) = 1 := by
  rw [gramOutP7N16.1, gramOutP7N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `7`, odd sector. -/
def oddOutLitP7N17 : ℕ := precomputed% 10816 0x6e596260c0055fdd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP7) (slot (80 * 1260) 35 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `7`, even sector. -/
def evenOutLitP7N17 : ℕ := precomputed% 6400 0x25fab5bb4cff9a38
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP7) (slot (80 * 1257) 35 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N17 : oddOut 7 17 = oddOutLitP7N17 ∧
    evenOut 7 17 = evenOutLitP7N17 := by
  have h0 := oddGramNodesP7_spec 34
  have h1 := oddGramNodesP7_spec 35
  have h2 := evenGramNodesP7_spec 34
  have h3 := evenGramNodesP7_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N17 : slot 128 (25 * (25 + 1)) (oddOut 7 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 17) = 1 := by
  rw [gramOutP7N17.1, gramOutP7N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `7`, odd sector. -/
def oddOutLitP7N18 : ℕ := precomputed% 10816 0x0ed1d6d728fecc7d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP7) (slot (80 * 1260) 37 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `7`, even sector. -/
def evenOutLitP7N18 : ℕ := precomputed% 6400 0x885ee01fc3a4a8ff
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP7) (slot (80 * 1257) 37 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N18 : oddOut 7 18 = oddOutLitP7N18 ∧
    evenOut 7 18 = evenOutLitP7N18 := by
  have h0 := oddGramNodesP7_spec 36
  have h1 := oddGramNodesP7_spec 37
  have h2 := evenGramNodesP7_spec 36
  have h3 := evenGramNodesP7_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N18 : slot 128 (25 * (25 + 1)) (oddOut 7 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 18) = 1 := by
  rw [gramOutP7N18.1, gramOutP7N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `7`, odd sector. -/
def oddOutLitP7N19 : ℕ := precomputed% 10816 0x968fc261020868cb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP7) (slot (80 * 1260) 39 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `7`, even sector. -/
def evenOutLitP7N19 : ℕ := precomputed% 6400 0xfb49a99909b4ee6a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP7) (slot (80 * 1257) 39 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N19 : oddOut 7 19 = oddOutLitP7N19 ∧
    evenOut 7 19 = evenOutLitP7N19 := by
  have h0 := oddGramNodesP7_spec 38
  have h1 := oddGramNodesP7_spec 39
  have h2 := evenGramNodesP7_spec 38
  have h3 := evenGramNodesP7_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N19 : slot 128 (25 * (25 + 1)) (oddOut 7 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 19) = 1 := by
  rw [gramOutP7N19.1, gramOutP7N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `7`, odd sector, plus the
bias. -/
def oddSumLitP7B4 : ℕ := precomputed% 20800 0xefe05c3bc2c68882
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 16 : ℤ) * pairsWide 650 oddOutLitP7N16)
      ((gramNodeWeight 7 17 : ℤ) * pairsWide 650 oddOutLitP7N17))
      ((gramNodeWeight 7 18 : ℤ) * pairsWide 650 oddOutLitP7N18))
      ((gramNodeWeight 7 19 : ℤ) * pairsWide 650 oddOutLitP7N19))
    (zBias 256 650)))

/-- On panel `7`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP7B4 : (oddSumLitP7B4 : ℤ) =
    (gramNodeWeight 7 16 : ℤ) * pairsWide 650 (oddOut 7 16) +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 650 (oddOut 7 17) +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 650 (oddOut 7 18) +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 650 (oddOut 7 19) + zBias 256 650 := by
  rw [gramOutP7N16.1, gramOutP7N17.1, gramOutP7N18.1, gramOutP7N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `7`, even sector, plus the
bias. -/
def evenSumLitP7B4 : ℕ := precomputed% 12160 0xfff09f3eb02390ea
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 16 : ℤ) * pairsWide 380 evenOutLitP7N16)
      ((gramNodeWeight 7 17 : ℤ) * pairsWide 380 evenOutLitP7N17))
      ((gramNodeWeight 7 18 : ℤ) * pairsWide 380 evenOutLitP7N18))
      ((gramNodeWeight 7 19 : ℤ) * pairsWide 380 evenOutLitP7N19))
    (zBias 256 380)))

/-- On panel `7`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP7B4 : (evenSumLitP7B4 : ℤ) =
    (gramNodeWeight 7 16 : ℤ) * pairsWide 380 (evenOut 7 16) +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 380 (evenOut 7 17) +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 380 (evenOut 7 18) +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 380 (evenOut 7 19) + zBias 256 380 := by
  rw [gramOutP7N16.2, gramOutP7N17.2, gramOutP7N18.2, gramOutP7N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `7`, odd sector. -/
def oddOutLitP7N20 : ℕ := precomputed% 10816 0x00df18d6d4ee48c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP7) (slot (80 * 1260) 41 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `7`, even sector. -/
def evenOutLitP7N20 : ℕ := precomputed% 6400 0x8fe105a5b55b5964
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP7) (slot (80 * 1257) 41 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N20 : oddOut 7 20 = oddOutLitP7N20 ∧
    evenOut 7 20 = evenOutLitP7N20 := by
  have h0 := oddGramNodesP7_spec 40
  have h1 := oddGramNodesP7_spec 41
  have h2 := evenGramNodesP7_spec 40
  have h3 := evenGramNodesP7_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N20 : slot 128 (25 * (25 + 1)) (oddOut 7 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 20) = 1 := by
  rw [gramOutP7N20.1, gramOutP7N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `7`, odd sector. -/
def oddOutLitP7N21 : ℕ := precomputed% 10816 0x7aa986adacc13442
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP7) (slot (80 * 1260) 43 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `7`, even sector. -/
def evenOutLitP7N21 : ℕ := precomputed% 6400 0x9613fb7c8e9722e7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP7) (slot (80 * 1257) 43 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N21 : oddOut 7 21 = oddOutLitP7N21 ∧
    evenOut 7 21 = evenOutLitP7N21 := by
  have h0 := oddGramNodesP7_spec 42
  have h1 := oddGramNodesP7_spec 43
  have h2 := evenGramNodesP7_spec 42
  have h3 := evenGramNodesP7_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N21 : slot 128 (25 * (25 + 1)) (oddOut 7 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 21) = 1 := by
  rw [gramOutP7N21.1, gramOutP7N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `7`, odd sector. -/
def oddOutLitP7N22 : ℕ := precomputed% 10816 0xfd871f6c276faf66
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP7) (slot (80 * 1260) 45 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `7`, even sector. -/
def evenOutLitP7N22 : ℕ := precomputed% 6400 0x3f7bb707c4bdca3e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP7) (slot (80 * 1257) 45 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N22 : oddOut 7 22 = oddOutLitP7N22 ∧
    evenOut 7 22 = evenOutLitP7N22 := by
  have h0 := oddGramNodesP7_spec 44
  have h1 := oddGramNodesP7_spec 45
  have h2 := evenGramNodesP7_spec 44
  have h3 := evenGramNodesP7_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N22 : slot 128 (25 * (25 + 1)) (oddOut 7 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 22) = 1 := by
  rw [gramOutP7N22.1, gramOutP7N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `7`, odd sector. -/
def oddOutLitP7N23 : ℕ := precomputed% 10816 0xe0798852780552d5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 7 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP7) (slot (80 * 1260) 47 oddGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `7`, even sector. -/
def evenOutLitP7N23 : ℕ := precomputed% 6400 0x81b057148eb7f9a1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 7 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP7) (slot (80 * 1257) 47 evenGramNodesP7)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `7` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 7 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP7N23 : oddOut 7 23 = oddOutLitP7N23 ∧
    evenOut 7 23 = evenOutLitP7N23 := by
  have h0 := oddGramNodesP7_spec 46
  have h1 := oddGramNodesP7_spec 47
  have h2 := evenGramNodesP7_spec 46
  have h3 := evenGramNodesP7_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `7`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP7N23 : slot 128 (25 * (25 + 1)) (oddOut 7 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 7 23) = 1 := by
  rw [gramOutP7N23.1, gramOutP7N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `7`, odd sector, plus the
bias. -/
def oddSumLitP7B5 : ℕ := precomputed% 20800 0x1e7386533b48e3b0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 20 : ℤ) * pairsWide 650 oddOutLitP7N20)
      ((gramNodeWeight 7 21 : ℤ) * pairsWide 650 oddOutLitP7N21))
      ((gramNodeWeight 7 22 : ℤ) * pairsWide 650 oddOutLitP7N22))
      ((gramNodeWeight 7 23 : ℤ) * pairsWide 650 oddOutLitP7N23))
    (zBias 256 650)))

/-- On panel `7`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP7B5 : (oddSumLitP7B5 : ℤ) =
    (gramNodeWeight 7 20 : ℤ) * pairsWide 650 (oddOut 7 20) +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 650 (oddOut 7 21) +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 650 (oddOut 7 22) +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 650 (oddOut 7 23) + zBias 256 650 := by
  rw [gramOutP7N20.1, gramOutP7N21.1, gramOutP7N22.1, gramOutP7N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `7`, even sector, plus the
bias. -/
def evenSumLitP7B5 : ℕ := precomputed% 12160 0xa50eb2fbb6d8fc41
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 7 20 : ℤ) * pairsWide 380 evenOutLitP7N20)
      ((gramNodeWeight 7 21 : ℤ) * pairsWide 380 evenOutLitP7N21))
      ((gramNodeWeight 7 22 : ℤ) * pairsWide 380 evenOutLitP7N22))
      ((gramNodeWeight 7 23 : ℤ) * pairsWide 380 evenOutLitP7N23))
    (zBias 256 380)))

/-- On panel `7`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP7B5 : (evenSumLitP7B5 : ℤ) =
    (gramNodeWeight 7 20 : ℤ) * pairsWide 380 (evenOut 7 20) +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 380 (evenOut 7 21) +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 380 (evenOut 7 22) +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 380 (evenOut 7 23) + zBias 256 380 := by
  rw [gramOutP7N20.2, gramOutP7N21.2, gramOutP7N22.2, gramOutP7N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
