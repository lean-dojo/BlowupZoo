/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP12

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `12`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `12`, odd sector. -/
def oddOutLitP12N16 : ℕ := precomputed% 10816 0xad69af97253afe87
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP12) (slot (80 * 1260) 33 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `12`, even sector. -/
def evenOutLitP12N16 : ℕ := precomputed% 6400 0x950cabc929819857
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP12) (slot (80 * 1257) 33 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N16 : oddOut 12 16 = oddOutLitP12N16 ∧
    evenOut 12 16 = evenOutLitP12N16 := by
  have h0 := oddGramNodesP12_spec 32
  have h1 := oddGramNodesP12_spec 33
  have h2 := evenGramNodesP12_spec 32
  have h3 := evenGramNodesP12_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N16 : slot 128 (25 * (25 + 1)) (oddOut 12 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 16) = 1 := by
  rw [gramOutP12N16.1, gramOutP12N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `12`, odd sector. -/
def oddOutLitP12N17 : ℕ := precomputed% 10816 0xb60419896edd47c5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP12) (slot (80 * 1260) 35 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `12`, even sector. -/
def evenOutLitP12N17 : ℕ := precomputed% 6400 0xbaa5f01a48307b7c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP12) (slot (80 * 1257) 35 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N17 : oddOut 12 17 = oddOutLitP12N17 ∧
    evenOut 12 17 = evenOutLitP12N17 := by
  have h0 := oddGramNodesP12_spec 34
  have h1 := oddGramNodesP12_spec 35
  have h2 := evenGramNodesP12_spec 34
  have h3 := evenGramNodesP12_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N17 : slot 128 (25 * (25 + 1)) (oddOut 12 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 17) = 1 := by
  rw [gramOutP12N17.1, gramOutP12N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `12`, odd sector. -/
def oddOutLitP12N18 : ℕ := precomputed% 10816 0x5eb2e780e3177fd2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP12) (slot (80 * 1260) 37 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `12`, even sector. -/
def evenOutLitP12N18 : ℕ := precomputed% 6400 0x3dbe89ebd032e868
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP12) (slot (80 * 1257) 37 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N18 : oddOut 12 18 = oddOutLitP12N18 ∧
    evenOut 12 18 = evenOutLitP12N18 := by
  have h0 := oddGramNodesP12_spec 36
  have h1 := oddGramNodesP12_spec 37
  have h2 := evenGramNodesP12_spec 36
  have h3 := evenGramNodesP12_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N18 : slot 128 (25 * (25 + 1)) (oddOut 12 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 18) = 1 := by
  rw [gramOutP12N18.1, gramOutP12N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `12`, odd sector. -/
def oddOutLitP12N19 : ℕ := precomputed% 10816 0x6ef6fc0cbb57f6c1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP12) (slot (80 * 1260) 39 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `12`, even sector. -/
def evenOutLitP12N19 : ℕ := precomputed% 6400 0xc6d5bbc776604104
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP12) (slot (80 * 1257) 39 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N19 : oddOut 12 19 = oddOutLitP12N19 ∧
    evenOut 12 19 = evenOutLitP12N19 := by
  have h0 := oddGramNodesP12_spec 38
  have h1 := oddGramNodesP12_spec 39
  have h2 := evenGramNodesP12_spec 38
  have h3 := evenGramNodesP12_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N19 : slot 128 (25 * (25 + 1)) (oddOut 12 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 19) = 1 := by
  rw [gramOutP12N19.1, gramOutP12N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `12`, odd sector, plus the
bias. -/
def oddSumLitP12B4 : ℕ := precomputed% 20800 0xf50cf48c9f5ef5fd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 16 : ℤ) * pairsWide 650 oddOutLitP12N16)
      ((gramNodeWeight 12 17 : ℤ) * pairsWide 650 oddOutLitP12N17))
      ((gramNodeWeight 12 18 : ℤ) * pairsWide 650 oddOutLitP12N18))
      ((gramNodeWeight 12 19 : ℤ) * pairsWide 650 oddOutLitP12N19))
    (zBias 256 650)))

/-- On panel `12`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP12B4 : (oddSumLitP12B4 : ℤ) =
    (gramNodeWeight 12 16 : ℤ) * pairsWide 650 (oddOut 12 16) +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 650 (oddOut 12 17) +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 650 (oddOut 12 18) +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 650 (oddOut 12 19) + zBias 256 650 := by
  rw [gramOutP12N16.1, gramOutP12N17.1, gramOutP12N18.1, gramOutP12N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `12`, even sector, plus the
bias. -/
def evenSumLitP12B4 : ℕ := precomputed% 12160 0xcfe8418911cd3c12
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 16 : ℤ) * pairsWide 380 evenOutLitP12N16)
      ((gramNodeWeight 12 17 : ℤ) * pairsWide 380 evenOutLitP12N17))
      ((gramNodeWeight 12 18 : ℤ) * pairsWide 380 evenOutLitP12N18))
      ((gramNodeWeight 12 19 : ℤ) * pairsWide 380 evenOutLitP12N19))
    (zBias 256 380)))

/-- On panel `12`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP12B4 : (evenSumLitP12B4 : ℤ) =
    (gramNodeWeight 12 16 : ℤ) * pairsWide 380 (evenOut 12 16) +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 380 (evenOut 12 17) +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 380 (evenOut 12 18) +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 380 (evenOut 12 19) + zBias 256 380 := by
  rw [gramOutP12N16.2, gramOutP12N17.2, gramOutP12N18.2, gramOutP12N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `12`, odd sector. -/
def oddOutLitP12N20 : ℕ := precomputed% 10816 0xad30eac53df8f74a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP12) (slot (80 * 1260) 41 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `12`, even sector. -/
def evenOutLitP12N20 : ℕ := precomputed% 6400 0x6916df768bd110df
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP12) (slot (80 * 1257) 41 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N20 : oddOut 12 20 = oddOutLitP12N20 ∧
    evenOut 12 20 = evenOutLitP12N20 := by
  have h0 := oddGramNodesP12_spec 40
  have h1 := oddGramNodesP12_spec 41
  have h2 := evenGramNodesP12_spec 40
  have h3 := evenGramNodesP12_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N20 : slot 128 (25 * (25 + 1)) (oddOut 12 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 20) = 1 := by
  rw [gramOutP12N20.1, gramOutP12N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `12`, odd sector. -/
def oddOutLitP12N21 : ℕ := precomputed% 10816 0xabfaed8e21d780f6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP12) (slot (80 * 1260) 43 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `12`, even sector. -/
def evenOutLitP12N21 : ℕ := precomputed% 6400 0xdc8226aff4ce413d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP12) (slot (80 * 1257) 43 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N21 : oddOut 12 21 = oddOutLitP12N21 ∧
    evenOut 12 21 = evenOutLitP12N21 := by
  have h0 := oddGramNodesP12_spec 42
  have h1 := oddGramNodesP12_spec 43
  have h2 := evenGramNodesP12_spec 42
  have h3 := evenGramNodesP12_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N21 : slot 128 (25 * (25 + 1)) (oddOut 12 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 21) = 1 := by
  rw [gramOutP12N21.1, gramOutP12N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `12`, odd sector. -/
def oddOutLitP12N22 : ℕ := precomputed% 10816 0xac804a8e6c1daf01
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP12) (slot (80 * 1260) 45 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `12`, even sector. -/
def evenOutLitP12N22 : ℕ := precomputed% 6400 0x3341e69dbb66612a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP12) (slot (80 * 1257) 45 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N22 : oddOut 12 22 = oddOutLitP12N22 ∧
    evenOut 12 22 = evenOutLitP12N22 := by
  have h0 := oddGramNodesP12_spec 44
  have h1 := oddGramNodesP12_spec 45
  have h2 := evenGramNodesP12_spec 44
  have h3 := evenGramNodesP12_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N22 : slot 128 (25 * (25 + 1)) (oddOut 12 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 22) = 1 := by
  rw [gramOutP12N22.1, gramOutP12N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `12`, odd sector. -/
def oddOutLitP12N23 : ℕ := precomputed% 10816 0xf1e9d6313a6deb04
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 12 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP12) (slot (80 * 1260) 47 oddGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `12`, even sector. -/
def evenOutLitP12N23 : ℕ := precomputed% 6400 0x916853352312ed22
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 12 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP12) (slot (80 * 1257) 47 evenGramNodesP12)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `12` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 12 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP12N23 : oddOut 12 23 = oddOutLitP12N23 ∧
    evenOut 12 23 = evenOutLitP12N23 := by
  have h0 := oddGramNodesP12_spec 46
  have h1 := oddGramNodesP12_spec 47
  have h2 := evenGramNodesP12_spec 46
  have h3 := evenGramNodesP12_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `12`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP12N23 : slot 128 (25 * (25 + 1)) (oddOut 12 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 12 23) = 1 := by
  rw [gramOutP12N23.1, gramOutP12N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `12`, odd sector, plus the
bias. -/
def oddSumLitP12B5 : ℕ := precomputed% 20800 0x8d4c3488aae226ea
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 20 : ℤ) * pairsWide 650 oddOutLitP12N20)
      ((gramNodeWeight 12 21 : ℤ) * pairsWide 650 oddOutLitP12N21))
      ((gramNodeWeight 12 22 : ℤ) * pairsWide 650 oddOutLitP12N22))
      ((gramNodeWeight 12 23 : ℤ) * pairsWide 650 oddOutLitP12N23))
    (zBias 256 650)))

/-- On panel `12`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP12B5 : (oddSumLitP12B5 : ℤ) =
    (gramNodeWeight 12 20 : ℤ) * pairsWide 650 (oddOut 12 20) +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 650 (oddOut 12 21) +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 650 (oddOut 12 22) +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 650 (oddOut 12 23) + zBias 256 650 := by
  rw [gramOutP12N20.1, gramOutP12N21.1, gramOutP12N22.1, gramOutP12N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `12`, even sector, plus the
bias. -/
def evenSumLitP12B5 : ℕ := precomputed% 12160 0x948e9b0dd64b80bc
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 12 20 : ℤ) * pairsWide 380 evenOutLitP12N20)
      ((gramNodeWeight 12 21 : ℤ) * pairsWide 380 evenOutLitP12N21))
      ((gramNodeWeight 12 22 : ℤ) * pairsWide 380 evenOutLitP12N22))
      ((gramNodeWeight 12 23 : ℤ) * pairsWide 380 evenOutLitP12N23))
    (zBias 256 380)))

/-- On panel `12`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP12B5 : (evenSumLitP12B5 : ℤ) =
    (gramNodeWeight 12 20 : ℤ) * pairsWide 380 (evenOut 12 20) +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 380 (evenOut 12 21) +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 380 (evenOut 12 22) +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 380 (evenOut 12 23) + zBias 256 380 := by
  rw [gramOutP12N20.2, gramOutP12N21.2, gramOutP12N22.2, gramOutP12N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
