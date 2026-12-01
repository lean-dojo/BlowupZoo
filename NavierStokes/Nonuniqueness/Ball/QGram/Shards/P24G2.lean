/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `24`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `24`, odd sector. -/
def oddOutLitP24N16 : ℕ := precomputed% 10816 0xedc00c36cb662a6b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP24) (slot (80 * 1260) 33 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `24`, even sector. -/
def evenOutLitP24N16 : ℕ := precomputed% 6400 0xd3f8b0d2a2925986
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP24) (slot (80 * 1257) 33 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N16 : oddOut 24 16 = oddOutLitP24N16 ∧
    evenOut 24 16 = evenOutLitP24N16 := by
  have h0 := oddGramNodesP24_spec 32
  have h1 := oddGramNodesP24_spec 33
  have h2 := evenGramNodesP24_spec 32
  have h3 := evenGramNodesP24_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N16 : slot 128 (25 * (25 + 1)) (oddOut 24 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 16) = 1 := by
  rw [gramOutP24N16.1, gramOutP24N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `24`, odd sector. -/
def oddOutLitP24N17 : ℕ := precomputed% 10816 0x108caca1912e09e6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP24) (slot (80 * 1260) 35 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `24`, even sector. -/
def evenOutLitP24N17 : ℕ := precomputed% 6400 0x4a0bc4f8283daadf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP24) (slot (80 * 1257) 35 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N17 : oddOut 24 17 = oddOutLitP24N17 ∧
    evenOut 24 17 = evenOutLitP24N17 := by
  have h0 := oddGramNodesP24_spec 34
  have h1 := oddGramNodesP24_spec 35
  have h2 := evenGramNodesP24_spec 34
  have h3 := evenGramNodesP24_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N17 : slot 128 (25 * (25 + 1)) (oddOut 24 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 17) = 1 := by
  rw [gramOutP24N17.1, gramOutP24N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `24`, odd sector. -/
def oddOutLitP24N18 : ℕ := precomputed% 10816 0x588bfc5318a90229
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP24) (slot (80 * 1260) 37 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `24`, even sector. -/
def evenOutLitP24N18 : ℕ := precomputed% 6400 0xbd1a2443953dfcc8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP24) (slot (80 * 1257) 37 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N18 : oddOut 24 18 = oddOutLitP24N18 ∧
    evenOut 24 18 = evenOutLitP24N18 := by
  have h0 := oddGramNodesP24_spec 36
  have h1 := oddGramNodesP24_spec 37
  have h2 := evenGramNodesP24_spec 36
  have h3 := evenGramNodesP24_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N18 : slot 128 (25 * (25 + 1)) (oddOut 24 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 18) = 1 := by
  rw [gramOutP24N18.1, gramOutP24N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `24`, odd sector. -/
def oddOutLitP24N19 : ℕ := precomputed% 10816 0xc06c2bafb96af9b5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP24) (slot (80 * 1260) 39 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `24`, even sector. -/
def evenOutLitP24N19 : ℕ := precomputed% 6400 0x6255a2ec4b46a2f3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP24) (slot (80 * 1257) 39 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N19 : oddOut 24 19 = oddOutLitP24N19 ∧
    evenOut 24 19 = evenOutLitP24N19 := by
  have h0 := oddGramNodesP24_spec 38
  have h1 := oddGramNodesP24_spec 39
  have h2 := evenGramNodesP24_spec 38
  have h3 := evenGramNodesP24_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N19 : slot 128 (25 * (25 + 1)) (oddOut 24 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 19) = 1 := by
  rw [gramOutP24N19.1, gramOutP24N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B4 : ℕ := precomputed% 20800 0x46ac842a3ba43358
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 16 : ℤ) * pairsWide 650 oddOutLitP24N16)
      ((gramNodeWeight 24 17 : ℤ) * pairsWide 650 oddOutLitP24N17))
      ((gramNodeWeight 24 18 : ℤ) * pairsWide 650 oddOutLitP24N18))
      ((gramNodeWeight 24 19 : ℤ) * pairsWide 650 oddOutLitP24N19))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B4 : (oddSumLitP24B4 : ℤ) =
    (gramNodeWeight 24 16 : ℤ) * pairsWide 650 (oddOut 24 16) +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 650 (oddOut 24 17) +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 650 (oddOut 24 18) +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 650 (oddOut 24 19) + zBias 256 650 := by
  rw [gramOutP24N16.1, gramOutP24N17.1, gramOutP24N18.1, gramOutP24N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B4 : ℕ := precomputed% 12160 0xbc8dcbf967d22d33
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 16 : ℤ) * pairsWide 380 evenOutLitP24N16)
      ((gramNodeWeight 24 17 : ℤ) * pairsWide 380 evenOutLitP24N17))
      ((gramNodeWeight 24 18 : ℤ) * pairsWide 380 evenOutLitP24N18))
      ((gramNodeWeight 24 19 : ℤ) * pairsWide 380 evenOutLitP24N19))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B4 : (evenSumLitP24B4 : ℤ) =
    (gramNodeWeight 24 16 : ℤ) * pairsWide 380 (evenOut 24 16) +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 380 (evenOut 24 17) +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 380 (evenOut 24 18) +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 380 (evenOut 24 19) + zBias 256 380 := by
  rw [gramOutP24N16.2, gramOutP24N17.2, gramOutP24N18.2, gramOutP24N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `24`, odd sector. -/
def oddOutLitP24N20 : ℕ := precomputed% 10816 0x062ce0dd7d63ddee
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP24) (slot (80 * 1260) 41 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `24`, even sector. -/
def evenOutLitP24N20 : ℕ := precomputed% 6400 0xdf92ee549ac1968c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP24) (slot (80 * 1257) 41 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N20 : oddOut 24 20 = oddOutLitP24N20 ∧
    evenOut 24 20 = evenOutLitP24N20 := by
  have h0 := oddGramNodesP24_spec 40
  have h1 := oddGramNodesP24_spec 41
  have h2 := evenGramNodesP24_spec 40
  have h3 := evenGramNodesP24_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N20 : slot 128 (25 * (25 + 1)) (oddOut 24 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 20) = 1 := by
  rw [gramOutP24N20.1, gramOutP24N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `24`, odd sector. -/
def oddOutLitP24N21 : ℕ := precomputed% 10816 0x534bcb580d45e5b2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP24) (slot (80 * 1260) 43 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `24`, even sector. -/
def evenOutLitP24N21 : ℕ := precomputed% 6400 0xd35d312c316a5147
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP24) (slot (80 * 1257) 43 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N21 : oddOut 24 21 = oddOutLitP24N21 ∧
    evenOut 24 21 = evenOutLitP24N21 := by
  have h0 := oddGramNodesP24_spec 42
  have h1 := oddGramNodesP24_spec 43
  have h2 := evenGramNodesP24_spec 42
  have h3 := evenGramNodesP24_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N21 : slot 128 (25 * (25 + 1)) (oddOut 24 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 21) = 1 := by
  rw [gramOutP24N21.1, gramOutP24N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `24`, odd sector. -/
def oddOutLitP24N22 : ℕ := precomputed% 10816 0x67c90e18ab2b6b61
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP24) (slot (80 * 1260) 45 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `24`, even sector. -/
def evenOutLitP24N22 : ℕ := precomputed% 6400 0x7533dd670cd951b1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP24) (slot (80 * 1257) 45 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N22 : oddOut 24 22 = oddOutLitP24N22 ∧
    evenOut 24 22 = evenOutLitP24N22 := by
  have h0 := oddGramNodesP24_spec 44
  have h1 := oddGramNodesP24_spec 45
  have h2 := evenGramNodesP24_spec 44
  have h3 := evenGramNodesP24_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N22 : slot 128 (25 * (25 + 1)) (oddOut 24 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 22) = 1 := by
  rw [gramOutP24N22.1, gramOutP24N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `24`, odd sector. -/
def oddOutLitP24N23 : ℕ := precomputed% 10816 0x0786468a73ca8422
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP24) (slot (80 * 1260) 47 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `24`, even sector. -/
def evenOutLitP24N23 : ℕ := precomputed% 6400 0x809166c579f80664
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP24) (slot (80 * 1257) 47 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N23 : oddOut 24 23 = oddOutLitP24N23 ∧
    evenOut 24 23 = evenOutLitP24N23 := by
  have h0 := oddGramNodesP24_spec 46
  have h1 := oddGramNodesP24_spec 47
  have h2 := evenGramNodesP24_spec 46
  have h3 := evenGramNodesP24_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N23 : slot 128 (25 * (25 + 1)) (oddOut 24 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 23) = 1 := by
  rw [gramOutP24N23.1, gramOutP24N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B5 : ℕ := precomputed% 20800 0x690a23e6f182afb8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 20 : ℤ) * pairsWide 650 oddOutLitP24N20)
      ((gramNodeWeight 24 21 : ℤ) * pairsWide 650 oddOutLitP24N21))
      ((gramNodeWeight 24 22 : ℤ) * pairsWide 650 oddOutLitP24N22))
      ((gramNodeWeight 24 23 : ℤ) * pairsWide 650 oddOutLitP24N23))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B5 : (oddSumLitP24B5 : ℤ) =
    (gramNodeWeight 24 20 : ℤ) * pairsWide 650 (oddOut 24 20) +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 650 (oddOut 24 21) +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 650 (oddOut 24 22) +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 650 (oddOut 24 23) + zBias 256 650 := by
  rw [gramOutP24N20.1, gramOutP24N21.1, gramOutP24N22.1, gramOutP24N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B5 : ℕ := precomputed% 12160 0x2780428e5d6f1b50
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 20 : ℤ) * pairsWide 380 evenOutLitP24N20)
      ((gramNodeWeight 24 21 : ℤ) * pairsWide 380 evenOutLitP24N21))
      ((gramNodeWeight 24 22 : ℤ) * pairsWide 380 evenOutLitP24N22))
      ((gramNodeWeight 24 23 : ℤ) * pairsWide 380 evenOutLitP24N23))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B5 : (evenSumLitP24B5 : ℤ) =
    (gramNodeWeight 24 20 : ℤ) * pairsWide 380 (evenOut 24 20) +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 380 (evenOut 24 21) +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 380 (evenOut 24 22) +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 380 (evenOut 24 23) + zBias 256 380 := by
  rw [gramOutP24N20.2, gramOutP24N21.2, gramOutP24N22.2, gramOutP24N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
