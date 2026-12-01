/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP1

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `1`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `1`, odd sector. -/
def oddOutLitP1N8 : ℕ := precomputed% 10816 0x261ed3675ca4427b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP1) (slot (80 * 1260) 17 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `1`, even sector. -/
def evenOutLitP1N8 : ℕ := precomputed% 6400 0xce54094de225b50d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP1) (slot (80 * 1257) 17 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N8 : oddOut 1 8 = oddOutLitP1N8 ∧
    evenOut 1 8 = evenOutLitP1N8 := by
  have h0 := oddGramNodesP1_spec 16
  have h1 := oddGramNodesP1_spec 17
  have h2 := evenGramNodesP1_spec 16
  have h3 := evenGramNodesP1_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N8 : slot 128 (25 * (25 + 1)) (oddOut 1 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 8) = 1 := by
  rw [gramOutP1N8.1, gramOutP1N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `1`, odd sector. -/
def oddOutLitP1N9 : ℕ := precomputed% 10816 0xd910bc77402787c3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP1) (slot (80 * 1260) 19 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `1`, even sector. -/
def evenOutLitP1N9 : ℕ := precomputed% 6400 0xbc5013aabda7587d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP1) (slot (80 * 1257) 19 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N9 : oddOut 1 9 = oddOutLitP1N9 ∧
    evenOut 1 9 = evenOutLitP1N9 := by
  have h0 := oddGramNodesP1_spec 18
  have h1 := oddGramNodesP1_spec 19
  have h2 := evenGramNodesP1_spec 18
  have h3 := evenGramNodesP1_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N9 : slot 128 (25 * (25 + 1)) (oddOut 1 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 9) = 1 := by
  rw [gramOutP1N9.1, gramOutP1N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `1`, odd sector. -/
def oddOutLitP1N10 : ℕ := precomputed% 10816 0x409e59c0ca3678ba
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP1) (slot (80 * 1260) 21 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `1`, even sector. -/
def evenOutLitP1N10 : ℕ := precomputed% 6400 0xd62fcc09b869a554
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP1) (slot (80 * 1257) 21 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N10 : oddOut 1 10 = oddOutLitP1N10 ∧
    evenOut 1 10 = evenOutLitP1N10 := by
  have h0 := oddGramNodesP1_spec 20
  have h1 := oddGramNodesP1_spec 21
  have h2 := evenGramNodesP1_spec 20
  have h3 := evenGramNodesP1_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N10 : slot 128 (25 * (25 + 1)) (oddOut 1 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 10) = 1 := by
  rw [gramOutP1N10.1, gramOutP1N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `1`, odd sector. -/
def oddOutLitP1N11 : ℕ := precomputed% 10816 0x00cd62363942373c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP1) (slot (80 * 1260) 23 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `1`, even sector. -/
def evenOutLitP1N11 : ℕ := precomputed% 6400 0xd7651588fa08c5e2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP1) (slot (80 * 1257) 23 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N11 : oddOut 1 11 = oddOutLitP1N11 ∧
    evenOut 1 11 = evenOutLitP1N11 := by
  have h0 := oddGramNodesP1_spec 22
  have h1 := oddGramNodesP1_spec 23
  have h2 := evenGramNodesP1_spec 22
  have h3 := evenGramNodesP1_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N11 : slot 128 (25 * (25 + 1)) (oddOut 1 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 11) = 1 := by
  rw [gramOutP1N11.1, gramOutP1N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `1`, odd sector, plus the
bias. -/
def oddSumLitP1B2 : ℕ := precomputed% 20800 0x63ef00d502226e93
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 8 : ℤ) * pairsWide 650 oddOutLitP1N8)
      ((gramNodeWeight 1 9 : ℤ) * pairsWide 650 oddOutLitP1N9))
      ((gramNodeWeight 1 10 : ℤ) * pairsWide 650 oddOutLitP1N10))
      ((gramNodeWeight 1 11 : ℤ) * pairsWide 650 oddOutLitP1N11))
    (zBias 256 650)))

/-- On panel `1`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP1B2 : (oddSumLitP1B2 : ℤ) =
    (gramNodeWeight 1 8 : ℤ) * pairsWide 650 (oddOut 1 8) +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 650 (oddOut 1 9) +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 650 (oddOut 1 10) +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 650 (oddOut 1 11) + zBias 256 650 := by
  rw [gramOutP1N8.1, gramOutP1N9.1, gramOutP1N10.1, gramOutP1N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `1`, even sector, plus the
bias. -/
def evenSumLitP1B2 : ℕ := precomputed% 12160 0x17cac9ab41096150
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 8 : ℤ) * pairsWide 380 evenOutLitP1N8)
      ((gramNodeWeight 1 9 : ℤ) * pairsWide 380 evenOutLitP1N9))
      ((gramNodeWeight 1 10 : ℤ) * pairsWide 380 evenOutLitP1N10))
      ((gramNodeWeight 1 11 : ℤ) * pairsWide 380 evenOutLitP1N11))
    (zBias 256 380)))

/-- On panel `1`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP1B2 : (evenSumLitP1B2 : ℤ) =
    (gramNodeWeight 1 8 : ℤ) * pairsWide 380 (evenOut 1 8) +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 380 (evenOut 1 9) +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 380 (evenOut 1 10) +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 380 (evenOut 1 11) + zBias 256 380 := by
  rw [gramOutP1N8.2, gramOutP1N9.2, gramOutP1N10.2, gramOutP1N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `1`, odd sector. -/
def oddOutLitP1N12 : ℕ := precomputed% 10816 0xf0f5b64017b0ead9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP1) (slot (80 * 1260) 25 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `1`, even sector. -/
def evenOutLitP1N12 : ℕ := precomputed% 6400 0x4ff696fbc669f87c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP1) (slot (80 * 1257) 25 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N12 : oddOut 1 12 = oddOutLitP1N12 ∧
    evenOut 1 12 = evenOutLitP1N12 := by
  have h0 := oddGramNodesP1_spec 24
  have h1 := oddGramNodesP1_spec 25
  have h2 := evenGramNodesP1_spec 24
  have h3 := evenGramNodesP1_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N12 : slot 128 (25 * (25 + 1)) (oddOut 1 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 12) = 1 := by
  rw [gramOutP1N12.1, gramOutP1N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `1`, odd sector. -/
def oddOutLitP1N13 : ℕ := precomputed% 10816 0x577dd3b10419f064
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP1) (slot (80 * 1260) 27 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `1`, even sector. -/
def evenOutLitP1N13 : ℕ := precomputed% 6400 0xdd8fdf4938abd6cb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP1) (slot (80 * 1257) 27 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N13 : oddOut 1 13 = oddOutLitP1N13 ∧
    evenOut 1 13 = evenOutLitP1N13 := by
  have h0 := oddGramNodesP1_spec 26
  have h1 := oddGramNodesP1_spec 27
  have h2 := evenGramNodesP1_spec 26
  have h3 := evenGramNodesP1_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N13 : slot 128 (25 * (25 + 1)) (oddOut 1 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 13) = 1 := by
  rw [gramOutP1N13.1, gramOutP1N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `1`, odd sector. -/
def oddOutLitP1N14 : ℕ := precomputed% 10816 0xec2d2b53dba813e1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP1) (slot (80 * 1260) 29 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `1`, even sector. -/
def evenOutLitP1N14 : ℕ := precomputed% 6400 0xf8f55f2bff9a18b9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP1) (slot (80 * 1257) 29 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N14 : oddOut 1 14 = oddOutLitP1N14 ∧
    evenOut 1 14 = evenOutLitP1N14 := by
  have h0 := oddGramNodesP1_spec 28
  have h1 := oddGramNodesP1_spec 29
  have h2 := evenGramNodesP1_spec 28
  have h3 := evenGramNodesP1_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N14 : slot 128 (25 * (25 + 1)) (oddOut 1 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 14) = 1 := by
  rw [gramOutP1N14.1, gramOutP1N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `1`, odd sector. -/
def oddOutLitP1N15 : ℕ := precomputed% 10816 0x3d3f8bd5b54b8883
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 1 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP1) (slot (80 * 1260) 31 oddGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `1`, even sector. -/
def evenOutLitP1N15 : ℕ := precomputed% 6400 0x8bc1ddb7a53f31b1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 1 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP1) (slot (80 * 1257) 31 evenGramNodesP1)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `1` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 1 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP1N15 : oddOut 1 15 = oddOutLitP1N15 ∧
    evenOut 1 15 = evenOutLitP1N15 := by
  have h0 := oddGramNodesP1_spec 30
  have h1 := oddGramNodesP1_spec 31
  have h2 := evenGramNodesP1_spec 30
  have h3 := evenGramNodesP1_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `1`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP1N15 : slot 128 (25 * (25 + 1)) (oddOut 1 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 1 15) = 1 := by
  rw [gramOutP1N15.1, gramOutP1N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `1`, odd sector, plus the
bias. -/
def oddSumLitP1B3 : ℕ := precomputed% 20800 0x5b3836964be4d6b7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 12 : ℤ) * pairsWide 650 oddOutLitP1N12)
      ((gramNodeWeight 1 13 : ℤ) * pairsWide 650 oddOutLitP1N13))
      ((gramNodeWeight 1 14 : ℤ) * pairsWide 650 oddOutLitP1N14))
      ((gramNodeWeight 1 15 : ℤ) * pairsWide 650 oddOutLitP1N15))
    (zBias 256 650)))

/-- On panel `1`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP1B3 : (oddSumLitP1B3 : ℤ) =
    (gramNodeWeight 1 12 : ℤ) * pairsWide 650 (oddOut 1 12) +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 650 (oddOut 1 13) +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 650 (oddOut 1 14) +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 650 (oddOut 1 15) + zBias 256 650 := by
  rw [gramOutP1N12.1, gramOutP1N13.1, gramOutP1N14.1, gramOutP1N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `1`, even sector, plus the
bias. -/
def evenSumLitP1B3 : ℕ := precomputed% 12160 0x2e771d17b772c2aa
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 1 12 : ℤ) * pairsWide 380 evenOutLitP1N12)
      ((gramNodeWeight 1 13 : ℤ) * pairsWide 380 evenOutLitP1N13))
      ((gramNodeWeight 1 14 : ℤ) * pairsWide 380 evenOutLitP1N14))
      ((gramNodeWeight 1 15 : ℤ) * pairsWide 380 evenOutLitP1N15))
    (zBias 256 380)))

/-- On panel `1`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP1B3 : (evenSumLitP1B3 : ℤ) =
    (gramNodeWeight 1 12 : ℤ) * pairsWide 380 (evenOut 1 12) +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 380 (evenOut 1 13) +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 380 (evenOut 1 14) +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 380 (evenOut 1 15) + zBias 256 380 := by
  rw [gramOutP1N12.2, gramOutP1N13.2, gramOutP1N14.2, gramOutP1N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
