/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `23`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `23`, odd sector. -/
def oddOutLitP23N8 : ℕ := precomputed% 10816 0xc4b09c3c9adaada2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP23) (slot (80 * 1260) 17 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `23`, even sector. -/
def evenOutLitP23N8 : ℕ := precomputed% 6400 0x21d63d34be03c0a5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP23) (slot (80 * 1257) 17 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N8 : oddOut 23 8 = oddOutLitP23N8 ∧
    evenOut 23 8 = evenOutLitP23N8 := by
  have h0 := oddGramNodesP23_spec 16
  have h1 := oddGramNodesP23_spec 17
  have h2 := evenGramNodesP23_spec 16
  have h3 := evenGramNodesP23_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N8 : slot 128 (25 * (25 + 1)) (oddOut 23 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 8) = 1 := by
  rw [gramOutP23N8.1, gramOutP23N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `23`, odd sector. -/
def oddOutLitP23N9 : ℕ := precomputed% 10816 0xc674d1621dc26815
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP23) (slot (80 * 1260) 19 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `23`, even sector. -/
def evenOutLitP23N9 : ℕ := precomputed% 6400 0x1eec14abd7ad6411
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP23) (slot (80 * 1257) 19 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N9 : oddOut 23 9 = oddOutLitP23N9 ∧
    evenOut 23 9 = evenOutLitP23N9 := by
  have h0 := oddGramNodesP23_spec 18
  have h1 := oddGramNodesP23_spec 19
  have h2 := evenGramNodesP23_spec 18
  have h3 := evenGramNodesP23_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N9 : slot 128 (25 * (25 + 1)) (oddOut 23 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 9) = 1 := by
  rw [gramOutP23N9.1, gramOutP23N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `23`, odd sector. -/
def oddOutLitP23N10 : ℕ := precomputed% 10816 0x08f37a7b887d467e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP23) (slot (80 * 1260) 21 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `23`, even sector. -/
def evenOutLitP23N10 : ℕ := precomputed% 6400 0x574eebf5e72865d6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP23) (slot (80 * 1257) 21 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N10 : oddOut 23 10 = oddOutLitP23N10 ∧
    evenOut 23 10 = evenOutLitP23N10 := by
  have h0 := oddGramNodesP23_spec 20
  have h1 := oddGramNodesP23_spec 21
  have h2 := evenGramNodesP23_spec 20
  have h3 := evenGramNodesP23_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N10 : slot 128 (25 * (25 + 1)) (oddOut 23 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 10) = 1 := by
  rw [gramOutP23N10.1, gramOutP23N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `23`, odd sector. -/
def oddOutLitP23N11 : ℕ := precomputed% 10816 0xee859c1de8ec2847
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP23) (slot (80 * 1260) 23 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `23`, even sector. -/
def evenOutLitP23N11 : ℕ := precomputed% 6400 0x29e8718c2965a9c4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP23) (slot (80 * 1257) 23 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N11 : oddOut 23 11 = oddOutLitP23N11 ∧
    evenOut 23 11 = evenOutLitP23N11 := by
  have h0 := oddGramNodesP23_spec 22
  have h1 := oddGramNodesP23_spec 23
  have h2 := evenGramNodesP23_spec 22
  have h3 := evenGramNodesP23_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N11 : slot 128 (25 * (25 + 1)) (oddOut 23 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 11) = 1 := by
  rw [gramOutP23N11.1, gramOutP23N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `23`, odd sector, plus the
bias. -/
def oddSumLitP23B2 : ℕ := precomputed% 20800 0x6405b105ce6fcdee
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 8 : ℤ) * pairsWide 650 oddOutLitP23N8)
      ((gramNodeWeight 23 9 : ℤ) * pairsWide 650 oddOutLitP23N9))
      ((gramNodeWeight 23 10 : ℤ) * pairsWide 650 oddOutLitP23N10))
      ((gramNodeWeight 23 11 : ℤ) * pairsWide 650 oddOutLitP23N11))
    (zBias 256 650)))

/-- On panel `23`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP23B2 : (oddSumLitP23B2 : ℤ) =
    (gramNodeWeight 23 8 : ℤ) * pairsWide 650 (oddOut 23 8) +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 650 (oddOut 23 9) +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 650 (oddOut 23 10) +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 650 (oddOut 23 11) + zBias 256 650 := by
  rw [gramOutP23N8.1, gramOutP23N9.1, gramOutP23N10.1, gramOutP23N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `23`, even sector, plus the
bias. -/
def evenSumLitP23B2 : ℕ := precomputed% 12160 0xb7ba392503733616
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 8 : ℤ) * pairsWide 380 evenOutLitP23N8)
      ((gramNodeWeight 23 9 : ℤ) * pairsWide 380 evenOutLitP23N9))
      ((gramNodeWeight 23 10 : ℤ) * pairsWide 380 evenOutLitP23N10))
      ((gramNodeWeight 23 11 : ℤ) * pairsWide 380 evenOutLitP23N11))
    (zBias 256 380)))

/-- On panel `23`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP23B2 : (evenSumLitP23B2 : ℤ) =
    (gramNodeWeight 23 8 : ℤ) * pairsWide 380 (evenOut 23 8) +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 380 (evenOut 23 9) +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 380 (evenOut 23 10) +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 380 (evenOut 23 11) + zBias 256 380 := by
  rw [gramOutP23N8.2, gramOutP23N9.2, gramOutP23N10.2, gramOutP23N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `23`, odd sector. -/
def oddOutLitP23N12 : ℕ := precomputed% 10816 0x395b9bb084548f4e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP23) (slot (80 * 1260) 25 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `23`, even sector. -/
def evenOutLitP23N12 : ℕ := precomputed% 6400 0x77974d667e0e561c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP23) (slot (80 * 1257) 25 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N12 : oddOut 23 12 = oddOutLitP23N12 ∧
    evenOut 23 12 = evenOutLitP23N12 := by
  have h0 := oddGramNodesP23_spec 24
  have h1 := oddGramNodesP23_spec 25
  have h2 := evenGramNodesP23_spec 24
  have h3 := evenGramNodesP23_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N12 : slot 128 (25 * (25 + 1)) (oddOut 23 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 12) = 1 := by
  rw [gramOutP23N12.1, gramOutP23N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `23`, odd sector. -/
def oddOutLitP23N13 : ℕ := precomputed% 10816 0x4a1a85bcd0b59f6d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP23) (slot (80 * 1260) 27 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `23`, even sector. -/
def evenOutLitP23N13 : ℕ := precomputed% 6400 0xd29dd817ede994f9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP23) (slot (80 * 1257) 27 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N13 : oddOut 23 13 = oddOutLitP23N13 ∧
    evenOut 23 13 = evenOutLitP23N13 := by
  have h0 := oddGramNodesP23_spec 26
  have h1 := oddGramNodesP23_spec 27
  have h2 := evenGramNodesP23_spec 26
  have h3 := evenGramNodesP23_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N13 : slot 128 (25 * (25 + 1)) (oddOut 23 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 13) = 1 := by
  rw [gramOutP23N13.1, gramOutP23N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `23`, odd sector. -/
def oddOutLitP23N14 : ℕ := precomputed% 10816 0x8eb05f7562f6d596
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP23) (slot (80 * 1260) 29 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `23`, even sector. -/
def evenOutLitP23N14 : ℕ := precomputed% 6400 0xae04402fc2d36cbb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP23) (slot (80 * 1257) 29 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N14 : oddOut 23 14 = oddOutLitP23N14 ∧
    evenOut 23 14 = evenOutLitP23N14 := by
  have h0 := oddGramNodesP23_spec 28
  have h1 := oddGramNodesP23_spec 29
  have h2 := evenGramNodesP23_spec 28
  have h3 := evenGramNodesP23_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N14 : slot 128 (25 * (25 + 1)) (oddOut 23 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 14) = 1 := by
  rw [gramOutP23N14.1, gramOutP23N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `23`, odd sector. -/
def oddOutLitP23N15 : ℕ := precomputed% 10816 0x546b330cc2566cca
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 23 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP23) (slot (80 * 1260) 31 oddGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `23`, even sector. -/
def evenOutLitP23N15 : ℕ := precomputed% 6400 0x6a9e216801d0df9b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 23 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP23) (slot (80 * 1257) 31 evenGramNodesP23)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `23` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 23 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP23N15 : oddOut 23 15 = oddOutLitP23N15 ∧
    evenOut 23 15 = evenOutLitP23N15 := by
  have h0 := oddGramNodesP23_spec 30
  have h1 := oddGramNodesP23_spec 31
  have h2 := evenGramNodesP23_spec 30
  have h3 := evenGramNodesP23_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `23`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP23N15 : slot 128 (25 * (25 + 1)) (oddOut 23 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 23 15) = 1 := by
  rw [gramOutP23N15.1, gramOutP23N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `23`, odd sector, plus the
bias. -/
def oddSumLitP23B3 : ℕ := precomputed% 20800 0xc8fc94cb9776d5ec
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 12 : ℤ) * pairsWide 650 oddOutLitP23N12)
      ((gramNodeWeight 23 13 : ℤ) * pairsWide 650 oddOutLitP23N13))
      ((gramNodeWeight 23 14 : ℤ) * pairsWide 650 oddOutLitP23N14))
      ((gramNodeWeight 23 15 : ℤ) * pairsWide 650 oddOutLitP23N15))
    (zBias 256 650)))

/-- On panel `23`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP23B3 : (oddSumLitP23B3 : ℤ) =
    (gramNodeWeight 23 12 : ℤ) * pairsWide 650 (oddOut 23 12) +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 650 (oddOut 23 13) +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 650 (oddOut 23 14) +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 650 (oddOut 23 15) + zBias 256 650 := by
  rw [gramOutP23N12.1, gramOutP23N13.1, gramOutP23N14.1, gramOutP23N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `23`, even sector, plus the
bias. -/
def evenSumLitP23B3 : ℕ := precomputed% 12160 0xeacf0687ca077a08
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 23 12 : ℤ) * pairsWide 380 evenOutLitP23N12)
      ((gramNodeWeight 23 13 : ℤ) * pairsWide 380 evenOutLitP23N13))
      ((gramNodeWeight 23 14 : ℤ) * pairsWide 380 evenOutLitP23N14))
      ((gramNodeWeight 23 15 : ℤ) * pairsWide 380 evenOutLitP23N15))
    (zBias 256 380)))

/-- On panel `23`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP23B3 : (evenSumLitP23B3 : ℤ) =
    (gramNodeWeight 23 12 : ℤ) * pairsWide 380 (evenOut 23 12) +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 380 (evenOut 23 13) +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 380 (evenOut 23 14) +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 380 (evenOut 23 15) + zBias 256 380 := by
  rw [gramOutP23N12.2, gramOutP23N13.2, gramOutP23N14.2, gramOutP23N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
