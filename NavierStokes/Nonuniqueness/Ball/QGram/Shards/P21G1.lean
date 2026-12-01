/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `21`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `21`, odd sector. -/
def oddOutLitP21N8 : ℕ := precomputed% 10816 0xd9bd26201012176f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP21) (slot (80 * 1260) 17 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `21`, even sector. -/
def evenOutLitP21N8 : ℕ := precomputed% 6400 0x5f28efd049bc0c05
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP21) (slot (80 * 1257) 17 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N8 : oddOut 21 8 = oddOutLitP21N8 ∧
    evenOut 21 8 = evenOutLitP21N8 := by
  have h0 := oddGramNodesP21_spec 16
  have h1 := oddGramNodesP21_spec 17
  have h2 := evenGramNodesP21_spec 16
  have h3 := evenGramNodesP21_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N8 : slot 128 (25 * (25 + 1)) (oddOut 21 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 8) = 1 := by
  rw [gramOutP21N8.1, gramOutP21N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `21`, odd sector. -/
def oddOutLitP21N9 : ℕ := precomputed% 10816 0xbefcb0bc3ffb1215
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP21) (slot (80 * 1260) 19 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `21`, even sector. -/
def evenOutLitP21N9 : ℕ := precomputed% 6400 0x74a999be85c596e8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP21) (slot (80 * 1257) 19 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N9 : oddOut 21 9 = oddOutLitP21N9 ∧
    evenOut 21 9 = evenOutLitP21N9 := by
  have h0 := oddGramNodesP21_spec 18
  have h1 := oddGramNodesP21_spec 19
  have h2 := evenGramNodesP21_spec 18
  have h3 := evenGramNodesP21_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N9 : slot 128 (25 * (25 + 1)) (oddOut 21 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 9) = 1 := by
  rw [gramOutP21N9.1, gramOutP21N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `21`, odd sector. -/
def oddOutLitP21N10 : ℕ := precomputed% 10816 0x0bca22289154c928
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP21) (slot (80 * 1260) 21 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `21`, even sector. -/
def evenOutLitP21N10 : ℕ := precomputed% 6400 0x39fc5f88685c7beb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP21) (slot (80 * 1257) 21 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N10 : oddOut 21 10 = oddOutLitP21N10 ∧
    evenOut 21 10 = evenOutLitP21N10 := by
  have h0 := oddGramNodesP21_spec 20
  have h1 := oddGramNodesP21_spec 21
  have h2 := evenGramNodesP21_spec 20
  have h3 := evenGramNodesP21_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N10 : slot 128 (25 * (25 + 1)) (oddOut 21 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 10) = 1 := by
  rw [gramOutP21N10.1, gramOutP21N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `21`, odd sector. -/
def oddOutLitP21N11 : ℕ := precomputed% 10816 0x8935534a8551845c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP21) (slot (80 * 1260) 23 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `21`, even sector. -/
def evenOutLitP21N11 : ℕ := precomputed% 6400 0x71a8d45f2c8a61db
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP21) (slot (80 * 1257) 23 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N11 : oddOut 21 11 = oddOutLitP21N11 ∧
    evenOut 21 11 = evenOutLitP21N11 := by
  have h0 := oddGramNodesP21_spec 22
  have h1 := oddGramNodesP21_spec 23
  have h2 := evenGramNodesP21_spec 22
  have h3 := evenGramNodesP21_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N11 : slot 128 (25 * (25 + 1)) (oddOut 21 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 11) = 1 := by
  rw [gramOutP21N11.1, gramOutP21N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `21`, odd sector, plus the
bias. -/
def oddSumLitP21B2 : ℕ := precomputed% 20800 0xf99bf9926e5c787c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 8 : ℤ) * pairsWide 650 oddOutLitP21N8)
      ((gramNodeWeight 21 9 : ℤ) * pairsWide 650 oddOutLitP21N9))
      ((gramNodeWeight 21 10 : ℤ) * pairsWide 650 oddOutLitP21N10))
      ((gramNodeWeight 21 11 : ℤ) * pairsWide 650 oddOutLitP21N11))
    (zBias 256 650)))

/-- On panel `21`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP21B2 : (oddSumLitP21B2 : ℤ) =
    (gramNodeWeight 21 8 : ℤ) * pairsWide 650 (oddOut 21 8) +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 650 (oddOut 21 9) +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 650 (oddOut 21 10) +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 650 (oddOut 21 11) + zBias 256 650 := by
  rw [gramOutP21N8.1, gramOutP21N9.1, gramOutP21N10.1, gramOutP21N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `21`, even sector, plus the
bias. -/
def evenSumLitP21B2 : ℕ := precomputed% 12160 0x4e9ae966b7bd8453
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 8 : ℤ) * pairsWide 380 evenOutLitP21N8)
      ((gramNodeWeight 21 9 : ℤ) * pairsWide 380 evenOutLitP21N9))
      ((gramNodeWeight 21 10 : ℤ) * pairsWide 380 evenOutLitP21N10))
      ((gramNodeWeight 21 11 : ℤ) * pairsWide 380 evenOutLitP21N11))
    (zBias 256 380)))

/-- On panel `21`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP21B2 : (evenSumLitP21B2 : ℤ) =
    (gramNodeWeight 21 8 : ℤ) * pairsWide 380 (evenOut 21 8) +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 380 (evenOut 21 9) +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 380 (evenOut 21 10) +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 380 (evenOut 21 11) + zBias 256 380 := by
  rw [gramOutP21N8.2, gramOutP21N9.2, gramOutP21N10.2, gramOutP21N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `21`, odd sector. -/
def oddOutLitP21N12 : ℕ := precomputed% 10816 0x47914388e0ba48cb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP21) (slot (80 * 1260) 25 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `21`, even sector. -/
def evenOutLitP21N12 : ℕ := precomputed% 6400 0x5ee8913ac9007eb3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP21) (slot (80 * 1257) 25 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N12 : oddOut 21 12 = oddOutLitP21N12 ∧
    evenOut 21 12 = evenOutLitP21N12 := by
  have h0 := oddGramNodesP21_spec 24
  have h1 := oddGramNodesP21_spec 25
  have h2 := evenGramNodesP21_spec 24
  have h3 := evenGramNodesP21_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N12 : slot 128 (25 * (25 + 1)) (oddOut 21 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 12) = 1 := by
  rw [gramOutP21N12.1, gramOutP21N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `21`, odd sector. -/
def oddOutLitP21N13 : ℕ := precomputed% 10816 0x082251a3cc02e974
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP21) (slot (80 * 1260) 27 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `21`, even sector. -/
def evenOutLitP21N13 : ℕ := precomputed% 6400 0xcd2d147695bd13b9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP21) (slot (80 * 1257) 27 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N13 : oddOut 21 13 = oddOutLitP21N13 ∧
    evenOut 21 13 = evenOutLitP21N13 := by
  have h0 := oddGramNodesP21_spec 26
  have h1 := oddGramNodesP21_spec 27
  have h2 := evenGramNodesP21_spec 26
  have h3 := evenGramNodesP21_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N13 : slot 128 (25 * (25 + 1)) (oddOut 21 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 13) = 1 := by
  rw [gramOutP21N13.1, gramOutP21N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `21`, odd sector. -/
def oddOutLitP21N14 : ℕ := precomputed% 10816 0x84ee219ac3b45684
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP21) (slot (80 * 1260) 29 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `21`, even sector. -/
def evenOutLitP21N14 : ℕ := precomputed% 6400 0x8fe5e13f299d9c5a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP21) (slot (80 * 1257) 29 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N14 : oddOut 21 14 = oddOutLitP21N14 ∧
    evenOut 21 14 = evenOutLitP21N14 := by
  have h0 := oddGramNodesP21_spec 28
  have h1 := oddGramNodesP21_spec 29
  have h2 := evenGramNodesP21_spec 28
  have h3 := evenGramNodesP21_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N14 : slot 128 (25 * (25 + 1)) (oddOut 21 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 14) = 1 := by
  rw [gramOutP21N14.1, gramOutP21N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `21`, odd sector. -/
def oddOutLitP21N15 : ℕ := precomputed% 10816 0xba010aa7db3e645b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 21 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP21) (slot (80 * 1260) 31 oddGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `21`, even sector. -/
def evenOutLitP21N15 : ℕ := precomputed% 6400 0x7621c518a378de6e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 21 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP21) (slot (80 * 1257) 31 evenGramNodesP21)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `21` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 21 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP21N15 : oddOut 21 15 = oddOutLitP21N15 ∧
    evenOut 21 15 = evenOutLitP21N15 := by
  have h0 := oddGramNodesP21_spec 30
  have h1 := oddGramNodesP21_spec 31
  have h2 := evenGramNodesP21_spec 30
  have h3 := evenGramNodesP21_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `21`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP21N15 : slot 128 (25 * (25 + 1)) (oddOut 21 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 21 15) = 1 := by
  rw [gramOutP21N15.1, gramOutP21N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `21`, odd sector, plus the
bias. -/
def oddSumLitP21B3 : ℕ := precomputed% 20800 0x0e061ba660231d68
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 12 : ℤ) * pairsWide 650 oddOutLitP21N12)
      ((gramNodeWeight 21 13 : ℤ) * pairsWide 650 oddOutLitP21N13))
      ((gramNodeWeight 21 14 : ℤ) * pairsWide 650 oddOutLitP21N14))
      ((gramNodeWeight 21 15 : ℤ) * pairsWide 650 oddOutLitP21N15))
    (zBias 256 650)))

/-- On panel `21`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP21B3 : (oddSumLitP21B3 : ℤ) =
    (gramNodeWeight 21 12 : ℤ) * pairsWide 650 (oddOut 21 12) +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 650 (oddOut 21 13) +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 650 (oddOut 21 14) +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 650 (oddOut 21 15) + zBias 256 650 := by
  rw [gramOutP21N12.1, gramOutP21N13.1, gramOutP21N14.1, gramOutP21N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `21`, even sector, plus the
bias. -/
def evenSumLitP21B3 : ℕ := precomputed% 12160 0x09c39d4f9c3dd13c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 21 12 : ℤ) * pairsWide 380 evenOutLitP21N12)
      ((gramNodeWeight 21 13 : ℤ) * pairsWide 380 evenOutLitP21N13))
      ((gramNodeWeight 21 14 : ℤ) * pairsWide 380 evenOutLitP21N14))
      ((gramNodeWeight 21 15 : ℤ) * pairsWide 380 evenOutLitP21N15))
    (zBias 256 380)))

/-- On panel `21`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP21B3 : (evenSumLitP21B3 : ℤ) =
    (gramNodeWeight 21 12 : ℤ) * pairsWide 380 (evenOut 21 12) +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 380 (evenOut 21 13) +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 380 (evenOut 21 14) +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 380 (evenOut 21 15) + zBias 256 380 := by
  rw [gramOutP21N12.2, gramOutP21N13.2, gramOutP21N14.2, gramOutP21N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
