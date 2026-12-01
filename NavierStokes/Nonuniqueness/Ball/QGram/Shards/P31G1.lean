/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `31`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `31`, odd sector. -/
def oddOutLitP31N8 : ℕ := precomputed% 10816 0x1340064cb6464bb2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP31) (slot (80 * 1260) 17 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `31`, even sector. -/
def evenOutLitP31N8 : ℕ := precomputed% 6400 0xc16e8744118e0c34
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP31) (slot (80 * 1257) 17 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N8 : oddOut 31 8 = oddOutLitP31N8 ∧
    evenOut 31 8 = evenOutLitP31N8 := by
  have h0 := oddGramNodesP31_spec 16
  have h1 := oddGramNodesP31_spec 17
  have h2 := evenGramNodesP31_spec 16
  have h3 := evenGramNodesP31_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N8 : slot 128 (25 * (25 + 1)) (oddOut 31 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 8) = 1 := by
  rw [gramOutP31N8.1, gramOutP31N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `31`, odd sector. -/
def oddOutLitP31N9 : ℕ := precomputed% 10816 0x9d32e8ddb005b03d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP31) (slot (80 * 1260) 19 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `31`, even sector. -/
def evenOutLitP31N9 : ℕ := precomputed% 6400 0xd67d7c187988e14c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP31) (slot (80 * 1257) 19 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N9 : oddOut 31 9 = oddOutLitP31N9 ∧
    evenOut 31 9 = evenOutLitP31N9 := by
  have h0 := oddGramNodesP31_spec 18
  have h1 := oddGramNodesP31_spec 19
  have h2 := evenGramNodesP31_spec 18
  have h3 := evenGramNodesP31_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N9 : slot 128 (25 * (25 + 1)) (oddOut 31 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 9) = 1 := by
  rw [gramOutP31N9.1, gramOutP31N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `31`, odd sector. -/
def oddOutLitP31N10 : ℕ := precomputed% 10816 0x0030465e363a87a1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP31) (slot (80 * 1260) 21 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `31`, even sector. -/
def evenOutLitP31N10 : ℕ := precomputed% 6400 0x109c5148eb034fab
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP31) (slot (80 * 1257) 21 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N10 : oddOut 31 10 = oddOutLitP31N10 ∧
    evenOut 31 10 = evenOutLitP31N10 := by
  have h0 := oddGramNodesP31_spec 20
  have h1 := oddGramNodesP31_spec 21
  have h2 := evenGramNodesP31_spec 20
  have h3 := evenGramNodesP31_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N10 : slot 128 (25 * (25 + 1)) (oddOut 31 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 10) = 1 := by
  rw [gramOutP31N10.1, gramOutP31N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `31`, odd sector. -/
def oddOutLitP31N11 : ℕ := precomputed% 10816 0xd93bd8840601774f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP31) (slot (80 * 1260) 23 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `31`, even sector. -/
def evenOutLitP31N11 : ℕ := precomputed% 6400 0x9ac4475b794f99c6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP31) (slot (80 * 1257) 23 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N11 : oddOut 31 11 = oddOutLitP31N11 ∧
    evenOut 31 11 = evenOutLitP31N11 := by
  have h0 := oddGramNodesP31_spec 22
  have h1 := oddGramNodesP31_spec 23
  have h2 := evenGramNodesP31_spec 22
  have h3 := evenGramNodesP31_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N11 : slot 128 (25 * (25 + 1)) (oddOut 31 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 11) = 1 := by
  rw [gramOutP31N11.1, gramOutP31N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B2 : ℕ := precomputed% 20800 0xdf598bf07d6f306e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 8 : ℤ) * pairsWide 650 oddOutLitP31N8)
      ((gramNodeWeight 31 9 : ℤ) * pairsWide 650 oddOutLitP31N9))
      ((gramNodeWeight 31 10 : ℤ) * pairsWide 650 oddOutLitP31N10))
      ((gramNodeWeight 31 11 : ℤ) * pairsWide 650 oddOutLitP31N11))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B2 : (oddSumLitP31B2 : ℤ) =
    (gramNodeWeight 31 8 : ℤ) * pairsWide 650 (oddOut 31 8) +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 650 (oddOut 31 9) +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 650 (oddOut 31 10) +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 650 (oddOut 31 11) + zBias 256 650 := by
  rw [gramOutP31N8.1, gramOutP31N9.1, gramOutP31N10.1, gramOutP31N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B2 : ℕ := precomputed% 12160 0xcc9cb80af0601fd0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 8 : ℤ) * pairsWide 380 evenOutLitP31N8)
      ((gramNodeWeight 31 9 : ℤ) * pairsWide 380 evenOutLitP31N9))
      ((gramNodeWeight 31 10 : ℤ) * pairsWide 380 evenOutLitP31N10))
      ((gramNodeWeight 31 11 : ℤ) * pairsWide 380 evenOutLitP31N11))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B2 : (evenSumLitP31B2 : ℤ) =
    (gramNodeWeight 31 8 : ℤ) * pairsWide 380 (evenOut 31 8) +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 380 (evenOut 31 9) +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 380 (evenOut 31 10) +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 380 (evenOut 31 11) + zBias 256 380 := by
  rw [gramOutP31N8.2, gramOutP31N9.2, gramOutP31N10.2, gramOutP31N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `31`, odd sector. -/
def oddOutLitP31N12 : ℕ := precomputed% 10816 0xe8ea532cb01d0505
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP31) (slot (80 * 1260) 25 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `31`, even sector. -/
def evenOutLitP31N12 : ℕ := precomputed% 6400 0x4bd8b61933fac9f0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP31) (slot (80 * 1257) 25 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N12 : oddOut 31 12 = oddOutLitP31N12 ∧
    evenOut 31 12 = evenOutLitP31N12 := by
  have h0 := oddGramNodesP31_spec 24
  have h1 := oddGramNodesP31_spec 25
  have h2 := evenGramNodesP31_spec 24
  have h3 := evenGramNodesP31_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N12 : slot 128 (25 * (25 + 1)) (oddOut 31 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 12) = 1 := by
  rw [gramOutP31N12.1, gramOutP31N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `31`, odd sector. -/
def oddOutLitP31N13 : ℕ := precomputed% 10816 0xcdbc57acbcf54a95
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP31) (slot (80 * 1260) 27 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `31`, even sector. -/
def evenOutLitP31N13 : ℕ := precomputed% 6400 0x426e6c28a29f8e7b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP31) (slot (80 * 1257) 27 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N13 : oddOut 31 13 = oddOutLitP31N13 ∧
    evenOut 31 13 = evenOutLitP31N13 := by
  have h0 := oddGramNodesP31_spec 26
  have h1 := oddGramNodesP31_spec 27
  have h2 := evenGramNodesP31_spec 26
  have h3 := evenGramNodesP31_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N13 : slot 128 (25 * (25 + 1)) (oddOut 31 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 13) = 1 := by
  rw [gramOutP31N13.1, gramOutP31N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `31`, odd sector. -/
def oddOutLitP31N14 : ℕ := precomputed% 10816 0xfde8a096913a98e2
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP31) (slot (80 * 1260) 29 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `31`, even sector. -/
def evenOutLitP31N14 : ℕ := precomputed% 6400 0x0566eb5e6735996f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP31) (slot (80 * 1257) 29 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N14 : oddOut 31 14 = oddOutLitP31N14 ∧
    evenOut 31 14 = evenOutLitP31N14 := by
  have h0 := oddGramNodesP31_spec 28
  have h1 := oddGramNodesP31_spec 29
  have h2 := evenGramNodesP31_spec 28
  have h3 := evenGramNodesP31_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N14 : slot 128 (25 * (25 + 1)) (oddOut 31 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 14) = 1 := by
  rw [gramOutP31N14.1, gramOutP31N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `31`, odd sector. -/
def oddOutLitP31N15 : ℕ := precomputed% 10816 0x1ad6a30d731e5044
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 31 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP31) (slot (80 * 1260) 31 oddGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `31`, even sector. -/
def evenOutLitP31N15 : ℕ := precomputed% 6400 0xec3895fcbed277c5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 31 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP31) (slot (80 * 1257) 31 evenGramNodesP31)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `31` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 31 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP31N15 : oddOut 31 15 = oddOutLitP31N15 ∧
    evenOut 31 15 = evenOutLitP31N15 := by
  have h0 := oddGramNodesP31_spec 30
  have h1 := oddGramNodesP31_spec 31
  have h2 := evenGramNodesP31_spec 30
  have h3 := evenGramNodesP31_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `31`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP31N15 : slot 128 (25 * (25 + 1)) (oddOut 31 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 31 15) = 1 := by
  rw [gramOutP31N15.1, gramOutP31N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `31`, odd sector, plus the
bias. -/
def oddSumLitP31B3 : ℕ := precomputed% 20800 0xf9b1288ba8fcb21c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 12 : ℤ) * pairsWide 650 oddOutLitP31N12)
      ((gramNodeWeight 31 13 : ℤ) * pairsWide 650 oddOutLitP31N13))
      ((gramNodeWeight 31 14 : ℤ) * pairsWide 650 oddOutLitP31N14))
      ((gramNodeWeight 31 15 : ℤ) * pairsWide 650 oddOutLitP31N15))
    (zBias 256 650)))

/-- On panel `31`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP31B3 : (oddSumLitP31B3 : ℤ) =
    (gramNodeWeight 31 12 : ℤ) * pairsWide 650 (oddOut 31 12) +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 650 (oddOut 31 13) +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 650 (oddOut 31 14) +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 650 (oddOut 31 15) + zBias 256 650 := by
  rw [gramOutP31N12.1, gramOutP31N13.1, gramOutP31N14.1, gramOutP31N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `31`, even sector, plus the
bias. -/
def evenSumLitP31B3 : ℕ := precomputed% 12160 0xd7b77365f14910f8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 31 12 : ℤ) * pairsWide 380 evenOutLitP31N12)
      ((gramNodeWeight 31 13 : ℤ) * pairsWide 380 evenOutLitP31N13))
      ((gramNodeWeight 31 14 : ℤ) * pairsWide 380 evenOutLitP31N14))
      ((gramNodeWeight 31 15 : ℤ) * pairsWide 380 evenOutLitP31N15))
    (zBias 256 380)))

/-- On panel `31`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP31B3 : (evenSumLitP31B3 : ℤ) =
    (gramNodeWeight 31 12 : ℤ) * pairsWide 380 (evenOut 31 12) +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 380 (evenOut 31 13) +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 380 (evenOut 31 14) +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 380 (evenOut 31 15) + zBias 256 380 := by
  rw [gramOutP31N12.2, gramOutP31N13.2, gramOutP31N14.2, gramOutP31N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
