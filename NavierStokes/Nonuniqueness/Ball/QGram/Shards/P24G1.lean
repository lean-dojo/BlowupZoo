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
# The Gram kernel at nodes `8`, …, `15` of panel `24`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `24`, odd sector. -/
def oddOutLitP24N8 : ℕ := precomputed% 10816 0x53a3df8e01bf8ef7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP24) (slot (80 * 1260) 17 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `24`, even sector. -/
def evenOutLitP24N8 : ℕ := precomputed% 6400 0x02cf6b991cbe9e34
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP24) (slot (80 * 1257) 17 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N8 : oddOut 24 8 = oddOutLitP24N8 ∧
    evenOut 24 8 = evenOutLitP24N8 := by
  have h0 := oddGramNodesP24_spec 16
  have h1 := oddGramNodesP24_spec 17
  have h2 := evenGramNodesP24_spec 16
  have h3 := evenGramNodesP24_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N8 : slot 128 (25 * (25 + 1)) (oddOut 24 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 8) = 1 := by
  rw [gramOutP24N8.1, gramOutP24N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `24`, odd sector. -/
def oddOutLitP24N9 : ℕ := precomputed% 10816 0x99a58342ee3eea63
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP24) (slot (80 * 1260) 19 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `24`, even sector. -/
def evenOutLitP24N9 : ℕ := precomputed% 6400 0x18d86e6906f2d984
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP24) (slot (80 * 1257) 19 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N9 : oddOut 24 9 = oddOutLitP24N9 ∧
    evenOut 24 9 = evenOutLitP24N9 := by
  have h0 := oddGramNodesP24_spec 18
  have h1 := oddGramNodesP24_spec 19
  have h2 := evenGramNodesP24_spec 18
  have h3 := evenGramNodesP24_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N9 : slot 128 (25 * (25 + 1)) (oddOut 24 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 9) = 1 := by
  rw [gramOutP24N9.1, gramOutP24N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `24`, odd sector. -/
def oddOutLitP24N10 : ℕ := precomputed% 10816 0xc0192e8e3d4f63d0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP24) (slot (80 * 1260) 21 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `24`, even sector. -/
def evenOutLitP24N10 : ℕ := precomputed% 6400 0x2c9585595c9b28f8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP24) (slot (80 * 1257) 21 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N10 : oddOut 24 10 = oddOutLitP24N10 ∧
    evenOut 24 10 = evenOutLitP24N10 := by
  have h0 := oddGramNodesP24_spec 20
  have h1 := oddGramNodesP24_spec 21
  have h2 := evenGramNodesP24_spec 20
  have h3 := evenGramNodesP24_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N10 : slot 128 (25 * (25 + 1)) (oddOut 24 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 10) = 1 := by
  rw [gramOutP24N10.1, gramOutP24N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `24`, odd sector. -/
def oddOutLitP24N11 : ℕ := precomputed% 10816 0xb040f3bb042caf9b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP24) (slot (80 * 1260) 23 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `24`, even sector. -/
def evenOutLitP24N11 : ℕ := precomputed% 6400 0x1515d90e20d1263d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP24) (slot (80 * 1257) 23 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N11 : oddOut 24 11 = oddOutLitP24N11 ∧
    evenOut 24 11 = evenOutLitP24N11 := by
  have h0 := oddGramNodesP24_spec 22
  have h1 := oddGramNodesP24_spec 23
  have h2 := evenGramNodesP24_spec 22
  have h3 := evenGramNodesP24_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N11 : slot 128 (25 * (25 + 1)) (oddOut 24 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 11) = 1 := by
  rw [gramOutP24N11.1, gramOutP24N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B2 : ℕ := precomputed% 20800 0x5ff44e72d9bc4b28
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 8 : ℤ) * pairsWide 650 oddOutLitP24N8)
      ((gramNodeWeight 24 9 : ℤ) * pairsWide 650 oddOutLitP24N9))
      ((gramNodeWeight 24 10 : ℤ) * pairsWide 650 oddOutLitP24N10))
      ((gramNodeWeight 24 11 : ℤ) * pairsWide 650 oddOutLitP24N11))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B2 : (oddSumLitP24B2 : ℤ) =
    (gramNodeWeight 24 8 : ℤ) * pairsWide 650 (oddOut 24 8) +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 650 (oddOut 24 9) +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 650 (oddOut 24 10) +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 650 (oddOut 24 11) + zBias 256 650 := by
  rw [gramOutP24N8.1, gramOutP24N9.1, gramOutP24N10.1, gramOutP24N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B2 : ℕ := precomputed% 12160 0xd4f8bc2badf5d504
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 8 : ℤ) * pairsWide 380 evenOutLitP24N8)
      ((gramNodeWeight 24 9 : ℤ) * pairsWide 380 evenOutLitP24N9))
      ((gramNodeWeight 24 10 : ℤ) * pairsWide 380 evenOutLitP24N10))
      ((gramNodeWeight 24 11 : ℤ) * pairsWide 380 evenOutLitP24N11))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B2 : (evenSumLitP24B2 : ℤ) =
    (gramNodeWeight 24 8 : ℤ) * pairsWide 380 (evenOut 24 8) +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 380 (evenOut 24 9) +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 380 (evenOut 24 10) +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 380 (evenOut 24 11) + zBias 256 380 := by
  rw [gramOutP24N8.2, gramOutP24N9.2, gramOutP24N10.2, gramOutP24N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `24`, odd sector. -/
def oddOutLitP24N12 : ℕ := precomputed% 10816 0x992bc1c4e3e96f7a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP24) (slot (80 * 1260) 25 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `24`, even sector. -/
def evenOutLitP24N12 : ℕ := precomputed% 6400 0x59b3afc5d1e37d96
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP24) (slot (80 * 1257) 25 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N12 : oddOut 24 12 = oddOutLitP24N12 ∧
    evenOut 24 12 = evenOutLitP24N12 := by
  have h0 := oddGramNodesP24_spec 24
  have h1 := oddGramNodesP24_spec 25
  have h2 := evenGramNodesP24_spec 24
  have h3 := evenGramNodesP24_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N12 : slot 128 (25 * (25 + 1)) (oddOut 24 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 12) = 1 := by
  rw [gramOutP24N12.1, gramOutP24N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `24`, odd sector. -/
def oddOutLitP24N13 : ℕ := precomputed% 10816 0x040a85ff0e67bebf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP24) (slot (80 * 1260) 27 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `24`, even sector. -/
def evenOutLitP24N13 : ℕ := precomputed% 6400 0x076c064a75a3c5a9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP24) (slot (80 * 1257) 27 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N13 : oddOut 24 13 = oddOutLitP24N13 ∧
    evenOut 24 13 = evenOutLitP24N13 := by
  have h0 := oddGramNodesP24_spec 26
  have h1 := oddGramNodesP24_spec 27
  have h2 := evenGramNodesP24_spec 26
  have h3 := evenGramNodesP24_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N13 : slot 128 (25 * (25 + 1)) (oddOut 24 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 13) = 1 := by
  rw [gramOutP24N13.1, gramOutP24N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `24`, odd sector. -/
def oddOutLitP24N14 : ℕ := precomputed% 10816 0xc93d364e6d2ddfa6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP24) (slot (80 * 1260) 29 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `24`, even sector. -/
def evenOutLitP24N14 : ℕ := precomputed% 6400 0xc651181d0423cfae
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP24) (slot (80 * 1257) 29 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N14 : oddOut 24 14 = oddOutLitP24N14 ∧
    evenOut 24 14 = evenOutLitP24N14 := by
  have h0 := oddGramNodesP24_spec 28
  have h1 := oddGramNodesP24_spec 29
  have h2 := evenGramNodesP24_spec 28
  have h3 := evenGramNodesP24_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N14 : slot 128 (25 * (25 + 1)) (oddOut 24 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 14) = 1 := by
  rw [gramOutP24N14.1, gramOutP24N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `24`, odd sector. -/
def oddOutLitP24N15 : ℕ := precomputed% 10816 0x665aaa4578ec6b0b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 24 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP24) (slot (80 * 1260) 31 oddGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `24`, even sector. -/
def evenOutLitP24N15 : ℕ := precomputed% 6400 0x175d78085cb6a28b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 24 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP24) (slot (80 * 1257) 31 evenGramNodesP24)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `24` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 24 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP24N15 : oddOut 24 15 = oddOutLitP24N15 ∧
    evenOut 24 15 = evenOutLitP24N15 := by
  have h0 := oddGramNodesP24_spec 30
  have h1 := oddGramNodesP24_spec 31
  have h2 := evenGramNodesP24_spec 30
  have h3 := evenGramNodesP24_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `24`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP24N15 : slot 128 (25 * (25 + 1)) (oddOut 24 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 24 15) = 1 := by
  rw [gramOutP24N15.1, gramOutP24N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `24`, odd sector, plus the
bias. -/
def oddSumLitP24B3 : ℕ := precomputed% 20800 0x80eb43853b3493cd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 12 : ℤ) * pairsWide 650 oddOutLitP24N12)
      ((gramNodeWeight 24 13 : ℤ) * pairsWide 650 oddOutLitP24N13))
      ((gramNodeWeight 24 14 : ℤ) * pairsWide 650 oddOutLitP24N14))
      ((gramNodeWeight 24 15 : ℤ) * pairsWide 650 oddOutLitP24N15))
    (zBias 256 650)))

/-- On panel `24`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP24B3 : (oddSumLitP24B3 : ℤ) =
    (gramNodeWeight 24 12 : ℤ) * pairsWide 650 (oddOut 24 12) +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 650 (oddOut 24 13) +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 650 (oddOut 24 14) +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 650 (oddOut 24 15) + zBias 256 650 := by
  rw [gramOutP24N12.1, gramOutP24N13.1, gramOutP24N14.1, gramOutP24N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `24`, even sector, plus the
bias. -/
def evenSumLitP24B3 : ℕ := precomputed% 12160 0x53aab78f8cd1a0b0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 24 12 : ℤ) * pairsWide 380 evenOutLitP24N12)
      ((gramNodeWeight 24 13 : ℤ) * pairsWide 380 evenOutLitP24N13))
      ((gramNodeWeight 24 14 : ℤ) * pairsWide 380 evenOutLitP24N14))
      ((gramNodeWeight 24 15 : ℤ) * pairsWide 380 evenOutLitP24N15))
    (zBias 256 380)))

/-- On panel `24`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP24B3 : (evenSumLitP24B3 : ℤ) =
    (gramNodeWeight 24 12 : ℤ) * pairsWide 380 (evenOut 24 12) +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 380 (evenOut 24 13) +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 380 (evenOut 24 14) +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 380 (evenOut 24 15) + zBias 256 380 := by
  rw [gramOutP24N12.2, gramOutP24N13.2, gramOutP24N14.2, gramOutP24N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
