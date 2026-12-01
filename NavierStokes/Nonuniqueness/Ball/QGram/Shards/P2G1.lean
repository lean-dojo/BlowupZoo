/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `2`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `2`, odd sector. -/
def oddOutLitP2N8 : ℕ := precomputed% 10816 0xebaa1584d17765fa
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP2) (slot (80 * 1260) 17 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `2`, even sector. -/
def evenOutLitP2N8 : ℕ := precomputed% 6400 0x55c758830e94e853
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP2) (slot (80 * 1257) 17 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N8 : oddOut 2 8 = oddOutLitP2N8 ∧
    evenOut 2 8 = evenOutLitP2N8 := by
  have h0 := oddGramNodesP2_spec 16
  have h1 := oddGramNodesP2_spec 17
  have h2 := evenGramNodesP2_spec 16
  have h3 := evenGramNodesP2_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N8 : slot 128 (25 * (25 + 1)) (oddOut 2 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 8) = 1 := by
  rw [gramOutP2N8.1, gramOutP2N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `2`, odd sector. -/
def oddOutLitP2N9 : ℕ := precomputed% 10816 0xf46b8a8f0aa2eec6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP2) (slot (80 * 1260) 19 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `2`, even sector. -/
def evenOutLitP2N9 : ℕ := precomputed% 6400 0xaf70b8a437acaaaf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP2) (slot (80 * 1257) 19 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N9 : oddOut 2 9 = oddOutLitP2N9 ∧
    evenOut 2 9 = evenOutLitP2N9 := by
  have h0 := oddGramNodesP2_spec 18
  have h1 := oddGramNodesP2_spec 19
  have h2 := evenGramNodesP2_spec 18
  have h3 := evenGramNodesP2_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N9 : slot 128 (25 * (25 + 1)) (oddOut 2 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 9) = 1 := by
  rw [gramOutP2N9.1, gramOutP2N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `2`, odd sector. -/
def oddOutLitP2N10 : ℕ := precomputed% 10816 0xf92289c1b0789627
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP2) (slot (80 * 1260) 21 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `2`, even sector. -/
def evenOutLitP2N10 : ℕ := precomputed% 6400 0x5a74a93ac0fb537b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP2) (slot (80 * 1257) 21 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N10 : oddOut 2 10 = oddOutLitP2N10 ∧
    evenOut 2 10 = evenOutLitP2N10 := by
  have h0 := oddGramNodesP2_spec 20
  have h1 := oddGramNodesP2_spec 21
  have h2 := evenGramNodesP2_spec 20
  have h3 := evenGramNodesP2_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N10 : slot 128 (25 * (25 + 1)) (oddOut 2 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 10) = 1 := by
  rw [gramOutP2N10.1, gramOutP2N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `2`, odd sector. -/
def oddOutLitP2N11 : ℕ := precomputed% 10816 0xdbb0cd32f24b9b34
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP2) (slot (80 * 1260) 23 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `2`, even sector. -/
def evenOutLitP2N11 : ℕ := precomputed% 6400 0xdf183cb20d3248c2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP2) (slot (80 * 1257) 23 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N11 : oddOut 2 11 = oddOutLitP2N11 ∧
    evenOut 2 11 = evenOutLitP2N11 := by
  have h0 := oddGramNodesP2_spec 22
  have h1 := oddGramNodesP2_spec 23
  have h2 := evenGramNodesP2_spec 22
  have h3 := evenGramNodesP2_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N11 : slot 128 (25 * (25 + 1)) (oddOut 2 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 11) = 1 := by
  rw [gramOutP2N11.1, gramOutP2N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `2`, odd sector, plus the
bias. -/
def oddSumLitP2B2 : ℕ := precomputed% 20800 0xc7e8617fc401b277
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 8 : ℤ) * pairsWide 650 oddOutLitP2N8)
      ((gramNodeWeight 2 9 : ℤ) * pairsWide 650 oddOutLitP2N9))
      ((gramNodeWeight 2 10 : ℤ) * pairsWide 650 oddOutLitP2N10))
      ((gramNodeWeight 2 11 : ℤ) * pairsWide 650 oddOutLitP2N11))
    (zBias 256 650)))

/-- On panel `2`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP2B2 : (oddSumLitP2B2 : ℤ) =
    (gramNodeWeight 2 8 : ℤ) * pairsWide 650 (oddOut 2 8) +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 650 (oddOut 2 9) +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 650 (oddOut 2 10) +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 650 (oddOut 2 11) + zBias 256 650 := by
  rw [gramOutP2N8.1, gramOutP2N9.1, gramOutP2N10.1, gramOutP2N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `2`, even sector, plus the
bias. -/
def evenSumLitP2B2 : ℕ := precomputed% 12160 0x28b6e70701d88041
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 8 : ℤ) * pairsWide 380 evenOutLitP2N8)
      ((gramNodeWeight 2 9 : ℤ) * pairsWide 380 evenOutLitP2N9))
      ((gramNodeWeight 2 10 : ℤ) * pairsWide 380 evenOutLitP2N10))
      ((gramNodeWeight 2 11 : ℤ) * pairsWide 380 evenOutLitP2N11))
    (zBias 256 380)))

/-- On panel `2`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP2B2 : (evenSumLitP2B2 : ℤ) =
    (gramNodeWeight 2 8 : ℤ) * pairsWide 380 (evenOut 2 8) +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 380 (evenOut 2 9) +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 380 (evenOut 2 10) +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 380 (evenOut 2 11) + zBias 256 380 := by
  rw [gramOutP2N8.2, gramOutP2N9.2, gramOutP2N10.2, gramOutP2N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `2`, odd sector. -/
def oddOutLitP2N12 : ℕ := precomputed% 10816 0x6be7bd902f2b0bce
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP2) (slot (80 * 1260) 25 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `2`, even sector. -/
def evenOutLitP2N12 : ℕ := precomputed% 6400 0xd0f8de25104fa818
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP2) (slot (80 * 1257) 25 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N12 : oddOut 2 12 = oddOutLitP2N12 ∧
    evenOut 2 12 = evenOutLitP2N12 := by
  have h0 := oddGramNodesP2_spec 24
  have h1 := oddGramNodesP2_spec 25
  have h2 := evenGramNodesP2_spec 24
  have h3 := evenGramNodesP2_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N12 : slot 128 (25 * (25 + 1)) (oddOut 2 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 12) = 1 := by
  rw [gramOutP2N12.1, gramOutP2N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `2`, odd sector. -/
def oddOutLitP2N13 : ℕ := precomputed% 10816 0x0460a10683b84d51
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP2) (slot (80 * 1260) 27 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `2`, even sector. -/
def evenOutLitP2N13 : ℕ := precomputed% 6400 0x71c1daf848d1254c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP2) (slot (80 * 1257) 27 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N13 : oddOut 2 13 = oddOutLitP2N13 ∧
    evenOut 2 13 = evenOutLitP2N13 := by
  have h0 := oddGramNodesP2_spec 26
  have h1 := oddGramNodesP2_spec 27
  have h2 := evenGramNodesP2_spec 26
  have h3 := evenGramNodesP2_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N13 : slot 128 (25 * (25 + 1)) (oddOut 2 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 13) = 1 := by
  rw [gramOutP2N13.1, gramOutP2N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `2`, odd sector. -/
def oddOutLitP2N14 : ℕ := precomputed% 10816 0x7cfede48f580995f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP2) (slot (80 * 1260) 29 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `2`, even sector. -/
def evenOutLitP2N14 : ℕ := precomputed% 6400 0x9e65204dbf9803a3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP2) (slot (80 * 1257) 29 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N14 : oddOut 2 14 = oddOutLitP2N14 ∧
    evenOut 2 14 = evenOutLitP2N14 := by
  have h0 := oddGramNodesP2_spec 28
  have h1 := oddGramNodesP2_spec 29
  have h2 := evenGramNodesP2_spec 28
  have h3 := evenGramNodesP2_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N14 : slot 128 (25 * (25 + 1)) (oddOut 2 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 14) = 1 := by
  rw [gramOutP2N14.1, gramOutP2N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `2`, odd sector. -/
def oddOutLitP2N15 : ℕ := precomputed% 10816 0xe62cb8fa82c63fc8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 2 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP2) (slot (80 * 1260) 31 oddGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `2`, even sector. -/
def evenOutLitP2N15 : ℕ := precomputed% 6400 0xa528f0925099aaa6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 2 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP2) (slot (80 * 1257) 31 evenGramNodesP2)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `2` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 2 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP2N15 : oddOut 2 15 = oddOutLitP2N15 ∧
    evenOut 2 15 = evenOutLitP2N15 := by
  have h0 := oddGramNodesP2_spec 30
  have h1 := oddGramNodesP2_spec 31
  have h2 := evenGramNodesP2_spec 30
  have h3 := evenGramNodesP2_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `2`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP2N15 : slot 128 (25 * (25 + 1)) (oddOut 2 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 2 15) = 1 := by
  rw [gramOutP2N15.1, gramOutP2N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `2`, odd sector, plus the
bias. -/
def oddSumLitP2B3 : ℕ := precomputed% 20800 0x7ea793234be11685
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 12 : ℤ) * pairsWide 650 oddOutLitP2N12)
      ((gramNodeWeight 2 13 : ℤ) * pairsWide 650 oddOutLitP2N13))
      ((gramNodeWeight 2 14 : ℤ) * pairsWide 650 oddOutLitP2N14))
      ((gramNodeWeight 2 15 : ℤ) * pairsWide 650 oddOutLitP2N15))
    (zBias 256 650)))

/-- On panel `2`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP2B3 : (oddSumLitP2B3 : ℤ) =
    (gramNodeWeight 2 12 : ℤ) * pairsWide 650 (oddOut 2 12) +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 650 (oddOut 2 13) +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 650 (oddOut 2 14) +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 650 (oddOut 2 15) + zBias 256 650 := by
  rw [gramOutP2N12.1, gramOutP2N13.1, gramOutP2N14.1, gramOutP2N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `2`, even sector, plus the
bias. -/
def evenSumLitP2B3 : ℕ := precomputed% 12160 0xeda8a9da30ad559b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 2 12 : ℤ) * pairsWide 380 evenOutLitP2N12)
      ((gramNodeWeight 2 13 : ℤ) * pairsWide 380 evenOutLitP2N13))
      ((gramNodeWeight 2 14 : ℤ) * pairsWide 380 evenOutLitP2N14))
      ((gramNodeWeight 2 15 : ℤ) * pairsWide 380 evenOutLitP2N15))
    (zBias 256 380)))

/-- On panel `2`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP2B3 : (evenSumLitP2B3 : ℤ) =
    (gramNodeWeight 2 12 : ℤ) * pairsWide 380 (evenOut 2 12) +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 380 (evenOut 2 13) +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 380 (evenOut 2 14) +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 380 (evenOut 2 15) + zBias 256 380 := by
  rw [gramOutP2N12.2, gramOutP2N13.2, gramOutP2N14.2, gramOutP2N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
