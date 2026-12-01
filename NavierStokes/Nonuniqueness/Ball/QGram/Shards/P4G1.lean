/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `4`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `4`, odd sector. -/
def oddOutLitP4N8 : ℕ := precomputed% 10816 0x8f9cdbd2c2da785e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP4) (slot (80 * 1260) 17 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `4`, even sector. -/
def evenOutLitP4N8 : ℕ := precomputed% 6400 0xef7fb1d7cf85f080
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP4) (slot (80 * 1257) 17 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N8 : oddOut 4 8 = oddOutLitP4N8 ∧
    evenOut 4 8 = evenOutLitP4N8 := by
  have h0 := oddGramNodesP4_spec 16
  have h1 := oddGramNodesP4_spec 17
  have h2 := evenGramNodesP4_spec 16
  have h3 := evenGramNodesP4_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N8 : slot 128 (25 * (25 + 1)) (oddOut 4 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 8) = 1 := by
  rw [gramOutP4N8.1, gramOutP4N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `4`, odd sector. -/
def oddOutLitP4N9 : ℕ := precomputed% 10816 0x8344c3ca8edcb697
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP4) (slot (80 * 1260) 19 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `4`, even sector. -/
def evenOutLitP4N9 : ℕ := precomputed% 6400 0x121d5110d74d442a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP4) (slot (80 * 1257) 19 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N9 : oddOut 4 9 = oddOutLitP4N9 ∧
    evenOut 4 9 = evenOutLitP4N9 := by
  have h0 := oddGramNodesP4_spec 18
  have h1 := oddGramNodesP4_spec 19
  have h2 := evenGramNodesP4_spec 18
  have h3 := evenGramNodesP4_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N9 : slot 128 (25 * (25 + 1)) (oddOut 4 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 9) = 1 := by
  rw [gramOutP4N9.1, gramOutP4N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `4`, odd sector. -/
def oddOutLitP4N10 : ℕ := precomputed% 10816 0x474c07a359dd7987
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP4) (slot (80 * 1260) 21 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `4`, even sector. -/
def evenOutLitP4N10 : ℕ := precomputed% 6400 0x839144d2bbe83e1f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP4) (slot (80 * 1257) 21 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N10 : oddOut 4 10 = oddOutLitP4N10 ∧
    evenOut 4 10 = evenOutLitP4N10 := by
  have h0 := oddGramNodesP4_spec 20
  have h1 := oddGramNodesP4_spec 21
  have h2 := evenGramNodesP4_spec 20
  have h3 := evenGramNodesP4_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N10 : slot 128 (25 * (25 + 1)) (oddOut 4 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 10) = 1 := by
  rw [gramOutP4N10.1, gramOutP4N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `4`, odd sector. -/
def oddOutLitP4N11 : ℕ := precomputed% 10816 0x143946e85e3a97c5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP4) (slot (80 * 1260) 23 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `4`, even sector. -/
def evenOutLitP4N11 : ℕ := precomputed% 6400 0x54f40508217b6334
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP4) (slot (80 * 1257) 23 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N11 : oddOut 4 11 = oddOutLitP4N11 ∧
    evenOut 4 11 = evenOutLitP4N11 := by
  have h0 := oddGramNodesP4_spec 22
  have h1 := oddGramNodesP4_spec 23
  have h2 := evenGramNodesP4_spec 22
  have h3 := evenGramNodesP4_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N11 : slot 128 (25 * (25 + 1)) (oddOut 4 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 11) = 1 := by
  rw [gramOutP4N11.1, gramOutP4N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `4`, odd sector, plus the
bias. -/
def oddSumLitP4B2 : ℕ := precomputed% 20800 0x8935f19f40b3618e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 8 : ℤ) * pairsWide 650 oddOutLitP4N8)
      ((gramNodeWeight 4 9 : ℤ) * pairsWide 650 oddOutLitP4N9))
      ((gramNodeWeight 4 10 : ℤ) * pairsWide 650 oddOutLitP4N10))
      ((gramNodeWeight 4 11 : ℤ) * pairsWide 650 oddOutLitP4N11))
    (zBias 256 650)))

/-- On panel `4`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP4B2 : (oddSumLitP4B2 : ℤ) =
    (gramNodeWeight 4 8 : ℤ) * pairsWide 650 (oddOut 4 8) +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 650 (oddOut 4 9) +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 650 (oddOut 4 10) +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 650 (oddOut 4 11) + zBias 256 650 := by
  rw [gramOutP4N8.1, gramOutP4N9.1, gramOutP4N10.1, gramOutP4N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `4`, even sector, plus the
bias. -/
def evenSumLitP4B2 : ℕ := precomputed% 12160 0x5741eeb3a4b698d8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 8 : ℤ) * pairsWide 380 evenOutLitP4N8)
      ((gramNodeWeight 4 9 : ℤ) * pairsWide 380 evenOutLitP4N9))
      ((gramNodeWeight 4 10 : ℤ) * pairsWide 380 evenOutLitP4N10))
      ((gramNodeWeight 4 11 : ℤ) * pairsWide 380 evenOutLitP4N11))
    (zBias 256 380)))

/-- On panel `4`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP4B2 : (evenSumLitP4B2 : ℤ) =
    (gramNodeWeight 4 8 : ℤ) * pairsWide 380 (evenOut 4 8) +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 380 (evenOut 4 9) +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 380 (evenOut 4 10) +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 380 (evenOut 4 11) + zBias 256 380 := by
  rw [gramOutP4N8.2, gramOutP4N9.2, gramOutP4N10.2, gramOutP4N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `4`, odd sector. -/
def oddOutLitP4N12 : ℕ := precomputed% 10816 0xffdd88e2e8969b4f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP4) (slot (80 * 1260) 25 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `4`, even sector. -/
def evenOutLitP4N12 : ℕ := precomputed% 6400 0xcfc982b139acbe1e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP4) (slot (80 * 1257) 25 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N12 : oddOut 4 12 = oddOutLitP4N12 ∧
    evenOut 4 12 = evenOutLitP4N12 := by
  have h0 := oddGramNodesP4_spec 24
  have h1 := oddGramNodesP4_spec 25
  have h2 := evenGramNodesP4_spec 24
  have h3 := evenGramNodesP4_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N12 : slot 128 (25 * (25 + 1)) (oddOut 4 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 12) = 1 := by
  rw [gramOutP4N12.1, gramOutP4N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `4`, odd sector. -/
def oddOutLitP4N13 : ℕ := precomputed% 10816 0x751b0a2fd65cd5af
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP4) (slot (80 * 1260) 27 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `4`, even sector. -/
def evenOutLitP4N13 : ℕ := precomputed% 6400 0xbe5bcf8308a29b22
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP4) (slot (80 * 1257) 27 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N13 : oddOut 4 13 = oddOutLitP4N13 ∧
    evenOut 4 13 = evenOutLitP4N13 := by
  have h0 := oddGramNodesP4_spec 26
  have h1 := oddGramNodesP4_spec 27
  have h2 := evenGramNodesP4_spec 26
  have h3 := evenGramNodesP4_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N13 : slot 128 (25 * (25 + 1)) (oddOut 4 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 13) = 1 := by
  rw [gramOutP4N13.1, gramOutP4N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `4`, odd sector. -/
def oddOutLitP4N14 : ℕ := precomputed% 10816 0x74c628c65a0d373a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP4) (slot (80 * 1260) 29 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `4`, even sector. -/
def evenOutLitP4N14 : ℕ := precomputed% 6400 0x9b20d24a62a03cfe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP4) (slot (80 * 1257) 29 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N14 : oddOut 4 14 = oddOutLitP4N14 ∧
    evenOut 4 14 = evenOutLitP4N14 := by
  have h0 := oddGramNodesP4_spec 28
  have h1 := oddGramNodesP4_spec 29
  have h2 := evenGramNodesP4_spec 28
  have h3 := evenGramNodesP4_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N14 : slot 128 (25 * (25 + 1)) (oddOut 4 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 14) = 1 := by
  rw [gramOutP4N14.1, gramOutP4N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `4`, odd sector. -/
def oddOutLitP4N15 : ℕ := precomputed% 10816 0xa4bb7315a829d89e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 4 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP4) (slot (80 * 1260) 31 oddGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `4`, even sector. -/
def evenOutLitP4N15 : ℕ := precomputed% 6400 0x78a4464fdc0a6cb3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 4 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP4) (slot (80 * 1257) 31 evenGramNodesP4)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `4` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 4 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP4N15 : oddOut 4 15 = oddOutLitP4N15 ∧
    evenOut 4 15 = evenOutLitP4N15 := by
  have h0 := oddGramNodesP4_spec 30
  have h1 := oddGramNodesP4_spec 31
  have h2 := evenGramNodesP4_spec 30
  have h3 := evenGramNodesP4_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `4`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP4N15 : slot 128 (25 * (25 + 1)) (oddOut 4 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 4 15) = 1 := by
  rw [gramOutP4N15.1, gramOutP4N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `4`, odd sector, plus the
bias. -/
def oddSumLitP4B3 : ℕ := precomputed% 20800 0x5121cf4af4ee2ce4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 12 : ℤ) * pairsWide 650 oddOutLitP4N12)
      ((gramNodeWeight 4 13 : ℤ) * pairsWide 650 oddOutLitP4N13))
      ((gramNodeWeight 4 14 : ℤ) * pairsWide 650 oddOutLitP4N14))
      ((gramNodeWeight 4 15 : ℤ) * pairsWide 650 oddOutLitP4N15))
    (zBias 256 650)))

/-- On panel `4`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP4B3 : (oddSumLitP4B3 : ℤ) =
    (gramNodeWeight 4 12 : ℤ) * pairsWide 650 (oddOut 4 12) +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 650 (oddOut 4 13) +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 650 (oddOut 4 14) +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 650 (oddOut 4 15) + zBias 256 650 := by
  rw [gramOutP4N12.1, gramOutP4N13.1, gramOutP4N14.1, gramOutP4N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `4`, even sector, plus the
bias. -/
def evenSumLitP4B3 : ℕ := precomputed% 12160 0xa8ad6a60f0f3d219
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 4 12 : ℤ) * pairsWide 380 evenOutLitP4N12)
      ((gramNodeWeight 4 13 : ℤ) * pairsWide 380 evenOutLitP4N13))
      ((gramNodeWeight 4 14 : ℤ) * pairsWide 380 evenOutLitP4N14))
      ((gramNodeWeight 4 15 : ℤ) * pairsWide 380 evenOutLitP4N15))
    (zBias 256 380)))

/-- On panel `4`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP4B3 : (evenSumLitP4B3 : ℤ) =
    (gramNodeWeight 4 12 : ℤ) * pairsWide 380 (evenOut 4 12) +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 380 (evenOut 4 13) +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 380 (evenOut 4 14) +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 380 (evenOut 4 15) + zBias 256 380 := by
  rw [gramOutP4N12.2, gramOutP4N13.2, gramOutP4N14.2, gramOutP4N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
