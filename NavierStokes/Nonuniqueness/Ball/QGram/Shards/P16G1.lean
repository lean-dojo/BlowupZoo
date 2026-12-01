/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `16`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `16`, odd sector. -/
def oddOutLitP16N8 : ℕ := precomputed% 10816 0x4441abfca53002ea
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP16) (slot (80 * 1260) 17 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `16`, even sector. -/
def evenOutLitP16N8 : ℕ := precomputed% 6400 0x1d3f601ca1a2a464
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP16) (slot (80 * 1257) 17 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N8 : oddOut 16 8 = oddOutLitP16N8 ∧
    evenOut 16 8 = evenOutLitP16N8 := by
  have h0 := oddGramNodesP16_spec 16
  have h1 := oddGramNodesP16_spec 17
  have h2 := evenGramNodesP16_spec 16
  have h3 := evenGramNodesP16_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N8 : slot 128 (25 * (25 + 1)) (oddOut 16 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 8) = 1 := by
  rw [gramOutP16N8.1, gramOutP16N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `16`, odd sector. -/
def oddOutLitP16N9 : ℕ := precomputed% 10816 0xe32b4f456f0ceefc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP16) (slot (80 * 1260) 19 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `16`, even sector. -/
def evenOutLitP16N9 : ℕ := precomputed% 6400 0x555fa74f1b764d08
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP16) (slot (80 * 1257) 19 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N9 : oddOut 16 9 = oddOutLitP16N9 ∧
    evenOut 16 9 = evenOutLitP16N9 := by
  have h0 := oddGramNodesP16_spec 18
  have h1 := oddGramNodesP16_spec 19
  have h2 := evenGramNodesP16_spec 18
  have h3 := evenGramNodesP16_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N9 : slot 128 (25 * (25 + 1)) (oddOut 16 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 9) = 1 := by
  rw [gramOutP16N9.1, gramOutP16N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `16`, odd sector. -/
def oddOutLitP16N10 : ℕ := precomputed% 10816 0x602a42c7ca17a3ff
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP16) (slot (80 * 1260) 21 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `16`, even sector. -/
def evenOutLitP16N10 : ℕ := precomputed% 6400 0xfd86e63f466c9e2a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP16) (slot (80 * 1257) 21 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N10 : oddOut 16 10 = oddOutLitP16N10 ∧
    evenOut 16 10 = evenOutLitP16N10 := by
  have h0 := oddGramNodesP16_spec 20
  have h1 := oddGramNodesP16_spec 21
  have h2 := evenGramNodesP16_spec 20
  have h3 := evenGramNodesP16_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N10 : slot 128 (25 * (25 + 1)) (oddOut 16 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 10) = 1 := by
  rw [gramOutP16N10.1, gramOutP16N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `16`, odd sector. -/
def oddOutLitP16N11 : ℕ := precomputed% 10816 0x39688b3d84d870ae
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP16) (slot (80 * 1260) 23 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `16`, even sector. -/
def evenOutLitP16N11 : ℕ := precomputed% 6400 0x330c47c78c5a02d8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP16) (slot (80 * 1257) 23 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N11 : oddOut 16 11 = oddOutLitP16N11 ∧
    evenOut 16 11 = evenOutLitP16N11 := by
  have h0 := oddGramNodesP16_spec 22
  have h1 := oddGramNodesP16_spec 23
  have h2 := evenGramNodesP16_spec 22
  have h3 := evenGramNodesP16_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N11 : slot 128 (25 * (25 + 1)) (oddOut 16 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 11) = 1 := by
  rw [gramOutP16N11.1, gramOutP16N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B2 : ℕ := precomputed% 20800 0xba6cc94c70701a10
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 8 : ℤ) * pairsWide 650 oddOutLitP16N8)
      ((gramNodeWeight 16 9 : ℤ) * pairsWide 650 oddOutLitP16N9))
      ((gramNodeWeight 16 10 : ℤ) * pairsWide 650 oddOutLitP16N10))
      ((gramNodeWeight 16 11 : ℤ) * pairsWide 650 oddOutLitP16N11))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B2 : (oddSumLitP16B2 : ℤ) =
    (gramNodeWeight 16 8 : ℤ) * pairsWide 650 (oddOut 16 8) +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 650 (oddOut 16 9) +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 650 (oddOut 16 10) +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 650 (oddOut 16 11) + zBias 256 650 := by
  rw [gramOutP16N8.1, gramOutP16N9.1, gramOutP16N10.1, gramOutP16N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B2 : ℕ := precomputed% 12160 0x71171e96c660ceb4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 8 : ℤ) * pairsWide 380 evenOutLitP16N8)
      ((gramNodeWeight 16 9 : ℤ) * pairsWide 380 evenOutLitP16N9))
      ((gramNodeWeight 16 10 : ℤ) * pairsWide 380 evenOutLitP16N10))
      ((gramNodeWeight 16 11 : ℤ) * pairsWide 380 evenOutLitP16N11))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B2 : (evenSumLitP16B2 : ℤ) =
    (gramNodeWeight 16 8 : ℤ) * pairsWide 380 (evenOut 16 8) +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 380 (evenOut 16 9) +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 380 (evenOut 16 10) +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 380 (evenOut 16 11) + zBias 256 380 := by
  rw [gramOutP16N8.2, gramOutP16N9.2, gramOutP16N10.2, gramOutP16N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `16`, odd sector. -/
def oddOutLitP16N12 : ℕ := precomputed% 10816 0xab8ecc51e9db4e58
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP16) (slot (80 * 1260) 25 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `16`, even sector. -/
def evenOutLitP16N12 : ℕ := precomputed% 6400 0x240ea048052c16cb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP16) (slot (80 * 1257) 25 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N12 : oddOut 16 12 = oddOutLitP16N12 ∧
    evenOut 16 12 = evenOutLitP16N12 := by
  have h0 := oddGramNodesP16_spec 24
  have h1 := oddGramNodesP16_spec 25
  have h2 := evenGramNodesP16_spec 24
  have h3 := evenGramNodesP16_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N12 : slot 128 (25 * (25 + 1)) (oddOut 16 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 12) = 1 := by
  rw [gramOutP16N12.1, gramOutP16N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `16`, odd sector. -/
def oddOutLitP16N13 : ℕ := precomputed% 10816 0x2b7694dc70272797
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP16) (slot (80 * 1260) 27 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `16`, even sector. -/
def evenOutLitP16N13 : ℕ := precomputed% 6400 0x96b101e2da8a8e90
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP16) (slot (80 * 1257) 27 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N13 : oddOut 16 13 = oddOutLitP16N13 ∧
    evenOut 16 13 = evenOutLitP16N13 := by
  have h0 := oddGramNodesP16_spec 26
  have h1 := oddGramNodesP16_spec 27
  have h2 := evenGramNodesP16_spec 26
  have h3 := evenGramNodesP16_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N13 : slot 128 (25 * (25 + 1)) (oddOut 16 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 13) = 1 := by
  rw [gramOutP16N13.1, gramOutP16N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `16`, odd sector. -/
def oddOutLitP16N14 : ℕ := precomputed% 10816 0xd8b3fec4be65ba3c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP16) (slot (80 * 1260) 29 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `16`, even sector. -/
def evenOutLitP16N14 : ℕ := precomputed% 6400 0x6d9cc9c85361f217
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP16) (slot (80 * 1257) 29 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N14 : oddOut 16 14 = oddOutLitP16N14 ∧
    evenOut 16 14 = evenOutLitP16N14 := by
  have h0 := oddGramNodesP16_spec 28
  have h1 := oddGramNodesP16_spec 29
  have h2 := evenGramNodesP16_spec 28
  have h3 := evenGramNodesP16_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N14 : slot 128 (25 * (25 + 1)) (oddOut 16 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 14) = 1 := by
  rw [gramOutP16N14.1, gramOutP16N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `16`, odd sector. -/
def oddOutLitP16N15 : ℕ := precomputed% 10816 0xcc24f5b898fa1dec
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP16) (slot (80 * 1260) 31 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `16`, even sector. -/
def evenOutLitP16N15 : ℕ := precomputed% 6400 0xb8fef3fd6cb876d5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP16) (slot (80 * 1257) 31 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N15 : oddOut 16 15 = oddOutLitP16N15 ∧
    evenOut 16 15 = evenOutLitP16N15 := by
  have h0 := oddGramNodesP16_spec 30
  have h1 := oddGramNodesP16_spec 31
  have h2 := evenGramNodesP16_spec 30
  have h3 := evenGramNodesP16_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N15 : slot 128 (25 * (25 + 1)) (oddOut 16 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 15) = 1 := by
  rw [gramOutP16N15.1, gramOutP16N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B3 : ℕ := precomputed% 20800 0xd153b961029c7a90
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 12 : ℤ) * pairsWide 650 oddOutLitP16N12)
      ((gramNodeWeight 16 13 : ℤ) * pairsWide 650 oddOutLitP16N13))
      ((gramNodeWeight 16 14 : ℤ) * pairsWide 650 oddOutLitP16N14))
      ((gramNodeWeight 16 15 : ℤ) * pairsWide 650 oddOutLitP16N15))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B3 : (oddSumLitP16B3 : ℤ) =
    (gramNodeWeight 16 12 : ℤ) * pairsWide 650 (oddOut 16 12) +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 650 (oddOut 16 13) +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 650 (oddOut 16 14) +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 650 (oddOut 16 15) + zBias 256 650 := by
  rw [gramOutP16N12.1, gramOutP16N13.1, gramOutP16N14.1, gramOutP16N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B3 : ℕ := precomputed% 12160 0xb10fa2140a34452b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 12 : ℤ) * pairsWide 380 evenOutLitP16N12)
      ((gramNodeWeight 16 13 : ℤ) * pairsWide 380 evenOutLitP16N13))
      ((gramNodeWeight 16 14 : ℤ) * pairsWide 380 evenOutLitP16N14))
      ((gramNodeWeight 16 15 : ℤ) * pairsWide 380 evenOutLitP16N15))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B3 : (evenSumLitP16B3 : ℤ) =
    (gramNodeWeight 16 12 : ℤ) * pairsWide 380 (evenOut 16 12) +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 380 (evenOut 16 13) +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 380 (evenOut 16 14) +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 380 (evenOut 16 15) + zBias 256 380 := by
  rw [gramOutP16N12.2, gramOutP16N13.2, gramOutP16N14.2, gramOutP16N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
