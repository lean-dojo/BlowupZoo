/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `32`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `32`, odd sector. -/
def oddOutLitP32N8 : ℕ := precomputed% 10816 0x1924cd9bfcfc0b77
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP32) (slot (80 * 1260) 17 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `32`, even sector. -/
def evenOutLitP32N8 : ℕ := precomputed% 6400 0xc76fa2dd3b116661
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP32) (slot (80 * 1257) 17 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N8 : oddOut 32 8 = oddOutLitP32N8 ∧
    evenOut 32 8 = evenOutLitP32N8 := by
  have h0 := oddGramNodesP32_spec 16
  have h1 := oddGramNodesP32_spec 17
  have h2 := evenGramNodesP32_spec 16
  have h3 := evenGramNodesP32_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N8 : slot 128 (25 * (25 + 1)) (oddOut 32 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 8) = 1 := by
  rw [gramOutP32N8.1, gramOutP32N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `32`, odd sector. -/
def oddOutLitP32N9 : ℕ := precomputed% 10816 0xdc6ae139428e20ac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP32) (slot (80 * 1260) 19 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `32`, even sector. -/
def evenOutLitP32N9 : ℕ := precomputed% 6400 0x7038e99cb061315b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP32) (slot (80 * 1257) 19 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N9 : oddOut 32 9 = oddOutLitP32N9 ∧
    evenOut 32 9 = evenOutLitP32N9 := by
  have h0 := oddGramNodesP32_spec 18
  have h1 := oddGramNodesP32_spec 19
  have h2 := evenGramNodesP32_spec 18
  have h3 := evenGramNodesP32_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N9 : slot 128 (25 * (25 + 1)) (oddOut 32 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 9) = 1 := by
  rw [gramOutP32N9.1, gramOutP32N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `32`, odd sector. -/
def oddOutLitP32N10 : ℕ := precomputed% 10816 0x7a564476af13cf80
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP32) (slot (80 * 1260) 21 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `32`, even sector. -/
def evenOutLitP32N10 : ℕ := precomputed% 6400 0x3dce60142b126945
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP32) (slot (80 * 1257) 21 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N10 : oddOut 32 10 = oddOutLitP32N10 ∧
    evenOut 32 10 = evenOutLitP32N10 := by
  have h0 := oddGramNodesP32_spec 20
  have h1 := oddGramNodesP32_spec 21
  have h2 := evenGramNodesP32_spec 20
  have h3 := evenGramNodesP32_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N10 : slot 128 (25 * (25 + 1)) (oddOut 32 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 10) = 1 := by
  rw [gramOutP32N10.1, gramOutP32N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `32`, odd sector. -/
def oddOutLitP32N11 : ℕ := precomputed% 10816 0xaa0e97a5d41ca18f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP32) (slot (80 * 1260) 23 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `32`, even sector. -/
def evenOutLitP32N11 : ℕ := precomputed% 6400 0xdc7b246dc7b0d4c4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP32) (slot (80 * 1257) 23 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N11 : oddOut 32 11 = oddOutLitP32N11 ∧
    evenOut 32 11 = evenOutLitP32N11 := by
  have h0 := oddGramNodesP32_spec 22
  have h1 := oddGramNodesP32_spec 23
  have h2 := evenGramNodesP32_spec 22
  have h3 := evenGramNodesP32_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N11 : slot 128 (25 * (25 + 1)) (oddOut 32 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 11) = 1 := by
  rw [gramOutP32N11.1, gramOutP32N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `32`, odd sector, plus the
bias. -/
def oddSumLitP32B2 : ℕ := precomputed% 20800 0xae76fcb803b92c13
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 8 : ℤ) * pairsWide 650 oddOutLitP32N8)
      ((gramNodeWeight 32 9 : ℤ) * pairsWide 650 oddOutLitP32N9))
      ((gramNodeWeight 32 10 : ℤ) * pairsWide 650 oddOutLitP32N10))
      ((gramNodeWeight 32 11 : ℤ) * pairsWide 650 oddOutLitP32N11))
    (zBias 256 650)))

/-- On panel `32`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP32B2 : (oddSumLitP32B2 : ℤ) =
    (gramNodeWeight 32 8 : ℤ) * pairsWide 650 (oddOut 32 8) +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 650 (oddOut 32 9) +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 650 (oddOut 32 10) +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 650 (oddOut 32 11) + zBias 256 650 := by
  rw [gramOutP32N8.1, gramOutP32N9.1, gramOutP32N10.1, gramOutP32N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `32`, even sector, plus the
bias. -/
def evenSumLitP32B2 : ℕ := precomputed% 12160 0x79cd7852c9c4b0fe
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 8 : ℤ) * pairsWide 380 evenOutLitP32N8)
      ((gramNodeWeight 32 9 : ℤ) * pairsWide 380 evenOutLitP32N9))
      ((gramNodeWeight 32 10 : ℤ) * pairsWide 380 evenOutLitP32N10))
      ((gramNodeWeight 32 11 : ℤ) * pairsWide 380 evenOutLitP32N11))
    (zBias 256 380)))

/-- On panel `32`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP32B2 : (evenSumLitP32B2 : ℤ) =
    (gramNodeWeight 32 8 : ℤ) * pairsWide 380 (evenOut 32 8) +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 380 (evenOut 32 9) +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 380 (evenOut 32 10) +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 380 (evenOut 32 11) + zBias 256 380 := by
  rw [gramOutP32N8.2, gramOutP32N9.2, gramOutP32N10.2, gramOutP32N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `32`, odd sector. -/
def oddOutLitP32N12 : ℕ := precomputed% 10816 0xc066c5f1d55a1a0b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP32) (slot (80 * 1260) 25 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `32`, even sector. -/
def evenOutLitP32N12 : ℕ := precomputed% 6400 0x0fbfb236fa1801f7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP32) (slot (80 * 1257) 25 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N12 : oddOut 32 12 = oddOutLitP32N12 ∧
    evenOut 32 12 = evenOutLitP32N12 := by
  have h0 := oddGramNodesP32_spec 24
  have h1 := oddGramNodesP32_spec 25
  have h2 := evenGramNodesP32_spec 24
  have h3 := evenGramNodesP32_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N12 : slot 128 (25 * (25 + 1)) (oddOut 32 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 12) = 1 := by
  rw [gramOutP32N12.1, gramOutP32N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `32`, odd sector. -/
def oddOutLitP32N13 : ℕ := precomputed% 10816 0x52542786fded4686
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP32) (slot (80 * 1260) 27 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `32`, even sector. -/
def evenOutLitP32N13 : ℕ := precomputed% 6400 0x1f88d7755ed8e023
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP32) (slot (80 * 1257) 27 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N13 : oddOut 32 13 = oddOutLitP32N13 ∧
    evenOut 32 13 = evenOutLitP32N13 := by
  have h0 := oddGramNodesP32_spec 26
  have h1 := oddGramNodesP32_spec 27
  have h2 := evenGramNodesP32_spec 26
  have h3 := evenGramNodesP32_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N13 : slot 128 (25 * (25 + 1)) (oddOut 32 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 13) = 1 := by
  rw [gramOutP32N13.1, gramOutP32N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `32`, odd sector. -/
def oddOutLitP32N14 : ℕ := precomputed% 10816 0x616739fd554266b9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP32) (slot (80 * 1260) 29 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `32`, even sector. -/
def evenOutLitP32N14 : ℕ := precomputed% 6400 0xf5c3c7ffdd370636
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP32) (slot (80 * 1257) 29 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N14 : oddOut 32 14 = oddOutLitP32N14 ∧
    evenOut 32 14 = evenOutLitP32N14 := by
  have h0 := oddGramNodesP32_spec 28
  have h1 := oddGramNodesP32_spec 29
  have h2 := evenGramNodesP32_spec 28
  have h3 := evenGramNodesP32_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N14 : slot 128 (25 * (25 + 1)) (oddOut 32 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 14) = 1 := by
  rw [gramOutP32N14.1, gramOutP32N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `32`, odd sector. -/
def oddOutLitP32N15 : ℕ := precomputed% 10816 0xa5033cc978b38c51
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 32 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP32) (slot (80 * 1260) 31 oddGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `32`, even sector. -/
def evenOutLitP32N15 : ℕ := precomputed% 6400 0xba07c6b0b5aae9b3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 32 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP32) (slot (80 * 1257) 31 evenGramNodesP32)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `32` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 32 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP32N15 : oddOut 32 15 = oddOutLitP32N15 ∧
    evenOut 32 15 = evenOutLitP32N15 := by
  have h0 := oddGramNodesP32_spec 30
  have h1 := oddGramNodesP32_spec 31
  have h2 := evenGramNodesP32_spec 30
  have h3 := evenGramNodesP32_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `32`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP32N15 : slot 128 (25 * (25 + 1)) (oddOut 32 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 32 15) = 1 := by
  rw [gramOutP32N15.1, gramOutP32N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `32`, odd sector, plus the
bias. -/
def oddSumLitP32B3 : ℕ := precomputed% 20800 0x149af51447acb8ef
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 12 : ℤ) * pairsWide 650 oddOutLitP32N12)
      ((gramNodeWeight 32 13 : ℤ) * pairsWide 650 oddOutLitP32N13))
      ((gramNodeWeight 32 14 : ℤ) * pairsWide 650 oddOutLitP32N14))
      ((gramNodeWeight 32 15 : ℤ) * pairsWide 650 oddOutLitP32N15))
    (zBias 256 650)))

/-- On panel `32`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP32B3 : (oddSumLitP32B3 : ℤ) =
    (gramNodeWeight 32 12 : ℤ) * pairsWide 650 (oddOut 32 12) +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 650 (oddOut 32 13) +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 650 (oddOut 32 14) +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 650 (oddOut 32 15) + zBias 256 650 := by
  rw [gramOutP32N12.1, gramOutP32N13.1, gramOutP32N14.1, gramOutP32N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `32`, even sector, plus the
bias. -/
def evenSumLitP32B3 : ℕ := precomputed% 12160 0x11bb7dd5f7e0c204
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 32 12 : ℤ) * pairsWide 380 evenOutLitP32N12)
      ((gramNodeWeight 32 13 : ℤ) * pairsWide 380 evenOutLitP32N13))
      ((gramNodeWeight 32 14 : ℤ) * pairsWide 380 evenOutLitP32N14))
      ((gramNodeWeight 32 15 : ℤ) * pairsWide 380 evenOutLitP32N15))
    (zBias 256 380)))

/-- On panel `32`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP32B3 : (evenSumLitP32B3 : ℤ) =
    (gramNodeWeight 32 12 : ℤ) * pairsWide 380 (evenOut 32 12) +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 380 (evenOut 32 13) +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 380 (evenOut 32 14) +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 380 (evenOut 32 15) + zBias 256 380 := by
  rw [gramOutP32N12.2, gramOutP32N13.2, gramOutP32N14.2, gramOutP32N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
