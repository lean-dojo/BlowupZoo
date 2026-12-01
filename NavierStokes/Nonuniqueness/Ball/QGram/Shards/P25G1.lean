/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `25`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `25`, odd sector. -/
def oddOutLitP25N8 : ℕ := precomputed% 10816 0x3afbbecc824b72a5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP25) (slot (80 * 1260) 17 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `25`, even sector. -/
def evenOutLitP25N8 : ℕ := precomputed% 6400 0x1f8d5b8f3572e478
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP25) (slot (80 * 1257) 17 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N8 : oddOut 25 8 = oddOutLitP25N8 ∧
    evenOut 25 8 = evenOutLitP25N8 := by
  have h0 := oddGramNodesP25_spec 16
  have h1 := oddGramNodesP25_spec 17
  have h2 := evenGramNodesP25_spec 16
  have h3 := evenGramNodesP25_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N8 : slot 128 (25 * (25 + 1)) (oddOut 25 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 8) = 1 := by
  rw [gramOutP25N8.1, gramOutP25N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `25`, odd sector. -/
def oddOutLitP25N9 : ℕ := precomputed% 10816 0x72f28001735313b7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP25) (slot (80 * 1260) 19 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `25`, even sector. -/
def evenOutLitP25N9 : ℕ := precomputed% 6400 0x960b56160cb24650
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP25) (slot (80 * 1257) 19 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N9 : oddOut 25 9 = oddOutLitP25N9 ∧
    evenOut 25 9 = evenOutLitP25N9 := by
  have h0 := oddGramNodesP25_spec 18
  have h1 := oddGramNodesP25_spec 19
  have h2 := evenGramNodesP25_spec 18
  have h3 := evenGramNodesP25_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N9 : slot 128 (25 * (25 + 1)) (oddOut 25 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 9) = 1 := by
  rw [gramOutP25N9.1, gramOutP25N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `25`, odd sector. -/
def oddOutLitP25N10 : ℕ := precomputed% 10816 0x1a1abd64a1c74c07
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP25) (slot (80 * 1260) 21 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `25`, even sector. -/
def evenOutLitP25N10 : ℕ := precomputed% 6400 0x33628f3114ac20ef
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP25) (slot (80 * 1257) 21 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N10 : oddOut 25 10 = oddOutLitP25N10 ∧
    evenOut 25 10 = evenOutLitP25N10 := by
  have h0 := oddGramNodesP25_spec 20
  have h1 := oddGramNodesP25_spec 21
  have h2 := evenGramNodesP25_spec 20
  have h3 := evenGramNodesP25_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N10 : slot 128 (25 * (25 + 1)) (oddOut 25 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 10) = 1 := by
  rw [gramOutP25N10.1, gramOutP25N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `25`, odd sector. -/
def oddOutLitP25N11 : ℕ := precomputed% 10816 0x73abe3e9ee35727f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP25) (slot (80 * 1260) 23 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `25`, even sector. -/
def evenOutLitP25N11 : ℕ := precomputed% 6400 0x1951f6ea15ab0cbe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP25) (slot (80 * 1257) 23 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N11 : oddOut 25 11 = oddOutLitP25N11 ∧
    evenOut 25 11 = evenOutLitP25N11 := by
  have h0 := oddGramNodesP25_spec 22
  have h1 := oddGramNodesP25_spec 23
  have h2 := evenGramNodesP25_spec 22
  have h3 := evenGramNodesP25_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N11 : slot 128 (25 * (25 + 1)) (oddOut 25 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 11) = 1 := by
  rw [gramOutP25N11.1, gramOutP25N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B2 : ℕ := precomputed% 20800 0xd9263faf318744cb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 8 : ℤ) * pairsWide 650 oddOutLitP25N8)
      ((gramNodeWeight 25 9 : ℤ) * pairsWide 650 oddOutLitP25N9))
      ((gramNodeWeight 25 10 : ℤ) * pairsWide 650 oddOutLitP25N10))
      ((gramNodeWeight 25 11 : ℤ) * pairsWide 650 oddOutLitP25N11))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B2 : (oddSumLitP25B2 : ℤ) =
    (gramNodeWeight 25 8 : ℤ) * pairsWide 650 (oddOut 25 8) +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 650 (oddOut 25 9) +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 650 (oddOut 25 10) +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 650 (oddOut 25 11) + zBias 256 650 := by
  rw [gramOutP25N8.1, gramOutP25N9.1, gramOutP25N10.1, gramOutP25N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B2 : ℕ := precomputed% 12160 0xe14594ccc9d7fb5c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 8 : ℤ) * pairsWide 380 evenOutLitP25N8)
      ((gramNodeWeight 25 9 : ℤ) * pairsWide 380 evenOutLitP25N9))
      ((gramNodeWeight 25 10 : ℤ) * pairsWide 380 evenOutLitP25N10))
      ((gramNodeWeight 25 11 : ℤ) * pairsWide 380 evenOutLitP25N11))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B2 : (evenSumLitP25B2 : ℤ) =
    (gramNodeWeight 25 8 : ℤ) * pairsWide 380 (evenOut 25 8) +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 380 (evenOut 25 9) +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 380 (evenOut 25 10) +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 380 (evenOut 25 11) + zBias 256 380 := by
  rw [gramOutP25N8.2, gramOutP25N9.2, gramOutP25N10.2, gramOutP25N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `25`, odd sector. -/
def oddOutLitP25N12 : ℕ := precomputed% 10816 0x9a04f72eb3fc6ddd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP25) (slot (80 * 1260) 25 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `25`, even sector. -/
def evenOutLitP25N12 : ℕ := precomputed% 6400 0x4b18b0d0a3b6dd6b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP25) (slot (80 * 1257) 25 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N12 : oddOut 25 12 = oddOutLitP25N12 ∧
    evenOut 25 12 = evenOutLitP25N12 := by
  have h0 := oddGramNodesP25_spec 24
  have h1 := oddGramNodesP25_spec 25
  have h2 := evenGramNodesP25_spec 24
  have h3 := evenGramNodesP25_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N12 : slot 128 (25 * (25 + 1)) (oddOut 25 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 12) = 1 := by
  rw [gramOutP25N12.1, gramOutP25N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `25`, odd sector. -/
def oddOutLitP25N13 : ℕ := precomputed% 10816 0xe4e9757811f38c81
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP25) (slot (80 * 1260) 27 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `25`, even sector. -/
def evenOutLitP25N13 : ℕ := precomputed% 6400 0x53d7dd235341bd2f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP25) (slot (80 * 1257) 27 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N13 : oddOut 25 13 = oddOutLitP25N13 ∧
    evenOut 25 13 = evenOutLitP25N13 := by
  have h0 := oddGramNodesP25_spec 26
  have h1 := oddGramNodesP25_spec 27
  have h2 := evenGramNodesP25_spec 26
  have h3 := evenGramNodesP25_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N13 : slot 128 (25 * (25 + 1)) (oddOut 25 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 13) = 1 := by
  rw [gramOutP25N13.1, gramOutP25N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `25`, odd sector. -/
def oddOutLitP25N14 : ℕ := precomputed% 10816 0x283f3549fec29451
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP25) (slot (80 * 1260) 29 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `25`, even sector. -/
def evenOutLitP25N14 : ℕ := precomputed% 6400 0x9630d3af9fef8caa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP25) (slot (80 * 1257) 29 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N14 : oddOut 25 14 = oddOutLitP25N14 ∧
    evenOut 25 14 = evenOutLitP25N14 := by
  have h0 := oddGramNodesP25_spec 28
  have h1 := oddGramNodesP25_spec 29
  have h2 := evenGramNodesP25_spec 28
  have h3 := evenGramNodesP25_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N14 : slot 128 (25 * (25 + 1)) (oddOut 25 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 14) = 1 := by
  rw [gramOutP25N14.1, gramOutP25N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `25`, odd sector. -/
def oddOutLitP25N15 : ℕ := precomputed% 10816 0xce1d330b6e667d06
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP25) (slot (80 * 1260) 31 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `25`, even sector. -/
def evenOutLitP25N15 : ℕ := precomputed% 6400 0xd51f2bb7095056f7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP25) (slot (80 * 1257) 31 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N15 : oddOut 25 15 = oddOutLitP25N15 ∧
    evenOut 25 15 = evenOutLitP25N15 := by
  have h0 := oddGramNodesP25_spec 30
  have h1 := oddGramNodesP25_spec 31
  have h2 := evenGramNodesP25_spec 30
  have h3 := evenGramNodesP25_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N15 : slot 128 (25 * (25 + 1)) (oddOut 25 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 15) = 1 := by
  rw [gramOutP25N15.1, gramOutP25N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B3 : ℕ := precomputed% 20800 0x095ec4a64c6c4f9f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 12 : ℤ) * pairsWide 650 oddOutLitP25N12)
      ((gramNodeWeight 25 13 : ℤ) * pairsWide 650 oddOutLitP25N13))
      ((gramNodeWeight 25 14 : ℤ) * pairsWide 650 oddOutLitP25N14))
      ((gramNodeWeight 25 15 : ℤ) * pairsWide 650 oddOutLitP25N15))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B3 : (oddSumLitP25B3 : ℤ) =
    (gramNodeWeight 25 12 : ℤ) * pairsWide 650 (oddOut 25 12) +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 650 (oddOut 25 13) +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 650 (oddOut 25 14) +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 650 (oddOut 25 15) + zBias 256 650 := by
  rw [gramOutP25N12.1, gramOutP25N13.1, gramOutP25N14.1, gramOutP25N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B3 : ℕ := precomputed% 12160 0x7551a7c112940c0e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 12 : ℤ) * pairsWide 380 evenOutLitP25N12)
      ((gramNodeWeight 25 13 : ℤ) * pairsWide 380 evenOutLitP25N13))
      ((gramNodeWeight 25 14 : ℤ) * pairsWide 380 evenOutLitP25N14))
      ((gramNodeWeight 25 15 : ℤ) * pairsWide 380 evenOutLitP25N15))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B3 : (evenSumLitP25B3 : ℤ) =
    (gramNodeWeight 25 12 : ℤ) * pairsWide 380 (evenOut 25 12) +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 380 (evenOut 25 13) +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 380 (evenOut 25 14) +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 380 (evenOut 25 15) + zBias 256 380 := by
  rw [gramOutP25N12.2, gramOutP25N13.2, gramOutP25N14.2, gramOutP25N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
