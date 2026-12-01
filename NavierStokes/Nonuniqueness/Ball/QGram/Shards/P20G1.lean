/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `20`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `20`, odd sector. -/
def oddOutLitP20N8 : ℕ := precomputed% 10816 0xa4db7bf59d35c2b3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP20) (slot (80 * 1260) 17 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `20`, even sector. -/
def evenOutLitP20N8 : ℕ := precomputed% 6400 0x1a07b7a951dd16cc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP20) (slot (80 * 1257) 17 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N8 : oddOut 20 8 = oddOutLitP20N8 ∧
    evenOut 20 8 = evenOutLitP20N8 := by
  have h0 := oddGramNodesP20_spec 16
  have h1 := oddGramNodesP20_spec 17
  have h2 := evenGramNodesP20_spec 16
  have h3 := evenGramNodesP20_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N8 : slot 128 (25 * (25 + 1)) (oddOut 20 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 8) = 1 := by
  rw [gramOutP20N8.1, gramOutP20N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `20`, odd sector. -/
def oddOutLitP20N9 : ℕ := precomputed% 10816 0x59b5ebe0c6378d51
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP20) (slot (80 * 1260) 19 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `20`, even sector. -/
def evenOutLitP20N9 : ℕ := precomputed% 6400 0xe892e9f18cee5ef8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP20) (slot (80 * 1257) 19 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N9 : oddOut 20 9 = oddOutLitP20N9 ∧
    evenOut 20 9 = evenOutLitP20N9 := by
  have h0 := oddGramNodesP20_spec 18
  have h1 := oddGramNodesP20_spec 19
  have h2 := evenGramNodesP20_spec 18
  have h3 := evenGramNodesP20_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N9 : slot 128 (25 * (25 + 1)) (oddOut 20 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 9) = 1 := by
  rw [gramOutP20N9.1, gramOutP20N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `20`, odd sector. -/
def oddOutLitP20N10 : ℕ := precomputed% 10816 0xa0ea079317d6a727
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP20) (slot (80 * 1260) 21 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `20`, even sector. -/
def evenOutLitP20N10 : ℕ := precomputed% 6400 0xb4d02d7af429e1fb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP20) (slot (80 * 1257) 21 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N10 : oddOut 20 10 = oddOutLitP20N10 ∧
    evenOut 20 10 = evenOutLitP20N10 := by
  have h0 := oddGramNodesP20_spec 20
  have h1 := oddGramNodesP20_spec 21
  have h2 := evenGramNodesP20_spec 20
  have h3 := evenGramNodesP20_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N10 : slot 128 (25 * (25 + 1)) (oddOut 20 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 10) = 1 := by
  rw [gramOutP20N10.1, gramOutP20N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `20`, odd sector. -/
def oddOutLitP20N11 : ℕ := precomputed% 10816 0x6cb6cc6545e5d008
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP20) (slot (80 * 1260) 23 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `20`, even sector. -/
def evenOutLitP20N11 : ℕ := precomputed% 6400 0xa948c9488b8de7d0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP20) (slot (80 * 1257) 23 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N11 : oddOut 20 11 = oddOutLitP20N11 ∧
    evenOut 20 11 = evenOutLitP20N11 := by
  have h0 := oddGramNodesP20_spec 22
  have h1 := oddGramNodesP20_spec 23
  have h2 := evenGramNodesP20_spec 22
  have h3 := evenGramNodesP20_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N11 : slot 128 (25 * (25 + 1)) (oddOut 20 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 11) = 1 := by
  rw [gramOutP20N11.1, gramOutP20N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `20`, odd sector, plus the
bias. -/
def oddSumLitP20B2 : ℕ := precomputed% 20800 0x1f8559754c15afab
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 8 : ℤ) * pairsWide 650 oddOutLitP20N8)
      ((gramNodeWeight 20 9 : ℤ) * pairsWide 650 oddOutLitP20N9))
      ((gramNodeWeight 20 10 : ℤ) * pairsWide 650 oddOutLitP20N10))
      ((gramNodeWeight 20 11 : ℤ) * pairsWide 650 oddOutLitP20N11))
    (zBias 256 650)))

/-- On panel `20`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP20B2 : (oddSumLitP20B2 : ℤ) =
    (gramNodeWeight 20 8 : ℤ) * pairsWide 650 (oddOut 20 8) +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 650 (oddOut 20 9) +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 650 (oddOut 20 10) +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 650 (oddOut 20 11) + zBias 256 650 := by
  rw [gramOutP20N8.1, gramOutP20N9.1, gramOutP20N10.1, gramOutP20N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `20`, even sector, plus the
bias. -/
def evenSumLitP20B2 : ℕ := precomputed% 12160 0x6f034b72b4e20199
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 8 : ℤ) * pairsWide 380 evenOutLitP20N8)
      ((gramNodeWeight 20 9 : ℤ) * pairsWide 380 evenOutLitP20N9))
      ((gramNodeWeight 20 10 : ℤ) * pairsWide 380 evenOutLitP20N10))
      ((gramNodeWeight 20 11 : ℤ) * pairsWide 380 evenOutLitP20N11))
    (zBias 256 380)))

/-- On panel `20`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP20B2 : (evenSumLitP20B2 : ℤ) =
    (gramNodeWeight 20 8 : ℤ) * pairsWide 380 (evenOut 20 8) +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 380 (evenOut 20 9) +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 380 (evenOut 20 10) +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 380 (evenOut 20 11) + zBias 256 380 := by
  rw [gramOutP20N8.2, gramOutP20N9.2, gramOutP20N10.2, gramOutP20N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `20`, odd sector. -/
def oddOutLitP20N12 : ℕ := precomputed% 10816 0x697e45f4f3bf8a34
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP20) (slot (80 * 1260) 25 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `20`, even sector. -/
def evenOutLitP20N12 : ℕ := precomputed% 6400 0x906572127d149153
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP20) (slot (80 * 1257) 25 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N12 : oddOut 20 12 = oddOutLitP20N12 ∧
    evenOut 20 12 = evenOutLitP20N12 := by
  have h0 := oddGramNodesP20_spec 24
  have h1 := oddGramNodesP20_spec 25
  have h2 := evenGramNodesP20_spec 24
  have h3 := evenGramNodesP20_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N12 : slot 128 (25 * (25 + 1)) (oddOut 20 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 12) = 1 := by
  rw [gramOutP20N12.1, gramOutP20N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `20`, odd sector. -/
def oddOutLitP20N13 : ℕ := precomputed% 10816 0x5378ef4c9e428c7b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP20) (slot (80 * 1260) 27 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `20`, even sector. -/
def evenOutLitP20N13 : ℕ := precomputed% 6400 0xb941723458793ef0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP20) (slot (80 * 1257) 27 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N13 : oddOut 20 13 = oddOutLitP20N13 ∧
    evenOut 20 13 = evenOutLitP20N13 := by
  have h0 := oddGramNodesP20_spec 26
  have h1 := oddGramNodesP20_spec 27
  have h2 := evenGramNodesP20_spec 26
  have h3 := evenGramNodesP20_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N13 : slot 128 (25 * (25 + 1)) (oddOut 20 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 13) = 1 := by
  rw [gramOutP20N13.1, gramOutP20N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `20`, odd sector. -/
def oddOutLitP20N14 : ℕ := precomputed% 10816 0xe14e6eb463ccf706
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP20) (slot (80 * 1260) 29 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `20`, even sector. -/
def evenOutLitP20N14 : ℕ := precomputed% 6400 0xcb307487f167d4e5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP20) (slot (80 * 1257) 29 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N14 : oddOut 20 14 = oddOutLitP20N14 ∧
    evenOut 20 14 = evenOutLitP20N14 := by
  have h0 := oddGramNodesP20_spec 28
  have h1 := oddGramNodesP20_spec 29
  have h2 := evenGramNodesP20_spec 28
  have h3 := evenGramNodesP20_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N14 : slot 128 (25 * (25 + 1)) (oddOut 20 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 14) = 1 := by
  rw [gramOutP20N14.1, gramOutP20N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `20`, odd sector. -/
def oddOutLitP20N15 : ℕ := precomputed% 10816 0x43bae6a5df172237
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 20 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP20) (slot (80 * 1260) 31 oddGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `20`, even sector. -/
def evenOutLitP20N15 : ℕ := precomputed% 6400 0x6ddb9b021e5631cf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 20 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP20) (slot (80 * 1257) 31 evenGramNodesP20)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `20` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 20 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP20N15 : oddOut 20 15 = oddOutLitP20N15 ∧
    evenOut 20 15 = evenOutLitP20N15 := by
  have h0 := oddGramNodesP20_spec 30
  have h1 := oddGramNodesP20_spec 31
  have h2 := evenGramNodesP20_spec 30
  have h3 := evenGramNodesP20_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `20`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP20N15 : slot 128 (25 * (25 + 1)) (oddOut 20 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 20 15) = 1 := by
  rw [gramOutP20N15.1, gramOutP20N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `20`, odd sector, plus the
bias. -/
def oddSumLitP20B3 : ℕ := precomputed% 20800 0x6300d1d223f0a40d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 12 : ℤ) * pairsWide 650 oddOutLitP20N12)
      ((gramNodeWeight 20 13 : ℤ) * pairsWide 650 oddOutLitP20N13))
      ((gramNodeWeight 20 14 : ℤ) * pairsWide 650 oddOutLitP20N14))
      ((gramNodeWeight 20 15 : ℤ) * pairsWide 650 oddOutLitP20N15))
    (zBias 256 650)))

/-- On panel `20`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP20B3 : (oddSumLitP20B3 : ℤ) =
    (gramNodeWeight 20 12 : ℤ) * pairsWide 650 (oddOut 20 12) +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 650 (oddOut 20 13) +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 650 (oddOut 20 14) +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 650 (oddOut 20 15) + zBias 256 650 := by
  rw [gramOutP20N12.1, gramOutP20N13.1, gramOutP20N14.1, gramOutP20N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `20`, even sector, plus the
bias. -/
def evenSumLitP20B3 : ℕ := precomputed% 12160 0x14e8223ab39a8f34
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 20 12 : ℤ) * pairsWide 380 evenOutLitP20N12)
      ((gramNodeWeight 20 13 : ℤ) * pairsWide 380 evenOutLitP20N13))
      ((gramNodeWeight 20 14 : ℤ) * pairsWide 380 evenOutLitP20N14))
      ((gramNodeWeight 20 15 : ℤ) * pairsWide 380 evenOutLitP20N15))
    (zBias 256 380)))

/-- On panel `20`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP20B3 : (evenSumLitP20B3 : ℤ) =
    (gramNodeWeight 20 12 : ℤ) * pairsWide 380 (evenOut 20 12) +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 380 (evenOut 20 13) +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 380 (evenOut 20 14) +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 380 (evenOut 20 15) + zBias 256 380 := by
  rw [gramOutP20N12.2, gramOutP20N13.2, gramOutP20N14.2, gramOutP20N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
