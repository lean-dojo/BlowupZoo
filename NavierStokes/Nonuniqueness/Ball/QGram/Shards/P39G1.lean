/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `39`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `39`, odd sector. -/
def oddOutLitP39N8 : ℕ := precomputed% 10816 0x4008e5ecc3e09aa5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP39) (slot (80 * 1260) 17 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `39`, even sector. -/
def evenOutLitP39N8 : ℕ := precomputed% 6400 0x7c4a78c286f60f79
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP39) (slot (80 * 1257) 17 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N8 : oddOut 39 8 = oddOutLitP39N8 ∧
    evenOut 39 8 = evenOutLitP39N8 := by
  have h0 := oddGramNodesP39_spec 16
  have h1 := oddGramNodesP39_spec 17
  have h2 := evenGramNodesP39_spec 16
  have h3 := evenGramNodesP39_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N8 : slot 128 (25 * (25 + 1)) (oddOut 39 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 8) = 1 := by
  rw [gramOutP39N8.1, gramOutP39N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `39`, odd sector. -/
def oddOutLitP39N9 : ℕ := precomputed% 10816 0x20a8d8c650c2c2df
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP39) (slot (80 * 1260) 19 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `39`, even sector. -/
def evenOutLitP39N9 : ℕ := precomputed% 6400 0x8e983d88b53813cc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP39) (slot (80 * 1257) 19 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N9 : oddOut 39 9 = oddOutLitP39N9 ∧
    evenOut 39 9 = evenOutLitP39N9 := by
  have h0 := oddGramNodesP39_spec 18
  have h1 := oddGramNodesP39_spec 19
  have h2 := evenGramNodesP39_spec 18
  have h3 := evenGramNodesP39_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N9 : slot 128 (25 * (25 + 1)) (oddOut 39 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 9) = 1 := by
  rw [gramOutP39N9.1, gramOutP39N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `39`, odd sector. -/
def oddOutLitP39N10 : ℕ := precomputed% 10816 0x4e938670774215a5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP39) (slot (80 * 1260) 21 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `39`, even sector. -/
def evenOutLitP39N10 : ℕ := precomputed% 6400 0x43c29e334b71185a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP39) (slot (80 * 1257) 21 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N10 : oddOut 39 10 = oddOutLitP39N10 ∧
    evenOut 39 10 = evenOutLitP39N10 := by
  have h0 := oddGramNodesP39_spec 20
  have h1 := oddGramNodesP39_spec 21
  have h2 := evenGramNodesP39_spec 20
  have h3 := evenGramNodesP39_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N10 : slot 128 (25 * (25 + 1)) (oddOut 39 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 10) = 1 := by
  rw [gramOutP39N10.1, gramOutP39N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `39`, odd sector. -/
def oddOutLitP39N11 : ℕ := precomputed% 10816 0xfd8d1bb9e4e7e0f8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP39) (slot (80 * 1260) 23 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `39`, even sector. -/
def evenOutLitP39N11 : ℕ := precomputed% 6400 0x36ebd81053efb90e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP39) (slot (80 * 1257) 23 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N11 : oddOut 39 11 = oddOutLitP39N11 ∧
    evenOut 39 11 = evenOutLitP39N11 := by
  have h0 := oddGramNodesP39_spec 22
  have h1 := oddGramNodesP39_spec 23
  have h2 := evenGramNodesP39_spec 22
  have h3 := evenGramNodesP39_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N11 : slot 128 (25 * (25 + 1)) (oddOut 39 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 11) = 1 := by
  rw [gramOutP39N11.1, gramOutP39N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B2 : ℕ := precomputed% 20800 0x8bd12eb6c5562f99
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 8 : ℤ) * pairsWide 650 oddOutLitP39N8)
      ((gramNodeWeight 39 9 : ℤ) * pairsWide 650 oddOutLitP39N9))
      ((gramNodeWeight 39 10 : ℤ) * pairsWide 650 oddOutLitP39N10))
      ((gramNodeWeight 39 11 : ℤ) * pairsWide 650 oddOutLitP39N11))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B2 : (oddSumLitP39B2 : ℤ) =
    (gramNodeWeight 39 8 : ℤ) * pairsWide 650 (oddOut 39 8) +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 650 (oddOut 39 9) +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 650 (oddOut 39 10) +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 650 (oddOut 39 11) + zBias 256 650 := by
  rw [gramOutP39N8.1, gramOutP39N9.1, gramOutP39N10.1, gramOutP39N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B2 : ℕ := precomputed% 12160 0xd4067cd3c70c4141
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 8 : ℤ) * pairsWide 380 evenOutLitP39N8)
      ((gramNodeWeight 39 9 : ℤ) * pairsWide 380 evenOutLitP39N9))
      ((gramNodeWeight 39 10 : ℤ) * pairsWide 380 evenOutLitP39N10))
      ((gramNodeWeight 39 11 : ℤ) * pairsWide 380 evenOutLitP39N11))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B2 : (evenSumLitP39B2 : ℤ) =
    (gramNodeWeight 39 8 : ℤ) * pairsWide 380 (evenOut 39 8) +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 380 (evenOut 39 9) +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 380 (evenOut 39 10) +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 380 (evenOut 39 11) + zBias 256 380 := by
  rw [gramOutP39N8.2, gramOutP39N9.2, gramOutP39N10.2, gramOutP39N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `39`, odd sector. -/
def oddOutLitP39N12 : ℕ := precomputed% 10816 0xcbb4aa584aed6cdd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP39) (slot (80 * 1260) 25 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `39`, even sector. -/
def evenOutLitP39N12 : ℕ := precomputed% 6400 0xadff37edb19cacfd
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP39) (slot (80 * 1257) 25 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N12 : oddOut 39 12 = oddOutLitP39N12 ∧
    evenOut 39 12 = evenOutLitP39N12 := by
  have h0 := oddGramNodesP39_spec 24
  have h1 := oddGramNodesP39_spec 25
  have h2 := evenGramNodesP39_spec 24
  have h3 := evenGramNodesP39_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N12 : slot 128 (25 * (25 + 1)) (oddOut 39 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 12) = 1 := by
  rw [gramOutP39N12.1, gramOutP39N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `39`, odd sector. -/
def oddOutLitP39N13 : ℕ := precomputed% 10816 0x76e4d98d2cea824b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP39) (slot (80 * 1260) 27 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `39`, even sector. -/
def evenOutLitP39N13 : ℕ := precomputed% 6400 0x0164ca0e2cf42e7b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP39) (slot (80 * 1257) 27 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N13 : oddOut 39 13 = oddOutLitP39N13 ∧
    evenOut 39 13 = evenOutLitP39N13 := by
  have h0 := oddGramNodesP39_spec 26
  have h1 := oddGramNodesP39_spec 27
  have h2 := evenGramNodesP39_spec 26
  have h3 := evenGramNodesP39_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N13 : slot 128 (25 * (25 + 1)) (oddOut 39 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 13) = 1 := by
  rw [gramOutP39N13.1, gramOutP39N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `39`, odd sector. -/
def oddOutLitP39N14 : ℕ := precomputed% 10816 0xfeebf951dc7360e6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP39) (slot (80 * 1260) 29 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `39`, even sector. -/
def evenOutLitP39N14 : ℕ := precomputed% 6400 0xff4952f738e14229
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP39) (slot (80 * 1257) 29 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N14 : oddOut 39 14 = oddOutLitP39N14 ∧
    evenOut 39 14 = evenOutLitP39N14 := by
  have h0 := oddGramNodesP39_spec 28
  have h1 := oddGramNodesP39_spec 29
  have h2 := evenGramNodesP39_spec 28
  have h3 := evenGramNodesP39_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N14 : slot 128 (25 * (25 + 1)) (oddOut 39 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 14) = 1 := by
  rw [gramOutP39N14.1, gramOutP39N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `39`, odd sector. -/
def oddOutLitP39N15 : ℕ := precomputed% 10816 0x00d7f24153bc2daf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 39 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP39) (slot (80 * 1260) 31 oddGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `39`, even sector. -/
def evenOutLitP39N15 : ℕ := precomputed% 6400 0x1fef10345fafa694
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 39 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP39) (slot (80 * 1257) 31 evenGramNodesP39)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `39` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 39 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP39N15 : oddOut 39 15 = oddOutLitP39N15 ∧
    evenOut 39 15 = evenOutLitP39N15 := by
  have h0 := oddGramNodesP39_spec 30
  have h1 := oddGramNodesP39_spec 31
  have h2 := evenGramNodesP39_spec 30
  have h3 := evenGramNodesP39_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `39`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP39N15 : slot 128 (25 * (25 + 1)) (oddOut 39 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 39 15) = 1 := by
  rw [gramOutP39N15.1, gramOutP39N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `39`, odd sector, plus the
bias. -/
def oddSumLitP39B3 : ℕ := precomputed% 20800 0x46093a721ea8d912
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 12 : ℤ) * pairsWide 650 oddOutLitP39N12)
      ((gramNodeWeight 39 13 : ℤ) * pairsWide 650 oddOutLitP39N13))
      ((gramNodeWeight 39 14 : ℤ) * pairsWide 650 oddOutLitP39N14))
      ((gramNodeWeight 39 15 : ℤ) * pairsWide 650 oddOutLitP39N15))
    (zBias 256 650)))

/-- On panel `39`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP39B3 : (oddSumLitP39B3 : ℤ) =
    (gramNodeWeight 39 12 : ℤ) * pairsWide 650 (oddOut 39 12) +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 650 (oddOut 39 13) +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 650 (oddOut 39 14) +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 650 (oddOut 39 15) + zBias 256 650 := by
  rw [gramOutP39N12.1, gramOutP39N13.1, gramOutP39N14.1, gramOutP39N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `39`, even sector, plus the
bias. -/
def evenSumLitP39B3 : ℕ := precomputed% 12160 0xc867fde1302c7298
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 39 12 : ℤ) * pairsWide 380 evenOutLitP39N12)
      ((gramNodeWeight 39 13 : ℤ) * pairsWide 380 evenOutLitP39N13))
      ((gramNodeWeight 39 14 : ℤ) * pairsWide 380 evenOutLitP39N14))
      ((gramNodeWeight 39 15 : ℤ) * pairsWide 380 evenOutLitP39N15))
    (zBias 256 380)))

/-- On panel `39`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP39B3 : (evenSumLitP39B3 : ℤ) =
    (gramNodeWeight 39 12 : ℤ) * pairsWide 380 (evenOut 39 12) +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 380 (evenOut 39 13) +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 380 (evenOut 39 14) +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 380 (evenOut 39 15) + zBias 256 380 := by
  rw [gramOutP39N12.2, gramOutP39N13.2, gramOutP39N14.2, gramOutP39N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
