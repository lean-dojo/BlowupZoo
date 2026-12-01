/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `0`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `0`, odd sector. -/
def oddOutLitP0N8 : ℕ := precomputed% 10816 0xd13f34037abf3690
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP0) (slot (80 * 1260) 17 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `0`, even sector. -/
def evenOutLitP0N8 : ℕ := precomputed% 6400 0xf4261d9540b9067a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP0) (slot (80 * 1257) 17 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N8 : oddOut 0 8 = oddOutLitP0N8 ∧
    evenOut 0 8 = evenOutLitP0N8 := by
  have h0 := oddGramNodesP0_spec 16
  have h1 := oddGramNodesP0_spec 17
  have h2 := evenGramNodesP0_spec 16
  have h3 := evenGramNodesP0_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N8 : slot 128 (25 * (25 + 1)) (oddOut 0 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 8) = 1 := by
  rw [gramOutP0N8.1, gramOutP0N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `0`, odd sector. -/
def oddOutLitP0N9 : ℕ := precomputed% 10816 0x5472c64688d8b32c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP0) (slot (80 * 1260) 19 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `0`, even sector. -/
def evenOutLitP0N9 : ℕ := precomputed% 6400 0xe82a052ee20f4742
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP0) (slot (80 * 1257) 19 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N9 : oddOut 0 9 = oddOutLitP0N9 ∧
    evenOut 0 9 = evenOutLitP0N9 := by
  have h0 := oddGramNodesP0_spec 18
  have h1 := oddGramNodesP0_spec 19
  have h2 := evenGramNodesP0_spec 18
  have h3 := evenGramNodesP0_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N9 : slot 128 (25 * (25 + 1)) (oddOut 0 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 9) = 1 := by
  rw [gramOutP0N9.1, gramOutP0N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `0`, odd sector. -/
def oddOutLitP0N10 : ℕ := precomputed% 10816 0x7aded3afc479873e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP0) (slot (80 * 1260) 21 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `0`, even sector. -/
def evenOutLitP0N10 : ℕ := precomputed% 6400 0xb91a96715cfad5d5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP0) (slot (80 * 1257) 21 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N10 : oddOut 0 10 = oddOutLitP0N10 ∧
    evenOut 0 10 = evenOutLitP0N10 := by
  have h0 := oddGramNodesP0_spec 20
  have h1 := oddGramNodesP0_spec 21
  have h2 := evenGramNodesP0_spec 20
  have h3 := evenGramNodesP0_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N10 : slot 128 (25 * (25 + 1)) (oddOut 0 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 10) = 1 := by
  rw [gramOutP0N10.1, gramOutP0N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `0`, odd sector. -/
def oddOutLitP0N11 : ℕ := precomputed% 10816 0x1f61285c0d364b8a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP0) (slot (80 * 1260) 23 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `0`, even sector. -/
def evenOutLitP0N11 : ℕ := precomputed% 6400 0xe82970afefaa0041
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP0) (slot (80 * 1257) 23 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N11 : oddOut 0 11 = oddOutLitP0N11 ∧
    evenOut 0 11 = evenOutLitP0N11 := by
  have h0 := oddGramNodesP0_spec 22
  have h1 := oddGramNodesP0_spec 23
  have h2 := evenGramNodesP0_spec 22
  have h3 := evenGramNodesP0_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N11 : slot 128 (25 * (25 + 1)) (oddOut 0 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 11) = 1 := by
  rw [gramOutP0N11.1, gramOutP0N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B2 : ℕ := precomputed% 20800 0xa79c55905dbb0c00
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 8 : ℤ) * pairsWide 650 oddOutLitP0N8)
      ((gramNodeWeight 0 9 : ℤ) * pairsWide 650 oddOutLitP0N9))
      ((gramNodeWeight 0 10 : ℤ) * pairsWide 650 oddOutLitP0N10))
      ((gramNodeWeight 0 11 : ℤ) * pairsWide 650 oddOutLitP0N11))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B2 : (oddSumLitP0B2 : ℤ) =
    (gramNodeWeight 0 8 : ℤ) * pairsWide 650 (oddOut 0 8) +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 650 (oddOut 0 9) +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 650 (oddOut 0 10) +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 650 (oddOut 0 11) + zBias 256 650 := by
  rw [gramOutP0N8.1, gramOutP0N9.1, gramOutP0N10.1, gramOutP0N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B2 : ℕ := precomputed% 12160 0x8909ae2ed3ae57f7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 8 : ℤ) * pairsWide 380 evenOutLitP0N8)
      ((gramNodeWeight 0 9 : ℤ) * pairsWide 380 evenOutLitP0N9))
      ((gramNodeWeight 0 10 : ℤ) * pairsWide 380 evenOutLitP0N10))
      ((gramNodeWeight 0 11 : ℤ) * pairsWide 380 evenOutLitP0N11))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B2 : (evenSumLitP0B2 : ℤ) =
    (gramNodeWeight 0 8 : ℤ) * pairsWide 380 (evenOut 0 8) +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 380 (evenOut 0 9) +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 380 (evenOut 0 10) +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 380 (evenOut 0 11) + zBias 256 380 := by
  rw [gramOutP0N8.2, gramOutP0N9.2, gramOutP0N10.2, gramOutP0N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `0`, odd sector. -/
def oddOutLitP0N12 : ℕ := precomputed% 10816 0x0149d78011afebc6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP0) (slot (80 * 1260) 25 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `0`, even sector. -/
def evenOutLitP0N12 : ℕ := precomputed% 6400 0xf501cefa8985e9c4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP0) (slot (80 * 1257) 25 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N12 : oddOut 0 12 = oddOutLitP0N12 ∧
    evenOut 0 12 = evenOutLitP0N12 := by
  have h0 := oddGramNodesP0_spec 24
  have h1 := oddGramNodesP0_spec 25
  have h2 := evenGramNodesP0_spec 24
  have h3 := evenGramNodesP0_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N12 : slot 128 (25 * (25 + 1)) (oddOut 0 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 12) = 1 := by
  rw [gramOutP0N12.1, gramOutP0N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `0`, odd sector. -/
def oddOutLitP0N13 : ℕ := precomputed% 10816 0x2f5f95de3dcde851
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP0) (slot (80 * 1260) 27 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `0`, even sector. -/
def evenOutLitP0N13 : ℕ := precomputed% 6400 0x7e0ac0898c316b80
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP0) (slot (80 * 1257) 27 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N13 : oddOut 0 13 = oddOutLitP0N13 ∧
    evenOut 0 13 = evenOutLitP0N13 := by
  have h0 := oddGramNodesP0_spec 26
  have h1 := oddGramNodesP0_spec 27
  have h2 := evenGramNodesP0_spec 26
  have h3 := evenGramNodesP0_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N13 : slot 128 (25 * (25 + 1)) (oddOut 0 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 13) = 1 := by
  rw [gramOutP0N13.1, gramOutP0N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `0`, odd sector. -/
def oddOutLitP0N14 : ℕ := precomputed% 10816 0xa8bc99f636fc6e5f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP0) (slot (80 * 1260) 29 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `0`, even sector. -/
def evenOutLitP0N14 : ℕ := precomputed% 6400 0x9593962d40eae42c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP0) (slot (80 * 1257) 29 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N14 : oddOut 0 14 = oddOutLitP0N14 ∧
    evenOut 0 14 = evenOutLitP0N14 := by
  have h0 := oddGramNodesP0_spec 28
  have h1 := oddGramNodesP0_spec 29
  have h2 := evenGramNodesP0_spec 28
  have h3 := evenGramNodesP0_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N14 : slot 128 (25 * (25 + 1)) (oddOut 0 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 14) = 1 := by
  rw [gramOutP0N14.1, gramOutP0N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `0`, odd sector. -/
def oddOutLitP0N15 : ℕ := precomputed% 10816 0x1bd70eca26533f95
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 0 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP0) (slot (80 * 1260) 31 oddGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `0`, even sector. -/
def evenOutLitP0N15 : ℕ := precomputed% 6400 0xdf9f91a3a360a0ec
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 0 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP0) (slot (80 * 1257) 31 evenGramNodesP0)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `0` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 0 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP0N15 : oddOut 0 15 = oddOutLitP0N15 ∧
    evenOut 0 15 = evenOutLitP0N15 := by
  have h0 := oddGramNodesP0_spec 30
  have h1 := oddGramNodesP0_spec 31
  have h2 := evenGramNodesP0_spec 30
  have h3 := evenGramNodesP0_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `0`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP0N15 : slot 128 (25 * (25 + 1)) (oddOut 0 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 0 15) = 1 := by
  rw [gramOutP0N15.1, gramOutP0N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `0`, odd sector, plus the
bias. -/
def oddSumLitP0B3 : ℕ := precomputed% 20800 0x71769ecf6d5f8a21
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 12 : ℤ) * pairsWide 650 oddOutLitP0N12)
      ((gramNodeWeight 0 13 : ℤ) * pairsWide 650 oddOutLitP0N13))
      ((gramNodeWeight 0 14 : ℤ) * pairsWide 650 oddOutLitP0N14))
      ((gramNodeWeight 0 15 : ℤ) * pairsWide 650 oddOutLitP0N15))
    (zBias 256 650)))

/-- On panel `0`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP0B3 : (oddSumLitP0B3 : ℤ) =
    (gramNodeWeight 0 12 : ℤ) * pairsWide 650 (oddOut 0 12) +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 650 (oddOut 0 13) +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 650 (oddOut 0 14) +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 650 (oddOut 0 15) + zBias 256 650 := by
  rw [gramOutP0N12.1, gramOutP0N13.1, gramOutP0N14.1, gramOutP0N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `0`, even sector, plus the
bias. -/
def evenSumLitP0B3 : ℕ := precomputed% 12160 0x196beff32b7b48cb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 0 12 : ℤ) * pairsWide 380 evenOutLitP0N12)
      ((gramNodeWeight 0 13 : ℤ) * pairsWide 380 evenOutLitP0N13))
      ((gramNodeWeight 0 14 : ℤ) * pairsWide 380 evenOutLitP0N14))
      ((gramNodeWeight 0 15 : ℤ) * pairsWide 380 evenOutLitP0N15))
    (zBias 256 380)))

/-- On panel `0`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP0B3 : (evenSumLitP0B3 : ℤ) =
    (gramNodeWeight 0 12 : ℤ) * pairsWide 380 (evenOut 0 12) +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 380 (evenOut 0 13) +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 380 (evenOut 0 14) +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 380 (evenOut 0 15) + zBias 256 380 := by
  rw [gramOutP0N12.2, gramOutP0N13.2, gramOutP0N14.2, gramOutP0N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
