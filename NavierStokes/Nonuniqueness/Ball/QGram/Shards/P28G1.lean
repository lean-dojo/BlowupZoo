/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `28`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `28`, odd sector. -/
def oddOutLitP28N8 : ℕ := precomputed% 10816 0xd1fe94ed940529a1
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP28) (slot (80 * 1260) 17 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `28`, even sector. -/
def evenOutLitP28N8 : ℕ := precomputed% 6400 0xa1954b71e7ba4114
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP28) (slot (80 * 1257) 17 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N8 : oddOut 28 8 = oddOutLitP28N8 ∧
    evenOut 28 8 = evenOutLitP28N8 := by
  have h0 := oddGramNodesP28_spec 16
  have h1 := oddGramNodesP28_spec 17
  have h2 := evenGramNodesP28_spec 16
  have h3 := evenGramNodesP28_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N8 : slot 128 (25 * (25 + 1)) (oddOut 28 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 8) = 1 := by
  rw [gramOutP28N8.1, gramOutP28N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `28`, odd sector. -/
def oddOutLitP28N9 : ℕ := precomputed% 10816 0x0707da52805ad085
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP28) (slot (80 * 1260) 19 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `28`, even sector. -/
def evenOutLitP28N9 : ℕ := precomputed% 6400 0xd295059d19090ba5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP28) (slot (80 * 1257) 19 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N9 : oddOut 28 9 = oddOutLitP28N9 ∧
    evenOut 28 9 = evenOutLitP28N9 := by
  have h0 := oddGramNodesP28_spec 18
  have h1 := oddGramNodesP28_spec 19
  have h2 := evenGramNodesP28_spec 18
  have h3 := evenGramNodesP28_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N9 : slot 128 (25 * (25 + 1)) (oddOut 28 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 9) = 1 := by
  rw [gramOutP28N9.1, gramOutP28N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `28`, odd sector. -/
def oddOutLitP28N10 : ℕ := precomputed% 10816 0xdac8859e57c29acf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP28) (slot (80 * 1260) 21 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `28`, even sector. -/
def evenOutLitP28N10 : ℕ := precomputed% 6400 0xc04d69e61d5c0071
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP28) (slot (80 * 1257) 21 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N10 : oddOut 28 10 = oddOutLitP28N10 ∧
    evenOut 28 10 = evenOutLitP28N10 := by
  have h0 := oddGramNodesP28_spec 20
  have h1 := oddGramNodesP28_spec 21
  have h2 := evenGramNodesP28_spec 20
  have h3 := evenGramNodesP28_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N10 : slot 128 (25 * (25 + 1)) (oddOut 28 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 10) = 1 := by
  rw [gramOutP28N10.1, gramOutP28N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `28`, odd sector. -/
def oddOutLitP28N11 : ℕ := precomputed% 10816 0x913f404ae54b4b7e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP28) (slot (80 * 1260) 23 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `28`, even sector. -/
def evenOutLitP28N11 : ℕ := precomputed% 6400 0x66544f9de27665f6
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP28) (slot (80 * 1257) 23 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N11 : oddOut 28 11 = oddOutLitP28N11 ∧
    evenOut 28 11 = evenOutLitP28N11 := by
  have h0 := oddGramNodesP28_spec 22
  have h1 := oddGramNodesP28_spec 23
  have h2 := evenGramNodesP28_spec 22
  have h3 := evenGramNodesP28_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N11 : slot 128 (25 * (25 + 1)) (oddOut 28 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 11) = 1 := by
  rw [gramOutP28N11.1, gramOutP28N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B2 : ℕ := precomputed% 20800 0xc35bd1bad1fe4dea
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 8 : ℤ) * pairsWide 650 oddOutLitP28N8)
      ((gramNodeWeight 28 9 : ℤ) * pairsWide 650 oddOutLitP28N9))
      ((gramNodeWeight 28 10 : ℤ) * pairsWide 650 oddOutLitP28N10))
      ((gramNodeWeight 28 11 : ℤ) * pairsWide 650 oddOutLitP28N11))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B2 : (oddSumLitP28B2 : ℤ) =
    (gramNodeWeight 28 8 : ℤ) * pairsWide 650 (oddOut 28 8) +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 650 (oddOut 28 9) +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 650 (oddOut 28 10) +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 650 (oddOut 28 11) + zBias 256 650 := by
  rw [gramOutP28N8.1, gramOutP28N9.1, gramOutP28N10.1, gramOutP28N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B2 : ℕ := precomputed% 12160 0xbecb78fe4e418c13
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 8 : ℤ) * pairsWide 380 evenOutLitP28N8)
      ((gramNodeWeight 28 9 : ℤ) * pairsWide 380 evenOutLitP28N9))
      ((gramNodeWeight 28 10 : ℤ) * pairsWide 380 evenOutLitP28N10))
      ((gramNodeWeight 28 11 : ℤ) * pairsWide 380 evenOutLitP28N11))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B2 : (evenSumLitP28B2 : ℤ) =
    (gramNodeWeight 28 8 : ℤ) * pairsWide 380 (evenOut 28 8) +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 380 (evenOut 28 9) +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 380 (evenOut 28 10) +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 380 (evenOut 28 11) + zBias 256 380 := by
  rw [gramOutP28N8.2, gramOutP28N9.2, gramOutP28N10.2, gramOutP28N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `28`, odd sector. -/
def oddOutLitP28N12 : ℕ := precomputed% 10816 0xc8f164188535b859
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP28) (slot (80 * 1260) 25 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `28`, even sector. -/
def evenOutLitP28N12 : ℕ := precomputed% 6400 0xbc8c525d12e7f02e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP28) (slot (80 * 1257) 25 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N12 : oddOut 28 12 = oddOutLitP28N12 ∧
    evenOut 28 12 = evenOutLitP28N12 := by
  have h0 := oddGramNodesP28_spec 24
  have h1 := oddGramNodesP28_spec 25
  have h2 := evenGramNodesP28_spec 24
  have h3 := evenGramNodesP28_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N12 : slot 128 (25 * (25 + 1)) (oddOut 28 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 12) = 1 := by
  rw [gramOutP28N12.1, gramOutP28N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `28`, odd sector. -/
def oddOutLitP28N13 : ℕ := precomputed% 10816 0xf7137cf56df08106
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP28) (slot (80 * 1260) 27 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `28`, even sector. -/
def evenOutLitP28N13 : ℕ := precomputed% 6400 0x59d61714ffe7ecd4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP28) (slot (80 * 1257) 27 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N13 : oddOut 28 13 = oddOutLitP28N13 ∧
    evenOut 28 13 = evenOutLitP28N13 := by
  have h0 := oddGramNodesP28_spec 26
  have h1 := oddGramNodesP28_spec 27
  have h2 := evenGramNodesP28_spec 26
  have h3 := evenGramNodesP28_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N13 : slot 128 (25 * (25 + 1)) (oddOut 28 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 13) = 1 := by
  rw [gramOutP28N13.1, gramOutP28N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `28`, odd sector. -/
def oddOutLitP28N14 : ℕ := precomputed% 10816 0x6bd8e3bb5e13e541
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP28) (slot (80 * 1260) 29 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `28`, even sector. -/
def evenOutLitP28N14 : ℕ := precomputed% 6400 0x90d666cf7451f277
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP28) (slot (80 * 1257) 29 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N14 : oddOut 28 14 = oddOutLitP28N14 ∧
    evenOut 28 14 = evenOutLitP28N14 := by
  have h0 := oddGramNodesP28_spec 28
  have h1 := oddGramNodesP28_spec 29
  have h2 := evenGramNodesP28_spec 28
  have h3 := evenGramNodesP28_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N14 : slot 128 (25 * (25 + 1)) (oddOut 28 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 14) = 1 := by
  rw [gramOutP28N14.1, gramOutP28N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `28`, odd sector. -/
def oddOutLitP28N15 : ℕ := precomputed% 10816 0x0eee2ad2d875fda9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP28) (slot (80 * 1260) 31 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `28`, even sector. -/
def evenOutLitP28N15 : ℕ := precomputed% 6400 0xcfc5a754715bb937
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP28) (slot (80 * 1257) 31 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N15 : oddOut 28 15 = oddOutLitP28N15 ∧
    evenOut 28 15 = evenOutLitP28N15 := by
  have h0 := oddGramNodesP28_spec 30
  have h1 := oddGramNodesP28_spec 31
  have h2 := evenGramNodesP28_spec 30
  have h3 := evenGramNodesP28_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N15 : slot 128 (25 * (25 + 1)) (oddOut 28 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 15) = 1 := by
  rw [gramOutP28N15.1, gramOutP28N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B3 : ℕ := precomputed% 20800 0x96da588bf7be2d19
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 12 : ℤ) * pairsWide 650 oddOutLitP28N12)
      ((gramNodeWeight 28 13 : ℤ) * pairsWide 650 oddOutLitP28N13))
      ((gramNodeWeight 28 14 : ℤ) * pairsWide 650 oddOutLitP28N14))
      ((gramNodeWeight 28 15 : ℤ) * pairsWide 650 oddOutLitP28N15))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B3 : (oddSumLitP28B3 : ℤ) =
    (gramNodeWeight 28 12 : ℤ) * pairsWide 650 (oddOut 28 12) +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 650 (oddOut 28 13) +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 650 (oddOut 28 14) +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 650 (oddOut 28 15) + zBias 256 650 := by
  rw [gramOutP28N12.1, gramOutP28N13.1, gramOutP28N14.1, gramOutP28N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B3 : ℕ := precomputed% 12160 0x390d841adc4389b1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 12 : ℤ) * pairsWide 380 evenOutLitP28N12)
      ((gramNodeWeight 28 13 : ℤ) * pairsWide 380 evenOutLitP28N13))
      ((gramNodeWeight 28 14 : ℤ) * pairsWide 380 evenOutLitP28N14))
      ((gramNodeWeight 28 15 : ℤ) * pairsWide 380 evenOutLitP28N15))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B3 : (evenSumLitP28B3 : ℤ) =
    (gramNodeWeight 28 12 : ℤ) * pairsWide 380 (evenOut 28 12) +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 380 (evenOut 28 13) +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 380 (evenOut 28 14) +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 380 (evenOut 28 15) + zBias 256 380 := by
  rw [gramOutP28N12.2, gramOutP28N13.2, gramOutP28N14.2, gramOutP28N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
