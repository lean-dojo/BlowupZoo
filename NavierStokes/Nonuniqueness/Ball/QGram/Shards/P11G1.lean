/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `11`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `11`, odd sector. -/
def oddOutLitP11N8 : ℕ := precomputed% 10816 0xb91e7c7758f2b233
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP11) (slot (80 * 1260) 17 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `11`, even sector. -/
def evenOutLitP11N8 : ℕ := precomputed% 6400 0x1f39934a9cff1b18
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP11) (slot (80 * 1257) 17 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N8 : oddOut 11 8 = oddOutLitP11N8 ∧
    evenOut 11 8 = evenOutLitP11N8 := by
  have h0 := oddGramNodesP11_spec 16
  have h1 := oddGramNodesP11_spec 17
  have h2 := evenGramNodesP11_spec 16
  have h3 := evenGramNodesP11_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N8 : slot 128 (25 * (25 + 1)) (oddOut 11 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 8) = 1 := by
  rw [gramOutP11N8.1, gramOutP11N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `11`, odd sector. -/
def oddOutLitP11N9 : ℕ := precomputed% 10816 0x2d0b9420b823c7f6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP11) (slot (80 * 1260) 19 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `11`, even sector. -/
def evenOutLitP11N9 : ℕ := precomputed% 6400 0x444eb64ab1a63453
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP11) (slot (80 * 1257) 19 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N9 : oddOut 11 9 = oddOutLitP11N9 ∧
    evenOut 11 9 = evenOutLitP11N9 := by
  have h0 := oddGramNodesP11_spec 18
  have h1 := oddGramNodesP11_spec 19
  have h2 := evenGramNodesP11_spec 18
  have h3 := evenGramNodesP11_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N9 : slot 128 (25 * (25 + 1)) (oddOut 11 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 9) = 1 := by
  rw [gramOutP11N9.1, gramOutP11N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `11`, odd sector. -/
def oddOutLitP11N10 : ℕ := precomputed% 10816 0x08e1416dc992962f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP11) (slot (80 * 1260) 21 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `11`, even sector. -/
def evenOutLitP11N10 : ℕ := precomputed% 6400 0x32ddf40f4e325773
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP11) (slot (80 * 1257) 21 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N10 : oddOut 11 10 = oddOutLitP11N10 ∧
    evenOut 11 10 = evenOutLitP11N10 := by
  have h0 := oddGramNodesP11_spec 20
  have h1 := oddGramNodesP11_spec 21
  have h2 := evenGramNodesP11_spec 20
  have h3 := evenGramNodesP11_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N10 : slot 128 (25 * (25 + 1)) (oddOut 11 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 10) = 1 := by
  rw [gramOutP11N10.1, gramOutP11N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `11`, odd sector. -/
def oddOutLitP11N11 : ℕ := precomputed% 10816 0xcc3841868aa9154a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP11) (slot (80 * 1260) 23 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `11`, even sector. -/
def evenOutLitP11N11 : ℕ := precomputed% 6400 0xe888c7494b90c18d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP11) (slot (80 * 1257) 23 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N11 : oddOut 11 11 = oddOutLitP11N11 ∧
    evenOut 11 11 = evenOutLitP11N11 := by
  have h0 := oddGramNodesP11_spec 22
  have h1 := oddGramNodesP11_spec 23
  have h2 := evenGramNodesP11_spec 22
  have h3 := evenGramNodesP11_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N11 : slot 128 (25 * (25 + 1)) (oddOut 11 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 11) = 1 := by
  rw [gramOutP11N11.1, gramOutP11N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B2 : ℕ := precomputed% 20800 0x15b1b5341b4ccfb3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 8 : ℤ) * pairsWide 650 oddOutLitP11N8)
      ((gramNodeWeight 11 9 : ℤ) * pairsWide 650 oddOutLitP11N9))
      ((gramNodeWeight 11 10 : ℤ) * pairsWide 650 oddOutLitP11N10))
      ((gramNodeWeight 11 11 : ℤ) * pairsWide 650 oddOutLitP11N11))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B2 : (oddSumLitP11B2 : ℤ) =
    (gramNodeWeight 11 8 : ℤ) * pairsWide 650 (oddOut 11 8) +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 650 (oddOut 11 9) +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 650 (oddOut 11 10) +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 650 (oddOut 11 11) + zBias 256 650 := by
  rw [gramOutP11N8.1, gramOutP11N9.1, gramOutP11N10.1, gramOutP11N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B2 : ℕ := precomputed% 12160 0x69154dcb08cdafd6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 8 : ℤ) * pairsWide 380 evenOutLitP11N8)
      ((gramNodeWeight 11 9 : ℤ) * pairsWide 380 evenOutLitP11N9))
      ((gramNodeWeight 11 10 : ℤ) * pairsWide 380 evenOutLitP11N10))
      ((gramNodeWeight 11 11 : ℤ) * pairsWide 380 evenOutLitP11N11))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B2 : (evenSumLitP11B2 : ℤ) =
    (gramNodeWeight 11 8 : ℤ) * pairsWide 380 (evenOut 11 8) +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 380 (evenOut 11 9) +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 380 (evenOut 11 10) +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 380 (evenOut 11 11) + zBias 256 380 := by
  rw [gramOutP11N8.2, gramOutP11N9.2, gramOutP11N10.2, gramOutP11N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `11`, odd sector. -/
def oddOutLitP11N12 : ℕ := precomputed% 10816 0x601c7daf3895dfac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP11) (slot (80 * 1260) 25 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `11`, even sector. -/
def evenOutLitP11N12 : ℕ := precomputed% 6400 0x4814973649072796
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP11) (slot (80 * 1257) 25 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N12 : oddOut 11 12 = oddOutLitP11N12 ∧
    evenOut 11 12 = evenOutLitP11N12 := by
  have h0 := oddGramNodesP11_spec 24
  have h1 := oddGramNodesP11_spec 25
  have h2 := evenGramNodesP11_spec 24
  have h3 := evenGramNodesP11_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N12 : slot 128 (25 * (25 + 1)) (oddOut 11 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 12) = 1 := by
  rw [gramOutP11N12.1, gramOutP11N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `11`, odd sector. -/
def oddOutLitP11N13 : ℕ := precomputed% 10816 0x424b52219d4bd9f6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP11) (slot (80 * 1260) 27 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `11`, even sector. -/
def evenOutLitP11N13 : ℕ := precomputed% 6400 0x9fb1151bbc7b87bb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP11) (slot (80 * 1257) 27 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N13 : oddOut 11 13 = oddOutLitP11N13 ∧
    evenOut 11 13 = evenOutLitP11N13 := by
  have h0 := oddGramNodesP11_spec 26
  have h1 := oddGramNodesP11_spec 27
  have h2 := evenGramNodesP11_spec 26
  have h3 := evenGramNodesP11_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N13 : slot 128 (25 * (25 + 1)) (oddOut 11 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 13) = 1 := by
  rw [gramOutP11N13.1, gramOutP11N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `11`, odd sector. -/
def oddOutLitP11N14 : ℕ := precomputed% 10816 0x996a9bf63dd8e65d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP11) (slot (80 * 1260) 29 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `11`, even sector. -/
def evenOutLitP11N14 : ℕ := precomputed% 6400 0x362fde773d5b968c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP11) (slot (80 * 1257) 29 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N14 : oddOut 11 14 = oddOutLitP11N14 ∧
    evenOut 11 14 = evenOutLitP11N14 := by
  have h0 := oddGramNodesP11_spec 28
  have h1 := oddGramNodesP11_spec 29
  have h2 := evenGramNodesP11_spec 28
  have h3 := evenGramNodesP11_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N14 : slot 128 (25 * (25 + 1)) (oddOut 11 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 14) = 1 := by
  rw [gramOutP11N14.1, gramOutP11N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `11`, odd sector. -/
def oddOutLitP11N15 : ℕ := precomputed% 10816 0xe89bfda948c4c2d9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP11) (slot (80 * 1260) 31 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `11`, even sector. -/
def evenOutLitP11N15 : ℕ := precomputed% 6400 0x638a8ee8566a6f8d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP11) (slot (80 * 1257) 31 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N15 : oddOut 11 15 = oddOutLitP11N15 ∧
    evenOut 11 15 = evenOutLitP11N15 := by
  have h0 := oddGramNodesP11_spec 30
  have h1 := oddGramNodesP11_spec 31
  have h2 := evenGramNodesP11_spec 30
  have h3 := evenGramNodesP11_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N15 : slot 128 (25 * (25 + 1)) (oddOut 11 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 15) = 1 := by
  rw [gramOutP11N15.1, gramOutP11N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B3 : ℕ := precomputed% 20800 0x8ed802cb9ed5cfbb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 12 : ℤ) * pairsWide 650 oddOutLitP11N12)
      ((gramNodeWeight 11 13 : ℤ) * pairsWide 650 oddOutLitP11N13))
      ((gramNodeWeight 11 14 : ℤ) * pairsWide 650 oddOutLitP11N14))
      ((gramNodeWeight 11 15 : ℤ) * pairsWide 650 oddOutLitP11N15))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B3 : (oddSumLitP11B3 : ℤ) =
    (gramNodeWeight 11 12 : ℤ) * pairsWide 650 (oddOut 11 12) +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 650 (oddOut 11 13) +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 650 (oddOut 11 14) +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 650 (oddOut 11 15) + zBias 256 650 := by
  rw [gramOutP11N12.1, gramOutP11N13.1, gramOutP11N14.1, gramOutP11N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B3 : ℕ := precomputed% 12160 0x522e5aad0441882d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 12 : ℤ) * pairsWide 380 evenOutLitP11N12)
      ((gramNodeWeight 11 13 : ℤ) * pairsWide 380 evenOutLitP11N13))
      ((gramNodeWeight 11 14 : ℤ) * pairsWide 380 evenOutLitP11N14))
      ((gramNodeWeight 11 15 : ℤ) * pairsWide 380 evenOutLitP11N15))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B3 : (evenSumLitP11B3 : ℤ) =
    (gramNodeWeight 11 12 : ℤ) * pairsWide 380 (evenOut 11 12) +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 380 (evenOut 11 13) +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 380 (evenOut 11 14) +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 380 (evenOut 11 15) + zBias 256 380 := by
  rw [gramOutP11N12.2, gramOutP11N13.2, gramOutP11N14.2, gramOutP11N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
