/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `37`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `37`, odd sector. -/
def oddOutLitP37N8 : ℕ := precomputed% 10816 0x431342fc9a535cb9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP37) (slot (80 * 1260) 17 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `37`, even sector. -/
def evenOutLitP37N8 : ℕ := precomputed% 6400 0x34dfcfe362f1ce12
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP37) (slot (80 * 1257) 17 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N8 : oddOut 37 8 = oddOutLitP37N8 ∧
    evenOut 37 8 = evenOutLitP37N8 := by
  have h0 := oddGramNodesP37_spec 16
  have h1 := oddGramNodesP37_spec 17
  have h2 := evenGramNodesP37_spec 16
  have h3 := evenGramNodesP37_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N8 : slot 128 (25 * (25 + 1)) (oddOut 37 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 8) = 1 := by
  rw [gramOutP37N8.1, gramOutP37N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `37`, odd sector. -/
def oddOutLitP37N9 : ℕ := precomputed% 10816 0x860002415a3c6cde
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP37) (slot (80 * 1260) 19 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `37`, even sector. -/
def evenOutLitP37N9 : ℕ := precomputed% 6400 0x0a885cabcfd6aa9c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP37) (slot (80 * 1257) 19 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N9 : oddOut 37 9 = oddOutLitP37N9 ∧
    evenOut 37 9 = evenOutLitP37N9 := by
  have h0 := oddGramNodesP37_spec 18
  have h1 := oddGramNodesP37_spec 19
  have h2 := evenGramNodesP37_spec 18
  have h3 := evenGramNodesP37_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N9 : slot 128 (25 * (25 + 1)) (oddOut 37 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 9) = 1 := by
  rw [gramOutP37N9.1, gramOutP37N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `37`, odd sector. -/
def oddOutLitP37N10 : ℕ := precomputed% 10816 0x80f595078564d66d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP37) (slot (80 * 1260) 21 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `37`, even sector. -/
def evenOutLitP37N10 : ℕ := precomputed% 6400 0x4b88509606ce469b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP37) (slot (80 * 1257) 21 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N10 : oddOut 37 10 = oddOutLitP37N10 ∧
    evenOut 37 10 = evenOutLitP37N10 := by
  have h0 := oddGramNodesP37_spec 20
  have h1 := oddGramNodesP37_spec 21
  have h2 := evenGramNodesP37_spec 20
  have h3 := evenGramNodesP37_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N10 : slot 128 (25 * (25 + 1)) (oddOut 37 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 10) = 1 := by
  rw [gramOutP37N10.1, gramOutP37N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `37`, odd sector. -/
def oddOutLitP37N11 : ℕ := precomputed% 10816 0x4bcf4c3c036e7f39
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP37) (slot (80 * 1260) 23 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `37`, even sector. -/
def evenOutLitP37N11 : ℕ := precomputed% 6400 0x15afe8b01315b9b9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP37) (slot (80 * 1257) 23 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N11 : oddOut 37 11 = oddOutLitP37N11 ∧
    evenOut 37 11 = evenOutLitP37N11 := by
  have h0 := oddGramNodesP37_spec 22
  have h1 := oddGramNodesP37_spec 23
  have h2 := evenGramNodesP37_spec 22
  have h3 := evenGramNodesP37_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N11 : slot 128 (25 * (25 + 1)) (oddOut 37 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 11) = 1 := by
  rw [gramOutP37N11.1, gramOutP37N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B2 : ℕ := precomputed% 20800 0xff7549f81dfe84c4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 8 : ℤ) * pairsWide 650 oddOutLitP37N8)
      ((gramNodeWeight 37 9 : ℤ) * pairsWide 650 oddOutLitP37N9))
      ((gramNodeWeight 37 10 : ℤ) * pairsWide 650 oddOutLitP37N10))
      ((gramNodeWeight 37 11 : ℤ) * pairsWide 650 oddOutLitP37N11))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B2 : (oddSumLitP37B2 : ℤ) =
    (gramNodeWeight 37 8 : ℤ) * pairsWide 650 (oddOut 37 8) +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 650 (oddOut 37 9) +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 650 (oddOut 37 10) +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 650 (oddOut 37 11) + zBias 256 650 := by
  rw [gramOutP37N8.1, gramOutP37N9.1, gramOutP37N10.1, gramOutP37N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B2 : ℕ := precomputed% 12160 0x04fcbf2d418a2fd0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 8 : ℤ) * pairsWide 380 evenOutLitP37N8)
      ((gramNodeWeight 37 9 : ℤ) * pairsWide 380 evenOutLitP37N9))
      ((gramNodeWeight 37 10 : ℤ) * pairsWide 380 evenOutLitP37N10))
      ((gramNodeWeight 37 11 : ℤ) * pairsWide 380 evenOutLitP37N11))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B2 : (evenSumLitP37B2 : ℤ) =
    (gramNodeWeight 37 8 : ℤ) * pairsWide 380 (evenOut 37 8) +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 380 (evenOut 37 9) +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 380 (evenOut 37 10) +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 380 (evenOut 37 11) + zBias 256 380 := by
  rw [gramOutP37N8.2, gramOutP37N9.2, gramOutP37N10.2, gramOutP37N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `37`, odd sector. -/
def oddOutLitP37N12 : ℕ := precomputed% 10816 0xd1cab0dfb33d4b91
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP37) (slot (80 * 1260) 25 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `37`, even sector. -/
def evenOutLitP37N12 : ℕ := precomputed% 6400 0x9a9375965647494d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP37) (slot (80 * 1257) 25 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N12 : oddOut 37 12 = oddOutLitP37N12 ∧
    evenOut 37 12 = evenOutLitP37N12 := by
  have h0 := oddGramNodesP37_spec 24
  have h1 := oddGramNodesP37_spec 25
  have h2 := evenGramNodesP37_spec 24
  have h3 := evenGramNodesP37_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N12 : slot 128 (25 * (25 + 1)) (oddOut 37 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 12) = 1 := by
  rw [gramOutP37N12.1, gramOutP37N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `37`, odd sector. -/
def oddOutLitP37N13 : ℕ := precomputed% 10816 0x91a316db4315d61d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP37) (slot (80 * 1260) 27 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `37`, even sector. -/
def evenOutLitP37N13 : ℕ := precomputed% 6400 0xfdf25835aa52f05f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP37) (slot (80 * 1257) 27 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N13 : oddOut 37 13 = oddOutLitP37N13 ∧
    evenOut 37 13 = evenOutLitP37N13 := by
  have h0 := oddGramNodesP37_spec 26
  have h1 := oddGramNodesP37_spec 27
  have h2 := evenGramNodesP37_spec 26
  have h3 := evenGramNodesP37_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N13 : slot 128 (25 * (25 + 1)) (oddOut 37 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 13) = 1 := by
  rw [gramOutP37N13.1, gramOutP37N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `37`, odd sector. -/
def oddOutLitP37N14 : ℕ := precomputed% 10816 0x6fd3ea523e044319
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP37) (slot (80 * 1260) 29 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `37`, even sector. -/
def evenOutLitP37N14 : ℕ := precomputed% 6400 0xdde2a7717888c1a3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP37) (slot (80 * 1257) 29 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N14 : oddOut 37 14 = oddOutLitP37N14 ∧
    evenOut 37 14 = evenOutLitP37N14 := by
  have h0 := oddGramNodesP37_spec 28
  have h1 := oddGramNodesP37_spec 29
  have h2 := evenGramNodesP37_spec 28
  have h3 := evenGramNodesP37_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N14 : slot 128 (25 * (25 + 1)) (oddOut 37 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 14) = 1 := by
  rw [gramOutP37N14.1, gramOutP37N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `37`, odd sector. -/
def oddOutLitP37N15 : ℕ := precomputed% 10816 0x74caff05b5fd3c38
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP37) (slot (80 * 1260) 31 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `37`, even sector. -/
def evenOutLitP37N15 : ℕ := precomputed% 6400 0x17d14e16c865d467
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP37) (slot (80 * 1257) 31 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N15 : oddOut 37 15 = oddOutLitP37N15 ∧
    evenOut 37 15 = evenOutLitP37N15 := by
  have h0 := oddGramNodesP37_spec 30
  have h1 := oddGramNodesP37_spec 31
  have h2 := evenGramNodesP37_spec 30
  have h3 := evenGramNodesP37_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N15 : slot 128 (25 * (25 + 1)) (oddOut 37 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 15) = 1 := by
  rw [gramOutP37N15.1, gramOutP37N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B3 : ℕ := precomputed% 20800 0x1916d066a132d523
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 12 : ℤ) * pairsWide 650 oddOutLitP37N12)
      ((gramNodeWeight 37 13 : ℤ) * pairsWide 650 oddOutLitP37N13))
      ((gramNodeWeight 37 14 : ℤ) * pairsWide 650 oddOutLitP37N14))
      ((gramNodeWeight 37 15 : ℤ) * pairsWide 650 oddOutLitP37N15))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B3 : (oddSumLitP37B3 : ℤ) =
    (gramNodeWeight 37 12 : ℤ) * pairsWide 650 (oddOut 37 12) +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 650 (oddOut 37 13) +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 650 (oddOut 37 14) +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 650 (oddOut 37 15) + zBias 256 650 := by
  rw [gramOutP37N12.1, gramOutP37N13.1, gramOutP37N14.1, gramOutP37N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B3 : ℕ := precomputed% 12160 0xd92681b1110dfc97
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 12 : ℤ) * pairsWide 380 evenOutLitP37N12)
      ((gramNodeWeight 37 13 : ℤ) * pairsWide 380 evenOutLitP37N13))
      ((gramNodeWeight 37 14 : ℤ) * pairsWide 380 evenOutLitP37N14))
      ((gramNodeWeight 37 15 : ℤ) * pairsWide 380 evenOutLitP37N15))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B3 : (evenSumLitP37B3 : ℤ) =
    (gramNodeWeight 37 12 : ℤ) * pairsWide 380 (evenOut 37 12) +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 380 (evenOut 37 13) +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 380 (evenOut 37 14) +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 380 (evenOut 37 15) + zBias 256 380 := by
  rw [gramOutP37N12.2, gramOutP37N13.2, gramOutP37N14.2, gramOutP37N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
