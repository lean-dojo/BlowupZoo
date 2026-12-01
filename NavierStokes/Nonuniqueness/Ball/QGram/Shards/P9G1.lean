/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `9`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `9`, odd sector. -/
def oddOutLitP9N8 : ℕ := precomputed% 10816 0x5188b2e84843f22d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP9) (slot (80 * 1260) 17 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `9`, even sector. -/
def evenOutLitP9N8 : ℕ := precomputed% 6400 0x79d2ddbe7786fb25
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP9) (slot (80 * 1257) 17 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N8 : oddOut 9 8 = oddOutLitP9N8 ∧
    evenOut 9 8 = evenOutLitP9N8 := by
  have h0 := oddGramNodesP9_spec 16
  have h1 := oddGramNodesP9_spec 17
  have h2 := evenGramNodesP9_spec 16
  have h3 := evenGramNodesP9_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N8 : slot 128 (25 * (25 + 1)) (oddOut 9 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 8) = 1 := by
  rw [gramOutP9N8.1, gramOutP9N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `9`, odd sector. -/
def oddOutLitP9N9 : ℕ := precomputed% 10816 0x9bf9db16dc5bcfff
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP9) (slot (80 * 1260) 19 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `9`, even sector. -/
def evenOutLitP9N9 : ℕ := precomputed% 6400 0xad8fd0d8aadac737
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP9) (slot (80 * 1257) 19 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N9 : oddOut 9 9 = oddOutLitP9N9 ∧
    evenOut 9 9 = evenOutLitP9N9 := by
  have h0 := oddGramNodesP9_spec 18
  have h1 := oddGramNodesP9_spec 19
  have h2 := evenGramNodesP9_spec 18
  have h3 := evenGramNodesP9_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N9 : slot 128 (25 * (25 + 1)) (oddOut 9 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 9) = 1 := by
  rw [gramOutP9N9.1, gramOutP9N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `9`, odd sector. -/
def oddOutLitP9N10 : ℕ := precomputed% 10816 0x7f60720fa6992622
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP9) (slot (80 * 1260) 21 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `9`, even sector. -/
def evenOutLitP9N10 : ℕ := precomputed% 6400 0x4b1b3869cb7c97ff
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP9) (slot (80 * 1257) 21 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N10 : oddOut 9 10 = oddOutLitP9N10 ∧
    evenOut 9 10 = evenOutLitP9N10 := by
  have h0 := oddGramNodesP9_spec 20
  have h1 := oddGramNodesP9_spec 21
  have h2 := evenGramNodesP9_spec 20
  have h3 := evenGramNodesP9_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N10 : slot 128 (25 * (25 + 1)) (oddOut 9 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 10) = 1 := by
  rw [gramOutP9N10.1, gramOutP9N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `9`, odd sector. -/
def oddOutLitP9N11 : ℕ := precomputed% 10816 0xff0767febf76e7e8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP9) (slot (80 * 1260) 23 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `9`, even sector. -/
def evenOutLitP9N11 : ℕ := precomputed% 6400 0xe9bdf14ee2c8491a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP9) (slot (80 * 1257) 23 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N11 : oddOut 9 11 = oddOutLitP9N11 ∧
    evenOut 9 11 = evenOutLitP9N11 := by
  have h0 := oddGramNodesP9_spec 22
  have h1 := oddGramNodesP9_spec 23
  have h2 := evenGramNodesP9_spec 22
  have h3 := evenGramNodesP9_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N11 : slot 128 (25 * (25 + 1)) (oddOut 9 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 11) = 1 := by
  rw [gramOutP9N11.1, gramOutP9N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `9`, odd sector, plus the
bias. -/
def oddSumLitP9B2 : ℕ := precomputed% 20800 0xf397586d48c0e197
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 8 : ℤ) * pairsWide 650 oddOutLitP9N8)
      ((gramNodeWeight 9 9 : ℤ) * pairsWide 650 oddOutLitP9N9))
      ((gramNodeWeight 9 10 : ℤ) * pairsWide 650 oddOutLitP9N10))
      ((gramNodeWeight 9 11 : ℤ) * pairsWide 650 oddOutLitP9N11))
    (zBias 256 650)))

/-- On panel `9`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP9B2 : (oddSumLitP9B2 : ℤ) =
    (gramNodeWeight 9 8 : ℤ) * pairsWide 650 (oddOut 9 8) +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 650 (oddOut 9 9) +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 650 (oddOut 9 10) +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 650 (oddOut 9 11) + zBias 256 650 := by
  rw [gramOutP9N8.1, gramOutP9N9.1, gramOutP9N10.1, gramOutP9N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `9`, even sector, plus the
bias. -/
def evenSumLitP9B2 : ℕ := precomputed% 12160 0x4b988f1ec2ae2bed
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 8 : ℤ) * pairsWide 380 evenOutLitP9N8)
      ((gramNodeWeight 9 9 : ℤ) * pairsWide 380 evenOutLitP9N9))
      ((gramNodeWeight 9 10 : ℤ) * pairsWide 380 evenOutLitP9N10))
      ((gramNodeWeight 9 11 : ℤ) * pairsWide 380 evenOutLitP9N11))
    (zBias 256 380)))

/-- On panel `9`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP9B2 : (evenSumLitP9B2 : ℤ) =
    (gramNodeWeight 9 8 : ℤ) * pairsWide 380 (evenOut 9 8) +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 380 (evenOut 9 9) +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 380 (evenOut 9 10) +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 380 (evenOut 9 11) + zBias 256 380 := by
  rw [gramOutP9N8.2, gramOutP9N9.2, gramOutP9N10.2, gramOutP9N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `9`, odd sector. -/
def oddOutLitP9N12 : ℕ := precomputed% 10816 0xb4efbd640f83edb0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP9) (slot (80 * 1260) 25 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `9`, even sector. -/
def evenOutLitP9N12 : ℕ := precomputed% 6400 0x7a882ee63a60a939
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP9) (slot (80 * 1257) 25 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N12 : oddOut 9 12 = oddOutLitP9N12 ∧
    evenOut 9 12 = evenOutLitP9N12 := by
  have h0 := oddGramNodesP9_spec 24
  have h1 := oddGramNodesP9_spec 25
  have h2 := evenGramNodesP9_spec 24
  have h3 := evenGramNodesP9_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N12 : slot 128 (25 * (25 + 1)) (oddOut 9 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 12) = 1 := by
  rw [gramOutP9N12.1, gramOutP9N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `9`, odd sector. -/
def oddOutLitP9N13 : ℕ := precomputed% 10816 0x98892f0fac2b0f90
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP9) (slot (80 * 1260) 27 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `9`, even sector. -/
def evenOutLitP9N13 : ℕ := precomputed% 6400 0xb2ba016247973cba
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP9) (slot (80 * 1257) 27 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N13 : oddOut 9 13 = oddOutLitP9N13 ∧
    evenOut 9 13 = evenOutLitP9N13 := by
  have h0 := oddGramNodesP9_spec 26
  have h1 := oddGramNodesP9_spec 27
  have h2 := evenGramNodesP9_spec 26
  have h3 := evenGramNodesP9_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N13 : slot 128 (25 * (25 + 1)) (oddOut 9 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 13) = 1 := by
  rw [gramOutP9N13.1, gramOutP9N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `9`, odd sector. -/
def oddOutLitP9N14 : ℕ := precomputed% 10816 0xfe3085a0c55a808e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP9) (slot (80 * 1260) 29 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `9`, even sector. -/
def evenOutLitP9N14 : ℕ := precomputed% 6400 0x3e9daabcb91fb8c8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP9) (slot (80 * 1257) 29 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N14 : oddOut 9 14 = oddOutLitP9N14 ∧
    evenOut 9 14 = evenOutLitP9N14 := by
  have h0 := oddGramNodesP9_spec 28
  have h1 := oddGramNodesP9_spec 29
  have h2 := evenGramNodesP9_spec 28
  have h3 := evenGramNodesP9_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N14 : slot 128 (25 * (25 + 1)) (oddOut 9 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 14) = 1 := by
  rw [gramOutP9N14.1, gramOutP9N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `9`, odd sector. -/
def oddOutLitP9N15 : ℕ := precomputed% 10816 0xbcc9539c5715e22a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 9 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP9) (slot (80 * 1260) 31 oddGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `9`, even sector. -/
def evenOutLitP9N15 : ℕ := precomputed% 6400 0xe446832fe18ffc72
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 9 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP9) (slot (80 * 1257) 31 evenGramNodesP9)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `9` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 9 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP9N15 : oddOut 9 15 = oddOutLitP9N15 ∧
    evenOut 9 15 = evenOutLitP9N15 := by
  have h0 := oddGramNodesP9_spec 30
  have h1 := oddGramNodesP9_spec 31
  have h2 := evenGramNodesP9_spec 30
  have h3 := evenGramNodesP9_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `9`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP9N15 : slot 128 (25 * (25 + 1)) (oddOut 9 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 9 15) = 1 := by
  rw [gramOutP9N15.1, gramOutP9N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `9`, odd sector, plus the
bias. -/
def oddSumLitP9B3 : ℕ := precomputed% 20800 0x95d8da464097a85a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 12 : ℤ) * pairsWide 650 oddOutLitP9N12)
      ((gramNodeWeight 9 13 : ℤ) * pairsWide 650 oddOutLitP9N13))
      ((gramNodeWeight 9 14 : ℤ) * pairsWide 650 oddOutLitP9N14))
      ((gramNodeWeight 9 15 : ℤ) * pairsWide 650 oddOutLitP9N15))
    (zBias 256 650)))

/-- On panel `9`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP9B3 : (oddSumLitP9B3 : ℤ) =
    (gramNodeWeight 9 12 : ℤ) * pairsWide 650 (oddOut 9 12) +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 650 (oddOut 9 13) +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 650 (oddOut 9 14) +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 650 (oddOut 9 15) + zBias 256 650 := by
  rw [gramOutP9N12.1, gramOutP9N13.1, gramOutP9N14.1, gramOutP9N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `9`, even sector, plus the
bias. -/
def evenSumLitP9B3 : ℕ := precomputed% 12160 0x42309c7ee6601af4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 9 12 : ℤ) * pairsWide 380 evenOutLitP9N12)
      ((gramNodeWeight 9 13 : ℤ) * pairsWide 380 evenOutLitP9N13))
      ((gramNodeWeight 9 14 : ℤ) * pairsWide 380 evenOutLitP9N14))
      ((gramNodeWeight 9 15 : ℤ) * pairsWide 380 evenOutLitP9N15))
    (zBias 256 380)))

/-- On panel `9`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP9B3 : (evenSumLitP9B3 : ℤ) =
    (gramNodeWeight 9 12 : ℤ) * pairsWide 380 (evenOut 9 12) +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 380 (evenOut 9 13) +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 380 (evenOut 9 14) +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 380 (evenOut 9 15) + zBias 256 380 := by
  rw [gramOutP9N12.2, gramOutP9N13.2, gramOutP9N14.2, gramOutP9N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
