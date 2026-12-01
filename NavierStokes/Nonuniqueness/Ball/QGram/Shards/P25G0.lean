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
# The Gram kernel at nodes `0`, …, `7` of panel `25`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `25`, odd sector. -/
def oddOutLitP25N0 : ℕ := precomputed% 10816 0x7aeb95cddef784d8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP25) (slot (80 * 1260) 1 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `25`, even sector. -/
def evenOutLitP25N0 : ℕ := precomputed% 6400 0x839e618848841614
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP25) (slot (80 * 1257) 1 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N0 : oddOut 25 0 = oddOutLitP25N0 ∧
    evenOut 25 0 = evenOutLitP25N0 := by
  have h0 := oddGramNodesP25_spec 0
  have h1 := oddGramNodesP25_spec 1
  have h2 := evenGramNodesP25_spec 0
  have h3 := evenGramNodesP25_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N0 : slot 128 (25 * (25 + 1)) (oddOut 25 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 0) = 1 := by
  rw [gramOutP25N0.1, gramOutP25N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `25`, odd sector. -/
def oddOutLitP25N1 : ℕ := precomputed% 10816 0x5016339ca00ff1bb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP25) (slot (80 * 1260) 3 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `25`, even sector. -/
def evenOutLitP25N1 : ℕ := precomputed% 6400 0x66fb41d86187c477
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP25) (slot (80 * 1257) 3 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N1 : oddOut 25 1 = oddOutLitP25N1 ∧
    evenOut 25 1 = evenOutLitP25N1 := by
  have h0 := oddGramNodesP25_spec 2
  have h1 := oddGramNodesP25_spec 3
  have h2 := evenGramNodesP25_spec 2
  have h3 := evenGramNodesP25_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N1 : slot 128 (25 * (25 + 1)) (oddOut 25 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 1) = 1 := by
  rw [gramOutP25N1.1, gramOutP25N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `25`, odd sector. -/
def oddOutLitP25N2 : ℕ := precomputed% 10816 0xb95fd742761907f7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP25) (slot (80 * 1260) 5 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `25`, even sector. -/
def evenOutLitP25N2 : ℕ := precomputed% 6400 0x4a03050b524ffae3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP25) (slot (80 * 1257) 5 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N2 : oddOut 25 2 = oddOutLitP25N2 ∧
    evenOut 25 2 = evenOutLitP25N2 := by
  have h0 := oddGramNodesP25_spec 4
  have h1 := oddGramNodesP25_spec 5
  have h2 := evenGramNodesP25_spec 4
  have h3 := evenGramNodesP25_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N2 : slot 128 (25 * (25 + 1)) (oddOut 25 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 2) = 1 := by
  rw [gramOutP25N2.1, gramOutP25N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `25`, odd sector. -/
def oddOutLitP25N3 : ℕ := precomputed% 10816 0xd845dcefbe9bcd24
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP25) (slot (80 * 1260) 7 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `25`, even sector. -/
def evenOutLitP25N3 : ℕ := precomputed% 6400 0xdf4994af953b989c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP25) (slot (80 * 1257) 7 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N3 : oddOut 25 3 = oddOutLitP25N3 ∧
    evenOut 25 3 = evenOutLitP25N3 := by
  have h0 := oddGramNodesP25_spec 6
  have h1 := oddGramNodesP25_spec 7
  have h2 := evenGramNodesP25_spec 6
  have h3 := evenGramNodesP25_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N3 : slot 128 (25 * (25 + 1)) (oddOut 25 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 3) = 1 := by
  rw [gramOutP25N3.1, gramOutP25N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B0 : ℕ := precomputed% 20800 0x961836f16684d9a9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 0 : ℤ) * pairsWide 650 oddOutLitP25N0)
      ((gramNodeWeight 25 1 : ℤ) * pairsWide 650 oddOutLitP25N1))
      ((gramNodeWeight 25 2 : ℤ) * pairsWide 650 oddOutLitP25N2))
      ((gramNodeWeight 25 3 : ℤ) * pairsWide 650 oddOutLitP25N3))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B0 : (oddSumLitP25B0 : ℤ) =
    (gramNodeWeight 25 0 : ℤ) * pairsWide 650 (oddOut 25 0) +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 650 (oddOut 25 1) +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 650 (oddOut 25 2) +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 650 (oddOut 25 3) + zBias 256 650 := by
  rw [gramOutP25N0.1, gramOutP25N1.1, gramOutP25N2.1, gramOutP25N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B0 : ℕ := precomputed% 12160 0x0ad519d5a19511c4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 0 : ℤ) * pairsWide 380 evenOutLitP25N0)
      ((gramNodeWeight 25 1 : ℤ) * pairsWide 380 evenOutLitP25N1))
      ((gramNodeWeight 25 2 : ℤ) * pairsWide 380 evenOutLitP25N2))
      ((gramNodeWeight 25 3 : ℤ) * pairsWide 380 evenOutLitP25N3))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B0 : (evenSumLitP25B0 : ℤ) =
    (gramNodeWeight 25 0 : ℤ) * pairsWide 380 (evenOut 25 0) +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 380 (evenOut 25 1) +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 380 (evenOut 25 2) +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 380 (evenOut 25 3) + zBias 256 380 := by
  rw [gramOutP25N0.2, gramOutP25N1.2, gramOutP25N2.2, gramOutP25N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `25`, odd sector. -/
def oddOutLitP25N4 : ℕ := precomputed% 10816 0xef5cd6f327babc41
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP25) (slot (80 * 1260) 9 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `25`, even sector. -/
def evenOutLitP25N4 : ℕ := precomputed% 6400 0x6e7ccc6c67f8568b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP25) (slot (80 * 1257) 9 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N4 : oddOut 25 4 = oddOutLitP25N4 ∧
    evenOut 25 4 = evenOutLitP25N4 := by
  have h0 := oddGramNodesP25_spec 8
  have h1 := oddGramNodesP25_spec 9
  have h2 := evenGramNodesP25_spec 8
  have h3 := evenGramNodesP25_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N4 : slot 128 (25 * (25 + 1)) (oddOut 25 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 4) = 1 := by
  rw [gramOutP25N4.1, gramOutP25N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `25`, odd sector. -/
def oddOutLitP25N5 : ℕ := precomputed% 10816 0xa74e1f85438c4d3c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP25) (slot (80 * 1260) 11 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `25`, even sector. -/
def evenOutLitP25N5 : ℕ := precomputed% 6400 0xb171760461880c3d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP25) (slot (80 * 1257) 11 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N5 : oddOut 25 5 = oddOutLitP25N5 ∧
    evenOut 25 5 = evenOutLitP25N5 := by
  have h0 := oddGramNodesP25_spec 10
  have h1 := oddGramNodesP25_spec 11
  have h2 := evenGramNodesP25_spec 10
  have h3 := evenGramNodesP25_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N5 : slot 128 (25 * (25 + 1)) (oddOut 25 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 5) = 1 := by
  rw [gramOutP25N5.1, gramOutP25N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `25`, odd sector. -/
def oddOutLitP25N6 : ℕ := precomputed% 10816 0x18c54a6ee8ce03b7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP25) (slot (80 * 1260) 13 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `25`, even sector. -/
def evenOutLitP25N6 : ℕ := precomputed% 6400 0xa21c747dc8ab8887
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP25) (slot (80 * 1257) 13 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N6 : oddOut 25 6 = oddOutLitP25N6 ∧
    evenOut 25 6 = evenOutLitP25N6 := by
  have h0 := oddGramNodesP25_spec 12
  have h1 := oddGramNodesP25_spec 13
  have h2 := evenGramNodesP25_spec 12
  have h3 := evenGramNodesP25_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N6 : slot 128 (25 * (25 + 1)) (oddOut 25 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 6) = 1 := by
  rw [gramOutP25N6.1, gramOutP25N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `25`, odd sector. -/
def oddOutLitP25N7 : ℕ := precomputed% 10816 0x551b2647a7f43e37
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP25) (slot (80 * 1260) 15 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `25`, even sector. -/
def evenOutLitP25N7 : ℕ := precomputed% 6400 0x0069d10356f24d40
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP25) (slot (80 * 1257) 15 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N7 : oddOut 25 7 = oddOutLitP25N7 ∧
    evenOut 25 7 = evenOutLitP25N7 := by
  have h0 := oddGramNodesP25_spec 14
  have h1 := oddGramNodesP25_spec 15
  have h2 := evenGramNodesP25_spec 14
  have h3 := evenGramNodesP25_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N7 : slot 128 (25 * (25 + 1)) (oddOut 25 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 7) = 1 := by
  rw [gramOutP25N7.1, gramOutP25N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B1 : ℕ := precomputed% 20800 0xbf781354c813654f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 4 : ℤ) * pairsWide 650 oddOutLitP25N4)
      ((gramNodeWeight 25 5 : ℤ) * pairsWide 650 oddOutLitP25N5))
      ((gramNodeWeight 25 6 : ℤ) * pairsWide 650 oddOutLitP25N6))
      ((gramNodeWeight 25 7 : ℤ) * pairsWide 650 oddOutLitP25N7))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B1 : (oddSumLitP25B1 : ℤ) =
    (gramNodeWeight 25 4 : ℤ) * pairsWide 650 (oddOut 25 4) +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 650 (oddOut 25 5) +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 650 (oddOut 25 6) +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 650 (oddOut 25 7) + zBias 256 650 := by
  rw [gramOutP25N4.1, gramOutP25N5.1, gramOutP25N6.1, gramOutP25N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B1 : ℕ := precomputed% 12160 0x80c22aefc315c1ac
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 4 : ℤ) * pairsWide 380 evenOutLitP25N4)
      ((gramNodeWeight 25 5 : ℤ) * pairsWide 380 evenOutLitP25N5))
      ((gramNodeWeight 25 6 : ℤ) * pairsWide 380 evenOutLitP25N6))
      ((gramNodeWeight 25 7 : ℤ) * pairsWide 380 evenOutLitP25N7))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B1 : (evenSumLitP25B1 : ℤ) =
    (gramNodeWeight 25 4 : ℤ) * pairsWide 380 (evenOut 25 4) +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 380 (evenOut 25 5) +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 380 (evenOut 25 6) +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 380 (evenOut 25 7) + zBias 256 380 := by
  rw [gramOutP25N4.2, gramOutP25N5.2, gramOutP25N6.2, gramOutP25N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
