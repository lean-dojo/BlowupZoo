/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `19`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `19`, odd sector. -/
def oddOutLitP19N8 : ℕ := precomputed% 10816 0x09b1114248eba313
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP19) (slot (80 * 1260) 17 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `19`, even sector. -/
def evenOutLitP19N8 : ℕ := precomputed% 6400 0xe02ef835bfcc6112
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP19) (slot (80 * 1257) 17 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N8 : oddOut 19 8 = oddOutLitP19N8 ∧
    evenOut 19 8 = evenOutLitP19N8 := by
  have h0 := oddGramNodesP19_spec 16
  have h1 := oddGramNodesP19_spec 17
  have h2 := evenGramNodesP19_spec 16
  have h3 := evenGramNodesP19_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N8 : slot 128 (25 * (25 + 1)) (oddOut 19 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 8) = 1 := by
  rw [gramOutP19N8.1, gramOutP19N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `19`, odd sector. -/
def oddOutLitP19N9 : ℕ := precomputed% 10816 0xacd3578e822830af
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP19) (slot (80 * 1260) 19 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `19`, even sector. -/
def evenOutLitP19N9 : ℕ := precomputed% 6400 0xafe736c0afb56d4f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP19) (slot (80 * 1257) 19 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N9 : oddOut 19 9 = oddOutLitP19N9 ∧
    evenOut 19 9 = evenOutLitP19N9 := by
  have h0 := oddGramNodesP19_spec 18
  have h1 := oddGramNodesP19_spec 19
  have h2 := evenGramNodesP19_spec 18
  have h3 := evenGramNodesP19_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N9 : slot 128 (25 * (25 + 1)) (oddOut 19 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 9) = 1 := by
  rw [gramOutP19N9.1, gramOutP19N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `19`, odd sector. -/
def oddOutLitP19N10 : ℕ := precomputed% 10816 0x8e2d57e1a185fd18
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP19) (slot (80 * 1260) 21 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `19`, even sector. -/
def evenOutLitP19N10 : ℕ := precomputed% 6400 0x9d19ddd65a90df7d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP19) (slot (80 * 1257) 21 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N10 : oddOut 19 10 = oddOutLitP19N10 ∧
    evenOut 19 10 = evenOutLitP19N10 := by
  have h0 := oddGramNodesP19_spec 20
  have h1 := oddGramNodesP19_spec 21
  have h2 := evenGramNodesP19_spec 20
  have h3 := evenGramNodesP19_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N10 : slot 128 (25 * (25 + 1)) (oddOut 19 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 10) = 1 := by
  rw [gramOutP19N10.1, gramOutP19N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `19`, odd sector. -/
def oddOutLitP19N11 : ℕ := precomputed% 10816 0x64692ca06b07bc1d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP19) (slot (80 * 1260) 23 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `19`, even sector. -/
def evenOutLitP19N11 : ℕ := precomputed% 6400 0x3325034b983d469f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP19) (slot (80 * 1257) 23 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N11 : oddOut 19 11 = oddOutLitP19N11 ∧
    evenOut 19 11 = evenOutLitP19N11 := by
  have h0 := oddGramNodesP19_spec 22
  have h1 := oddGramNodesP19_spec 23
  have h2 := evenGramNodesP19_spec 22
  have h3 := evenGramNodesP19_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N11 : slot 128 (25 * (25 + 1)) (oddOut 19 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 11) = 1 := by
  rw [gramOutP19N11.1, gramOutP19N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B2 : ℕ := precomputed% 20800 0xaf32cc83852ddaab
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 8 : ℤ) * pairsWide 650 oddOutLitP19N8)
      ((gramNodeWeight 19 9 : ℤ) * pairsWide 650 oddOutLitP19N9))
      ((gramNodeWeight 19 10 : ℤ) * pairsWide 650 oddOutLitP19N10))
      ((gramNodeWeight 19 11 : ℤ) * pairsWide 650 oddOutLitP19N11))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B2 : (oddSumLitP19B2 : ℤ) =
    (gramNodeWeight 19 8 : ℤ) * pairsWide 650 (oddOut 19 8) +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 650 (oddOut 19 9) +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 650 (oddOut 19 10) +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 650 (oddOut 19 11) + zBias 256 650 := by
  rw [gramOutP19N8.1, gramOutP19N9.1, gramOutP19N10.1, gramOutP19N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B2 : ℕ := precomputed% 12160 0xc4cb994b45ae0422
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 8 : ℤ) * pairsWide 380 evenOutLitP19N8)
      ((gramNodeWeight 19 9 : ℤ) * pairsWide 380 evenOutLitP19N9))
      ((gramNodeWeight 19 10 : ℤ) * pairsWide 380 evenOutLitP19N10))
      ((gramNodeWeight 19 11 : ℤ) * pairsWide 380 evenOutLitP19N11))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B2 : (evenSumLitP19B2 : ℤ) =
    (gramNodeWeight 19 8 : ℤ) * pairsWide 380 (evenOut 19 8) +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 380 (evenOut 19 9) +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 380 (evenOut 19 10) +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 380 (evenOut 19 11) + zBias 256 380 := by
  rw [gramOutP19N8.2, gramOutP19N9.2, gramOutP19N10.2, gramOutP19N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `19`, odd sector. -/
def oddOutLitP19N12 : ℕ := precomputed% 10816 0xfa5bb143ebbfe01c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP19) (slot (80 * 1260) 25 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `19`, even sector. -/
def evenOutLitP19N12 : ℕ := precomputed% 6400 0x662dcd4bb6f13045
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP19) (slot (80 * 1257) 25 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N12 : oddOut 19 12 = oddOutLitP19N12 ∧
    evenOut 19 12 = evenOutLitP19N12 := by
  have h0 := oddGramNodesP19_spec 24
  have h1 := oddGramNodesP19_spec 25
  have h2 := evenGramNodesP19_spec 24
  have h3 := evenGramNodesP19_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N12 : slot 128 (25 * (25 + 1)) (oddOut 19 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 12) = 1 := by
  rw [gramOutP19N12.1, gramOutP19N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `19`, odd sector. -/
def oddOutLitP19N13 : ℕ := precomputed% 10816 0x317170caa8acfb28
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP19) (slot (80 * 1260) 27 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `19`, even sector. -/
def evenOutLitP19N13 : ℕ := precomputed% 6400 0xe0a44ca3374ecb65
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP19) (slot (80 * 1257) 27 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N13 : oddOut 19 13 = oddOutLitP19N13 ∧
    evenOut 19 13 = evenOutLitP19N13 := by
  have h0 := oddGramNodesP19_spec 26
  have h1 := oddGramNodesP19_spec 27
  have h2 := evenGramNodesP19_spec 26
  have h3 := evenGramNodesP19_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N13 : slot 128 (25 * (25 + 1)) (oddOut 19 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 13) = 1 := by
  rw [gramOutP19N13.1, gramOutP19N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `19`, odd sector. -/
def oddOutLitP19N14 : ℕ := precomputed% 10816 0xc1a77b1d7c47605d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP19) (slot (80 * 1260) 29 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `19`, even sector. -/
def evenOutLitP19N14 : ℕ := precomputed% 6400 0xae4c153b04979f79
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP19) (slot (80 * 1257) 29 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N14 : oddOut 19 14 = oddOutLitP19N14 ∧
    evenOut 19 14 = evenOutLitP19N14 := by
  have h0 := oddGramNodesP19_spec 28
  have h1 := oddGramNodesP19_spec 29
  have h2 := evenGramNodesP19_spec 28
  have h3 := evenGramNodesP19_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N14 : slot 128 (25 * (25 + 1)) (oddOut 19 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 14) = 1 := by
  rw [gramOutP19N14.1, gramOutP19N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `19`, odd sector. -/
def oddOutLitP19N15 : ℕ := precomputed% 10816 0xa805a6e5393bef5d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 19 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP19) (slot (80 * 1260) 31 oddGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `19`, even sector. -/
def evenOutLitP19N15 : ℕ := precomputed% 6400 0x75eca6f4149e1e07
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 19 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP19) (slot (80 * 1257) 31 evenGramNodesP19)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `19` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 19 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP19N15 : oddOut 19 15 = oddOutLitP19N15 ∧
    evenOut 19 15 = evenOutLitP19N15 := by
  have h0 := oddGramNodesP19_spec 30
  have h1 := oddGramNodesP19_spec 31
  have h2 := evenGramNodesP19_spec 30
  have h3 := evenGramNodesP19_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `19`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP19N15 : slot 128 (25 * (25 + 1)) (oddOut 19 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 19 15) = 1 := by
  rw [gramOutP19N15.1, gramOutP19N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `19`, odd sector, plus the
bias. -/
def oddSumLitP19B3 : ℕ := precomputed% 20800 0xcc64caca5f0181ac
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 12 : ℤ) * pairsWide 650 oddOutLitP19N12)
      ((gramNodeWeight 19 13 : ℤ) * pairsWide 650 oddOutLitP19N13))
      ((gramNodeWeight 19 14 : ℤ) * pairsWide 650 oddOutLitP19N14))
      ((gramNodeWeight 19 15 : ℤ) * pairsWide 650 oddOutLitP19N15))
    (zBias 256 650)))

/-- On panel `19`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP19B3 : (oddSumLitP19B3 : ℤ) =
    (gramNodeWeight 19 12 : ℤ) * pairsWide 650 (oddOut 19 12) +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 650 (oddOut 19 13) +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 650 (oddOut 19 14) +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 650 (oddOut 19 15) + zBias 256 650 := by
  rw [gramOutP19N12.1, gramOutP19N13.1, gramOutP19N14.1, gramOutP19N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `19`, even sector, plus the
bias. -/
def evenSumLitP19B3 : ℕ := precomputed% 12160 0x04c7178a2a079f4a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 19 12 : ℤ) * pairsWide 380 evenOutLitP19N12)
      ((gramNodeWeight 19 13 : ℤ) * pairsWide 380 evenOutLitP19N13))
      ((gramNodeWeight 19 14 : ℤ) * pairsWide 380 evenOutLitP19N14))
      ((gramNodeWeight 19 15 : ℤ) * pairsWide 380 evenOutLitP19N15))
    (zBias 256 380)))

/-- On panel `19`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP19B3 : (evenSumLitP19B3 : ℤ) =
    (gramNodeWeight 19 12 : ℤ) * pairsWide 380 (evenOut 19 12) +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 380 (evenOut 19 13) +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 380 (evenOut 19 14) +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 380 (evenOut 19 15) + zBias 256 380 := by
  rw [gramOutP19N12.2, gramOutP19N13.2, gramOutP19N14.2, gramOutP19N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
