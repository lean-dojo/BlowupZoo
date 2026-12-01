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
# The Gram kernel at nodes `0`, …, `7` of panel `28`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `28`, odd sector. -/
def oddOutLitP28N0 : ℕ := precomputed% 10816 0x5f1218fa2415c5b0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP28) (slot (80 * 1260) 1 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `28`, even sector. -/
def evenOutLitP28N0 : ℕ := precomputed% 6400 0xf1da340ad8e80d64
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP28) (slot (80 * 1257) 1 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N0 : oddOut 28 0 = oddOutLitP28N0 ∧
    evenOut 28 0 = evenOutLitP28N0 := by
  have h0 := oddGramNodesP28_spec 0
  have h1 := oddGramNodesP28_spec 1
  have h2 := evenGramNodesP28_spec 0
  have h3 := evenGramNodesP28_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N0 : slot 128 (25 * (25 + 1)) (oddOut 28 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 0) = 1 := by
  rw [gramOutP28N0.1, gramOutP28N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `28`, odd sector. -/
def oddOutLitP28N1 : ℕ := precomputed% 10816 0x8bfdc40ac87ca36b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP28) (slot (80 * 1260) 3 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `28`, even sector. -/
def evenOutLitP28N1 : ℕ := precomputed% 6400 0xfbf84ca189092250
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP28) (slot (80 * 1257) 3 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N1 : oddOut 28 1 = oddOutLitP28N1 ∧
    evenOut 28 1 = evenOutLitP28N1 := by
  have h0 := oddGramNodesP28_spec 2
  have h1 := oddGramNodesP28_spec 3
  have h2 := evenGramNodesP28_spec 2
  have h3 := evenGramNodesP28_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N1 : slot 128 (25 * (25 + 1)) (oddOut 28 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 1) = 1 := by
  rw [gramOutP28N1.1, gramOutP28N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `28`, odd sector. -/
def oddOutLitP28N2 : ℕ := precomputed% 10816 0xf062d915ccbedfc3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP28) (slot (80 * 1260) 5 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `28`, even sector. -/
def evenOutLitP28N2 : ℕ := precomputed% 6400 0xfcb528ab8dba814d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP28) (slot (80 * 1257) 5 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N2 : oddOut 28 2 = oddOutLitP28N2 ∧
    evenOut 28 2 = evenOutLitP28N2 := by
  have h0 := oddGramNodesP28_spec 4
  have h1 := oddGramNodesP28_spec 5
  have h2 := evenGramNodesP28_spec 4
  have h3 := evenGramNodesP28_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N2 : slot 128 (25 * (25 + 1)) (oddOut 28 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 2) = 1 := by
  rw [gramOutP28N2.1, gramOutP28N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `28`, odd sector. -/
def oddOutLitP28N3 : ℕ := precomputed% 10816 0x3d2328245e3a1b85
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP28) (slot (80 * 1260) 7 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `28`, even sector. -/
def evenOutLitP28N3 : ℕ := precomputed% 6400 0x3f63fe9a2a254354
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP28) (slot (80 * 1257) 7 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N3 : oddOut 28 3 = oddOutLitP28N3 ∧
    evenOut 28 3 = evenOutLitP28N3 := by
  have h0 := oddGramNodesP28_spec 6
  have h1 := oddGramNodesP28_spec 7
  have h2 := evenGramNodesP28_spec 6
  have h3 := evenGramNodesP28_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N3 : slot 128 (25 * (25 + 1)) (oddOut 28 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 3) = 1 := by
  rw [gramOutP28N3.1, gramOutP28N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B0 : ℕ := precomputed% 20800 0xfe072bb4b50d9995
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 0 : ℤ) * pairsWide 650 oddOutLitP28N0)
      ((gramNodeWeight 28 1 : ℤ) * pairsWide 650 oddOutLitP28N1))
      ((gramNodeWeight 28 2 : ℤ) * pairsWide 650 oddOutLitP28N2))
      ((gramNodeWeight 28 3 : ℤ) * pairsWide 650 oddOutLitP28N3))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B0 : (oddSumLitP28B0 : ℤ) =
    (gramNodeWeight 28 0 : ℤ) * pairsWide 650 (oddOut 28 0) +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 650 (oddOut 28 1) +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 650 (oddOut 28 2) +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 650 (oddOut 28 3) + zBias 256 650 := by
  rw [gramOutP28N0.1, gramOutP28N1.1, gramOutP28N2.1, gramOutP28N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B0 : ℕ := precomputed% 12160 0x19818ca015cae151
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 0 : ℤ) * pairsWide 380 evenOutLitP28N0)
      ((gramNodeWeight 28 1 : ℤ) * pairsWide 380 evenOutLitP28N1))
      ((gramNodeWeight 28 2 : ℤ) * pairsWide 380 evenOutLitP28N2))
      ((gramNodeWeight 28 3 : ℤ) * pairsWide 380 evenOutLitP28N3))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B0 : (evenSumLitP28B0 : ℤ) =
    (gramNodeWeight 28 0 : ℤ) * pairsWide 380 (evenOut 28 0) +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 380 (evenOut 28 1) +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 380 (evenOut 28 2) +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 380 (evenOut 28 3) + zBias 256 380 := by
  rw [gramOutP28N0.2, gramOutP28N1.2, gramOutP28N2.2, gramOutP28N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `28`, odd sector. -/
def oddOutLitP28N4 : ℕ := precomputed% 10816 0xb58594a54e6cd87e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP28) (slot (80 * 1260) 9 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `28`, even sector. -/
def evenOutLitP28N4 : ℕ := precomputed% 6400 0xb7bd0c8b2a1ddbc7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP28) (slot (80 * 1257) 9 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N4 : oddOut 28 4 = oddOutLitP28N4 ∧
    evenOut 28 4 = evenOutLitP28N4 := by
  have h0 := oddGramNodesP28_spec 8
  have h1 := oddGramNodesP28_spec 9
  have h2 := evenGramNodesP28_spec 8
  have h3 := evenGramNodesP28_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N4 : slot 128 (25 * (25 + 1)) (oddOut 28 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 4) = 1 := by
  rw [gramOutP28N4.1, gramOutP28N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `28`, odd sector. -/
def oddOutLitP28N5 : ℕ := precomputed% 10816 0x7b9ec1fad4b08248
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP28) (slot (80 * 1260) 11 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `28`, even sector. -/
def evenOutLitP28N5 : ℕ := precomputed% 6400 0x05c0bf690f5b8661
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP28) (slot (80 * 1257) 11 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N5 : oddOut 28 5 = oddOutLitP28N5 ∧
    evenOut 28 5 = evenOutLitP28N5 := by
  have h0 := oddGramNodesP28_spec 10
  have h1 := oddGramNodesP28_spec 11
  have h2 := evenGramNodesP28_spec 10
  have h3 := evenGramNodesP28_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N5 : slot 128 (25 * (25 + 1)) (oddOut 28 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 5) = 1 := by
  rw [gramOutP28N5.1, gramOutP28N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `28`, odd sector. -/
def oddOutLitP28N6 : ℕ := precomputed% 10816 0x68e09a6b8c0dcf8f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP28) (slot (80 * 1260) 13 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `28`, even sector. -/
def evenOutLitP28N6 : ℕ := precomputed% 6400 0x1e292f143b12cc55
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP28) (slot (80 * 1257) 13 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N6 : oddOut 28 6 = oddOutLitP28N6 ∧
    evenOut 28 6 = evenOutLitP28N6 := by
  have h0 := oddGramNodesP28_spec 12
  have h1 := oddGramNodesP28_spec 13
  have h2 := evenGramNodesP28_spec 12
  have h3 := evenGramNodesP28_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N6 : slot 128 (25 * (25 + 1)) (oddOut 28 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 6) = 1 := by
  rw [gramOutP28N6.1, gramOutP28N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `28`, odd sector. -/
def oddOutLitP28N7 : ℕ := precomputed% 10816 0xcbb2bf63de83dc18
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 28 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP28) (slot (80 * 1260) 15 oddGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `28`, even sector. -/
def evenOutLitP28N7 : ℕ := precomputed% 6400 0x992dc27d661fd88e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 28 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP28) (slot (80 * 1257) 15 evenGramNodesP28)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `28` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 28 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP28N7 : oddOut 28 7 = oddOutLitP28N7 ∧
    evenOut 28 7 = evenOutLitP28N7 := by
  have h0 := oddGramNodesP28_spec 14
  have h1 := oddGramNodesP28_spec 15
  have h2 := evenGramNodesP28_spec 14
  have h3 := evenGramNodesP28_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `28`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP28N7 : slot 128 (25 * (25 + 1)) (oddOut 28 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 28 7) = 1 := by
  rw [gramOutP28N7.1, gramOutP28N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `28`, odd sector, plus the
bias. -/
def oddSumLitP28B1 : ℕ := precomputed% 20800 0xe42854686b87a8c7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 4 : ℤ) * pairsWide 650 oddOutLitP28N4)
      ((gramNodeWeight 28 5 : ℤ) * pairsWide 650 oddOutLitP28N5))
      ((gramNodeWeight 28 6 : ℤ) * pairsWide 650 oddOutLitP28N6))
      ((gramNodeWeight 28 7 : ℤ) * pairsWide 650 oddOutLitP28N7))
    (zBias 256 650)))

/-- On panel `28`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP28B1 : (oddSumLitP28B1 : ℤ) =
    (gramNodeWeight 28 4 : ℤ) * pairsWide 650 (oddOut 28 4) +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 650 (oddOut 28 5) +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 650 (oddOut 28 6) +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 650 (oddOut 28 7) + zBias 256 650 := by
  rw [gramOutP28N4.1, gramOutP28N5.1, gramOutP28N6.1, gramOutP28N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `28`, even sector, plus the
bias. -/
def evenSumLitP28B1 : ℕ := precomputed% 12160 0x6cb02ee67df80f28
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 28 4 : ℤ) * pairsWide 380 evenOutLitP28N4)
      ((gramNodeWeight 28 5 : ℤ) * pairsWide 380 evenOutLitP28N5))
      ((gramNodeWeight 28 6 : ℤ) * pairsWide 380 evenOutLitP28N6))
      ((gramNodeWeight 28 7 : ℤ) * pairsWide 380 evenOutLitP28N7))
    (zBias 256 380)))

/-- On panel `28`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP28B1 : (evenSumLitP28B1 : ℤ) =
    (gramNodeWeight 28 4 : ℤ) * pairsWide 380 (evenOut 28 4) +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 380 (evenOut 28 5) +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 380 (evenOut 28 6) +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 380 (evenOut 28 7) + zBias 256 380 := by
  rw [gramOutP28N4.2, gramOutP28N5.2, gramOutP28N6.2, gramOutP28N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
