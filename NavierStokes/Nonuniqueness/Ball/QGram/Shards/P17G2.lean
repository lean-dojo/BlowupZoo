/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `17`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `17`, odd sector. -/
def oddOutLitP17N16 : ℕ := precomputed% 10816 0xf2d037e24178b964
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP17) (slot (80 * 1260) 33 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `17`, even sector. -/
def evenOutLitP17N16 : ℕ := precomputed% 6400 0x8b0a8c7ce9ed7e15
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP17) (slot (80 * 1257) 33 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N16 : oddOut 17 16 = oddOutLitP17N16 ∧
    evenOut 17 16 = evenOutLitP17N16 := by
  have h0 := oddGramNodesP17_spec 32
  have h1 := oddGramNodesP17_spec 33
  have h2 := evenGramNodesP17_spec 32
  have h3 := evenGramNodesP17_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N16 : slot 128 (25 * (25 + 1)) (oddOut 17 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 16) = 1 := by
  rw [gramOutP17N16.1, gramOutP17N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `17`, odd sector. -/
def oddOutLitP17N17 : ℕ := precomputed% 10816 0x2fa75022e7d1976a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP17) (slot (80 * 1260) 35 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `17`, even sector. -/
def evenOutLitP17N17 : ℕ := precomputed% 6400 0x67b1e7115cfc141c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP17) (slot (80 * 1257) 35 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N17 : oddOut 17 17 = oddOutLitP17N17 ∧
    evenOut 17 17 = evenOutLitP17N17 := by
  have h0 := oddGramNodesP17_spec 34
  have h1 := oddGramNodesP17_spec 35
  have h2 := evenGramNodesP17_spec 34
  have h3 := evenGramNodesP17_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N17 : slot 128 (25 * (25 + 1)) (oddOut 17 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 17) = 1 := by
  rw [gramOutP17N17.1, gramOutP17N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `17`, odd sector. -/
def oddOutLitP17N18 : ℕ := precomputed% 10816 0x320aa7222403cad9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP17) (slot (80 * 1260) 37 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `17`, even sector. -/
def evenOutLitP17N18 : ℕ := precomputed% 6400 0x5c2fe9c0de5742b8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP17) (slot (80 * 1257) 37 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N18 : oddOut 17 18 = oddOutLitP17N18 ∧
    evenOut 17 18 = evenOutLitP17N18 := by
  have h0 := oddGramNodesP17_spec 36
  have h1 := oddGramNodesP17_spec 37
  have h2 := evenGramNodesP17_spec 36
  have h3 := evenGramNodesP17_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N18 : slot 128 (25 * (25 + 1)) (oddOut 17 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 18) = 1 := by
  rw [gramOutP17N18.1, gramOutP17N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `17`, odd sector. -/
def oddOutLitP17N19 : ℕ := precomputed% 10816 0x839e5e5213e92a71
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP17) (slot (80 * 1260) 39 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `17`, even sector. -/
def evenOutLitP17N19 : ℕ := precomputed% 6400 0x435e594f70a11ac5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP17) (slot (80 * 1257) 39 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N19 : oddOut 17 19 = oddOutLitP17N19 ∧
    evenOut 17 19 = evenOutLitP17N19 := by
  have h0 := oddGramNodesP17_spec 38
  have h1 := oddGramNodesP17_spec 39
  have h2 := evenGramNodesP17_spec 38
  have h3 := evenGramNodesP17_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N19 : slot 128 (25 * (25 + 1)) (oddOut 17 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 19) = 1 := by
  rw [gramOutP17N19.1, gramOutP17N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `17`, odd sector, plus the
bias. -/
def oddSumLitP17B4 : ℕ := precomputed% 20800 0x8d4e7a6a4a1e2a4e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 16 : ℤ) * pairsWide 650 oddOutLitP17N16)
      ((gramNodeWeight 17 17 : ℤ) * pairsWide 650 oddOutLitP17N17))
      ((gramNodeWeight 17 18 : ℤ) * pairsWide 650 oddOutLitP17N18))
      ((gramNodeWeight 17 19 : ℤ) * pairsWide 650 oddOutLitP17N19))
    (zBias 256 650)))

/-- On panel `17`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP17B4 : (oddSumLitP17B4 : ℤ) =
    (gramNodeWeight 17 16 : ℤ) * pairsWide 650 (oddOut 17 16) +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 650 (oddOut 17 17) +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 650 (oddOut 17 18) +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 650 (oddOut 17 19) + zBias 256 650 := by
  rw [gramOutP17N16.1, gramOutP17N17.1, gramOutP17N18.1, gramOutP17N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `17`, even sector, plus the
bias. -/
def evenSumLitP17B4 : ℕ := precomputed% 12160 0x1f5263485d054157
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 16 : ℤ) * pairsWide 380 evenOutLitP17N16)
      ((gramNodeWeight 17 17 : ℤ) * pairsWide 380 evenOutLitP17N17))
      ((gramNodeWeight 17 18 : ℤ) * pairsWide 380 evenOutLitP17N18))
      ((gramNodeWeight 17 19 : ℤ) * pairsWide 380 evenOutLitP17N19))
    (zBias 256 380)))

/-- On panel `17`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP17B4 : (evenSumLitP17B4 : ℤ) =
    (gramNodeWeight 17 16 : ℤ) * pairsWide 380 (evenOut 17 16) +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 380 (evenOut 17 17) +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 380 (evenOut 17 18) +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 380 (evenOut 17 19) + zBias 256 380 := by
  rw [gramOutP17N16.2, gramOutP17N17.2, gramOutP17N18.2, gramOutP17N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `17`, odd sector. -/
def oddOutLitP17N20 : ℕ := precomputed% 10816 0x78d8e2f88e30ccf4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP17) (slot (80 * 1260) 41 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `17`, even sector. -/
def evenOutLitP17N20 : ℕ := precomputed% 6400 0xe6578336da7b3a21
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP17) (slot (80 * 1257) 41 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N20 : oddOut 17 20 = oddOutLitP17N20 ∧
    evenOut 17 20 = evenOutLitP17N20 := by
  have h0 := oddGramNodesP17_spec 40
  have h1 := oddGramNodesP17_spec 41
  have h2 := evenGramNodesP17_spec 40
  have h3 := evenGramNodesP17_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N20 : slot 128 (25 * (25 + 1)) (oddOut 17 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 20) = 1 := by
  rw [gramOutP17N20.1, gramOutP17N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `17`, odd sector. -/
def oddOutLitP17N21 : ℕ := precomputed% 10816 0x68f520035757a2a5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP17) (slot (80 * 1260) 43 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `17`, even sector. -/
def evenOutLitP17N21 : ℕ := precomputed% 6400 0x901f463afe853369
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP17) (slot (80 * 1257) 43 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N21 : oddOut 17 21 = oddOutLitP17N21 ∧
    evenOut 17 21 = evenOutLitP17N21 := by
  have h0 := oddGramNodesP17_spec 42
  have h1 := oddGramNodesP17_spec 43
  have h2 := evenGramNodesP17_spec 42
  have h3 := evenGramNodesP17_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N21 : slot 128 (25 * (25 + 1)) (oddOut 17 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 21) = 1 := by
  rw [gramOutP17N21.1, gramOutP17N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `17`, odd sector. -/
def oddOutLitP17N22 : ℕ := precomputed% 10816 0x5d0809356e22ec43
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP17) (slot (80 * 1260) 45 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `17`, even sector. -/
def evenOutLitP17N22 : ℕ := precomputed% 6400 0x9ea8478f350a8412
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP17) (slot (80 * 1257) 45 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N22 : oddOut 17 22 = oddOutLitP17N22 ∧
    evenOut 17 22 = evenOutLitP17N22 := by
  have h0 := oddGramNodesP17_spec 44
  have h1 := oddGramNodesP17_spec 45
  have h2 := evenGramNodesP17_spec 44
  have h3 := evenGramNodesP17_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N22 : slot 128 (25 * (25 + 1)) (oddOut 17 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 22) = 1 := by
  rw [gramOutP17N22.1, gramOutP17N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `17`, odd sector. -/
def oddOutLitP17N23 : ℕ := precomputed% 10816 0x2206983b7074a2f5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 17 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP17) (slot (80 * 1260) 47 oddGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `17`, even sector. -/
def evenOutLitP17N23 : ℕ := precomputed% 6400 0x2a0c741611972377
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 17 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP17) (slot (80 * 1257) 47 evenGramNodesP17)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `17` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 17 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP17N23 : oddOut 17 23 = oddOutLitP17N23 ∧
    evenOut 17 23 = evenOutLitP17N23 := by
  have h0 := oddGramNodesP17_spec 46
  have h1 := oddGramNodesP17_spec 47
  have h2 := evenGramNodesP17_spec 46
  have h3 := evenGramNodesP17_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `17`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP17N23 : slot 128 (25 * (25 + 1)) (oddOut 17 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 17 23) = 1 := by
  rw [gramOutP17N23.1, gramOutP17N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `17`, odd sector, plus the
bias. -/
def oddSumLitP17B5 : ℕ := precomputed% 20800 0xb19c3c34bea02961
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 20 : ℤ) * pairsWide 650 oddOutLitP17N20)
      ((gramNodeWeight 17 21 : ℤ) * pairsWide 650 oddOutLitP17N21))
      ((gramNodeWeight 17 22 : ℤ) * pairsWide 650 oddOutLitP17N22))
      ((gramNodeWeight 17 23 : ℤ) * pairsWide 650 oddOutLitP17N23))
    (zBias 256 650)))

/-- On panel `17`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP17B5 : (oddSumLitP17B5 : ℤ) =
    (gramNodeWeight 17 20 : ℤ) * pairsWide 650 (oddOut 17 20) +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 650 (oddOut 17 21) +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 650 (oddOut 17 22) +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 650 (oddOut 17 23) + zBias 256 650 := by
  rw [gramOutP17N20.1, gramOutP17N21.1, gramOutP17N22.1, gramOutP17N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `17`, even sector, plus the
bias. -/
def evenSumLitP17B5 : ℕ := precomputed% 12160 0x4942f1adf083a4b3
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 17 20 : ℤ) * pairsWide 380 evenOutLitP17N20)
      ((gramNodeWeight 17 21 : ℤ) * pairsWide 380 evenOutLitP17N21))
      ((gramNodeWeight 17 22 : ℤ) * pairsWide 380 evenOutLitP17N22))
      ((gramNodeWeight 17 23 : ℤ) * pairsWide 380 evenOutLitP17N23))
    (zBias 256 380)))

/-- On panel `17`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP17B5 : (evenSumLitP17B5 : ℤ) =
    (gramNodeWeight 17 20 : ℤ) * pairsWide 380 (evenOut 17 20) +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 380 (evenOut 17 21) +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 380 (evenOut 17 22) +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 380 (evenOut 17 23) + zBias 256 380 := by
  rw [gramOutP17N20.2, gramOutP17N21.2, gramOutP17N22.2, gramOutP17N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
