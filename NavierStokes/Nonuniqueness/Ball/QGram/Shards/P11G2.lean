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
# The Gram kernel at nodes `16`, …, `23` of panel `11`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `11`, odd sector. -/
def oddOutLitP11N16 : ℕ := precomputed% 10816 0x654c2dd5610f0e4a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP11) (slot (80 * 1260) 33 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `11`, even sector. -/
def evenOutLitP11N16 : ℕ := precomputed% 6400 0xbaf2185d0c20f83d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP11) (slot (80 * 1257) 33 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N16 : oddOut 11 16 = oddOutLitP11N16 ∧
    evenOut 11 16 = evenOutLitP11N16 := by
  have h0 := oddGramNodesP11_spec 32
  have h1 := oddGramNodesP11_spec 33
  have h2 := evenGramNodesP11_spec 32
  have h3 := evenGramNodesP11_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N16 : slot 128 (25 * (25 + 1)) (oddOut 11 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 16) = 1 := by
  rw [gramOutP11N16.1, gramOutP11N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `11`, odd sector. -/
def oddOutLitP11N17 : ℕ := precomputed% 10816 0xab3989905447bbdf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP11) (slot (80 * 1260) 35 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `11`, even sector. -/
def evenOutLitP11N17 : ℕ := precomputed% 6400 0x709ff270b0d7cecb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP11) (slot (80 * 1257) 35 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N17 : oddOut 11 17 = oddOutLitP11N17 ∧
    evenOut 11 17 = evenOutLitP11N17 := by
  have h0 := oddGramNodesP11_spec 34
  have h1 := oddGramNodesP11_spec 35
  have h2 := evenGramNodesP11_spec 34
  have h3 := evenGramNodesP11_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N17 : slot 128 (25 * (25 + 1)) (oddOut 11 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 17) = 1 := by
  rw [gramOutP11N17.1, gramOutP11N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `11`, odd sector. -/
def oddOutLitP11N18 : ℕ := precomputed% 10816 0x1e56f22c5118e42d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP11) (slot (80 * 1260) 37 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `11`, even sector. -/
def evenOutLitP11N18 : ℕ := precomputed% 6400 0xa4fdc58ab8544921
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP11) (slot (80 * 1257) 37 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N18 : oddOut 11 18 = oddOutLitP11N18 ∧
    evenOut 11 18 = evenOutLitP11N18 := by
  have h0 := oddGramNodesP11_spec 36
  have h1 := oddGramNodesP11_spec 37
  have h2 := evenGramNodesP11_spec 36
  have h3 := evenGramNodesP11_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N18 : slot 128 (25 * (25 + 1)) (oddOut 11 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 18) = 1 := by
  rw [gramOutP11N18.1, gramOutP11N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `11`, odd sector. -/
def oddOutLitP11N19 : ℕ := precomputed% 10816 0x947149f1354530f9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP11) (slot (80 * 1260) 39 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `11`, even sector. -/
def evenOutLitP11N19 : ℕ := precomputed% 6400 0xd129f707533a7d07
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP11) (slot (80 * 1257) 39 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N19 : oddOut 11 19 = oddOutLitP11N19 ∧
    evenOut 11 19 = evenOutLitP11N19 := by
  have h0 := oddGramNodesP11_spec 38
  have h1 := oddGramNodesP11_spec 39
  have h2 := evenGramNodesP11_spec 38
  have h3 := evenGramNodesP11_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N19 : slot 128 (25 * (25 + 1)) (oddOut 11 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 19) = 1 := by
  rw [gramOutP11N19.1, gramOutP11N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B4 : ℕ := precomputed% 20800 0xff89e8a8c712d4a5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 16 : ℤ) * pairsWide 650 oddOutLitP11N16)
      ((gramNodeWeight 11 17 : ℤ) * pairsWide 650 oddOutLitP11N17))
      ((gramNodeWeight 11 18 : ℤ) * pairsWide 650 oddOutLitP11N18))
      ((gramNodeWeight 11 19 : ℤ) * pairsWide 650 oddOutLitP11N19))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B4 : (oddSumLitP11B4 : ℤ) =
    (gramNodeWeight 11 16 : ℤ) * pairsWide 650 (oddOut 11 16) +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 650 (oddOut 11 17) +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 650 (oddOut 11 18) +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 650 (oddOut 11 19) + zBias 256 650 := by
  rw [gramOutP11N16.1, gramOutP11N17.1, gramOutP11N18.1, gramOutP11N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B4 : ℕ := precomputed% 12160 0xfc2c17cd892ce0fe
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 16 : ℤ) * pairsWide 380 evenOutLitP11N16)
      ((gramNodeWeight 11 17 : ℤ) * pairsWide 380 evenOutLitP11N17))
      ((gramNodeWeight 11 18 : ℤ) * pairsWide 380 evenOutLitP11N18))
      ((gramNodeWeight 11 19 : ℤ) * pairsWide 380 evenOutLitP11N19))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B4 : (evenSumLitP11B4 : ℤ) =
    (gramNodeWeight 11 16 : ℤ) * pairsWide 380 (evenOut 11 16) +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 380 (evenOut 11 17) +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 380 (evenOut 11 18) +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 380 (evenOut 11 19) + zBias 256 380 := by
  rw [gramOutP11N16.2, gramOutP11N17.2, gramOutP11N18.2, gramOutP11N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `11`, odd sector. -/
def oddOutLitP11N20 : ℕ := precomputed% 10816 0xf09e077219baa4cb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP11) (slot (80 * 1260) 41 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `11`, even sector. -/
def evenOutLitP11N20 : ℕ := precomputed% 6400 0xda8529d207e7b002
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP11) (slot (80 * 1257) 41 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N20 : oddOut 11 20 = oddOutLitP11N20 ∧
    evenOut 11 20 = evenOutLitP11N20 := by
  have h0 := oddGramNodesP11_spec 40
  have h1 := oddGramNodesP11_spec 41
  have h2 := evenGramNodesP11_spec 40
  have h3 := evenGramNodesP11_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N20 : slot 128 (25 * (25 + 1)) (oddOut 11 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 20) = 1 := by
  rw [gramOutP11N20.1, gramOutP11N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `11`, odd sector. -/
def oddOutLitP11N21 : ℕ := precomputed% 10816 0xa278fefa5a26ee7b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP11) (slot (80 * 1260) 43 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `11`, even sector. -/
def evenOutLitP11N21 : ℕ := precomputed% 6400 0xc6ca1ac08923e506
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP11) (slot (80 * 1257) 43 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N21 : oddOut 11 21 = oddOutLitP11N21 ∧
    evenOut 11 21 = evenOutLitP11N21 := by
  have h0 := oddGramNodesP11_spec 42
  have h1 := oddGramNodesP11_spec 43
  have h2 := evenGramNodesP11_spec 42
  have h3 := evenGramNodesP11_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N21 : slot 128 (25 * (25 + 1)) (oddOut 11 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 21) = 1 := by
  rw [gramOutP11N21.1, gramOutP11N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `11`, odd sector. -/
def oddOutLitP11N22 : ℕ := precomputed% 10816 0x38809c4f6fdbf838
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP11) (slot (80 * 1260) 45 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `11`, even sector. -/
def evenOutLitP11N22 : ℕ := precomputed% 6400 0xa888ad8eb9509c52
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP11) (slot (80 * 1257) 45 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N22 : oddOut 11 22 = oddOutLitP11N22 ∧
    evenOut 11 22 = evenOutLitP11N22 := by
  have h0 := oddGramNodesP11_spec 44
  have h1 := oddGramNodesP11_spec 45
  have h2 := evenGramNodesP11_spec 44
  have h3 := evenGramNodesP11_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N22 : slot 128 (25 * (25 + 1)) (oddOut 11 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 22) = 1 := by
  rw [gramOutP11N22.1, gramOutP11N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `11`, odd sector. -/
def oddOutLitP11N23 : ℕ := precomputed% 10816 0x19a83d9722ff0c54
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 11 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP11) (slot (80 * 1260) 47 oddGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `11`, even sector. -/
def evenOutLitP11N23 : ℕ := precomputed% 6400 0x2682c9b3f2b6df83
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 11 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP11) (slot (80 * 1257) 47 evenGramNodesP11)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `11` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 11 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP11N23 : oddOut 11 23 = oddOutLitP11N23 ∧
    evenOut 11 23 = evenOutLitP11N23 := by
  have h0 := oddGramNodesP11_spec 46
  have h1 := oddGramNodesP11_spec 47
  have h2 := evenGramNodesP11_spec 46
  have h3 := evenGramNodesP11_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `11`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP11N23 : slot 128 (25 * (25 + 1)) (oddOut 11 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 11 23) = 1 := by
  rw [gramOutP11N23.1, gramOutP11N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `11`, odd sector, plus the
bias. -/
def oddSumLitP11B5 : ℕ := precomputed% 20800 0x5ce106e046d97a11
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 20 : ℤ) * pairsWide 650 oddOutLitP11N20)
      ((gramNodeWeight 11 21 : ℤ) * pairsWide 650 oddOutLitP11N21))
      ((gramNodeWeight 11 22 : ℤ) * pairsWide 650 oddOutLitP11N22))
      ((gramNodeWeight 11 23 : ℤ) * pairsWide 650 oddOutLitP11N23))
    (zBias 256 650)))

/-- On panel `11`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP11B5 : (oddSumLitP11B5 : ℤ) =
    (gramNodeWeight 11 20 : ℤ) * pairsWide 650 (oddOut 11 20) +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 650 (oddOut 11 21) +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 650 (oddOut 11 22) +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 650 (oddOut 11 23) + zBias 256 650 := by
  rw [gramOutP11N20.1, gramOutP11N21.1, gramOutP11N22.1, gramOutP11N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `11`, even sector, plus the
bias. -/
def evenSumLitP11B5 : ℕ := precomputed% 12160 0x56405e0025e291a6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 11 20 : ℤ) * pairsWide 380 evenOutLitP11N20)
      ((gramNodeWeight 11 21 : ℤ) * pairsWide 380 evenOutLitP11N21))
      ((gramNodeWeight 11 22 : ℤ) * pairsWide 380 evenOutLitP11N22))
      ((gramNodeWeight 11 23 : ℤ) * pairsWide 380 evenOutLitP11N23))
    (zBias 256 380)))

/-- On panel `11`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP11B5 : (evenSumLitP11B5 : ℤ) =
    (gramNodeWeight 11 20 : ℤ) * pairsWide 380 (evenOut 11 20) +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 380 (evenOut 11 21) +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 380 (evenOut 11 22) +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 380 (evenOut 11 23) + zBias 256 380 := by
  rw [gramOutP11N20.2, gramOutP11N21.2, gramOutP11N22.2, gramOutP11N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
