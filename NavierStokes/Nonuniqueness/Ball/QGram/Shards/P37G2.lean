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
# The Gram kernel at nodes `16`, …, `23` of panel `37`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `37`, odd sector. -/
def oddOutLitP37N16 : ℕ := precomputed% 10816 0xc4a729e306209534
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP37) (slot (80 * 1260) 33 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `37`, even sector. -/
def evenOutLitP37N16 : ℕ := precomputed% 6400 0xad5d2fb69a94023a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP37) (slot (80 * 1257) 33 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N16 : oddOut 37 16 = oddOutLitP37N16 ∧
    evenOut 37 16 = evenOutLitP37N16 := by
  have h0 := oddGramNodesP37_spec 32
  have h1 := oddGramNodesP37_spec 33
  have h2 := evenGramNodesP37_spec 32
  have h3 := evenGramNodesP37_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N16 : slot 128 (25 * (25 + 1)) (oddOut 37 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 16) = 1 := by
  rw [gramOutP37N16.1, gramOutP37N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `37`, odd sector. -/
def oddOutLitP37N17 : ℕ := precomputed% 10816 0xf264b9157fcf61b7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP37) (slot (80 * 1260) 35 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `37`, even sector. -/
def evenOutLitP37N17 : ℕ := precomputed% 6400 0xe056e78ec675733f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP37) (slot (80 * 1257) 35 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N17 : oddOut 37 17 = oddOutLitP37N17 ∧
    evenOut 37 17 = evenOutLitP37N17 := by
  have h0 := oddGramNodesP37_spec 34
  have h1 := oddGramNodesP37_spec 35
  have h2 := evenGramNodesP37_spec 34
  have h3 := evenGramNodesP37_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N17 : slot 128 (25 * (25 + 1)) (oddOut 37 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 17) = 1 := by
  rw [gramOutP37N17.1, gramOutP37N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `37`, odd sector. -/
def oddOutLitP37N18 : ℕ := precomputed% 10816 0xdc7b0a23efd37062
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP37) (slot (80 * 1260) 37 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `37`, even sector. -/
def evenOutLitP37N18 : ℕ := precomputed% 6400 0x662f4e74ab816de9
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP37) (slot (80 * 1257) 37 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N18 : oddOut 37 18 = oddOutLitP37N18 ∧
    evenOut 37 18 = evenOutLitP37N18 := by
  have h0 := oddGramNodesP37_spec 36
  have h1 := oddGramNodesP37_spec 37
  have h2 := evenGramNodesP37_spec 36
  have h3 := evenGramNodesP37_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N18 : slot 128 (25 * (25 + 1)) (oddOut 37 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 18) = 1 := by
  rw [gramOutP37N18.1, gramOutP37N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `37`, odd sector. -/
def oddOutLitP37N19 : ℕ := precomputed% 10816 0x2040f7b3bd38ddf8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP37) (slot (80 * 1260) 39 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `37`, even sector. -/
def evenOutLitP37N19 : ℕ := precomputed% 6400 0x3cdb019c85294c45
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP37) (slot (80 * 1257) 39 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N19 : oddOut 37 19 = oddOutLitP37N19 ∧
    evenOut 37 19 = evenOutLitP37N19 := by
  have h0 := oddGramNodesP37_spec 38
  have h1 := oddGramNodesP37_spec 39
  have h2 := evenGramNodesP37_spec 38
  have h3 := evenGramNodesP37_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N19 : slot 128 (25 * (25 + 1)) (oddOut 37 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 19) = 1 := by
  rw [gramOutP37N19.1, gramOutP37N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B4 : ℕ := precomputed% 20800 0x84bae4017e0f14d9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 16 : ℤ) * pairsWide 650 oddOutLitP37N16)
      ((gramNodeWeight 37 17 : ℤ) * pairsWide 650 oddOutLitP37N17))
      ((gramNodeWeight 37 18 : ℤ) * pairsWide 650 oddOutLitP37N18))
      ((gramNodeWeight 37 19 : ℤ) * pairsWide 650 oddOutLitP37N19))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B4 : (oddSumLitP37B4 : ℤ) =
    (gramNodeWeight 37 16 : ℤ) * pairsWide 650 (oddOut 37 16) +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 650 (oddOut 37 17) +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 650 (oddOut 37 18) +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 650 (oddOut 37 19) + zBias 256 650 := by
  rw [gramOutP37N16.1, gramOutP37N17.1, gramOutP37N18.1, gramOutP37N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B4 : ℕ := precomputed% 12160 0x71c20e44c93bd31c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 16 : ℤ) * pairsWide 380 evenOutLitP37N16)
      ((gramNodeWeight 37 17 : ℤ) * pairsWide 380 evenOutLitP37N17))
      ((gramNodeWeight 37 18 : ℤ) * pairsWide 380 evenOutLitP37N18))
      ((gramNodeWeight 37 19 : ℤ) * pairsWide 380 evenOutLitP37N19))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B4 : (evenSumLitP37B4 : ℤ) =
    (gramNodeWeight 37 16 : ℤ) * pairsWide 380 (evenOut 37 16) +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 380 (evenOut 37 17) +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 380 (evenOut 37 18) +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 380 (evenOut 37 19) + zBias 256 380 := by
  rw [gramOutP37N16.2, gramOutP37N17.2, gramOutP37N18.2, gramOutP37N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `37`, odd sector. -/
def oddOutLitP37N20 : ℕ := precomputed% 10816 0x1c682e3b3a44730f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP37) (slot (80 * 1260) 41 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `37`, even sector. -/
def evenOutLitP37N20 : ℕ := precomputed% 6400 0x18a552cd12cf13b4
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP37) (slot (80 * 1257) 41 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N20 : oddOut 37 20 = oddOutLitP37N20 ∧
    evenOut 37 20 = evenOutLitP37N20 := by
  have h0 := oddGramNodesP37_spec 40
  have h1 := oddGramNodesP37_spec 41
  have h2 := evenGramNodesP37_spec 40
  have h3 := evenGramNodesP37_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N20 : slot 128 (25 * (25 + 1)) (oddOut 37 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 20) = 1 := by
  rw [gramOutP37N20.1, gramOutP37N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `37`, odd sector. -/
def oddOutLitP37N21 : ℕ := precomputed% 10816 0x4fa68a05f870eebc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP37) (slot (80 * 1260) 43 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `37`, even sector. -/
def evenOutLitP37N21 : ℕ := precomputed% 6400 0x2ee8722d2da80271
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP37) (slot (80 * 1257) 43 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N21 : oddOut 37 21 = oddOutLitP37N21 ∧
    evenOut 37 21 = evenOutLitP37N21 := by
  have h0 := oddGramNodesP37_spec 42
  have h1 := oddGramNodesP37_spec 43
  have h2 := evenGramNodesP37_spec 42
  have h3 := evenGramNodesP37_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N21 : slot 128 (25 * (25 + 1)) (oddOut 37 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 21) = 1 := by
  rw [gramOutP37N21.1, gramOutP37N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `37`, odd sector. -/
def oddOutLitP37N22 : ℕ := precomputed% 10816 0x180418974b0cda31
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP37) (slot (80 * 1260) 45 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `37`, even sector. -/
def evenOutLitP37N22 : ℕ := precomputed% 6400 0x098934683c8b6d3b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP37) (slot (80 * 1257) 45 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N22 : oddOut 37 22 = oddOutLitP37N22 ∧
    evenOut 37 22 = evenOutLitP37N22 := by
  have h0 := oddGramNodesP37_spec 44
  have h1 := oddGramNodesP37_spec 45
  have h2 := evenGramNodesP37_spec 44
  have h3 := evenGramNodesP37_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N22 : slot 128 (25 * (25 + 1)) (oddOut 37 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 22) = 1 := by
  rw [gramOutP37N22.1, gramOutP37N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `37`, odd sector. -/
def oddOutLitP37N23 : ℕ := precomputed% 10816 0xc3c98e5e187c54ca
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 37 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP37) (slot (80 * 1260) 47 oddGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `37`, even sector. -/
def evenOutLitP37N23 : ℕ := precomputed% 6400 0x2e3fc618bd41c74c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 37 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP37) (slot (80 * 1257) 47 evenGramNodesP37)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `37` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 37 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP37N23 : oddOut 37 23 = oddOutLitP37N23 ∧
    evenOut 37 23 = evenOutLitP37N23 := by
  have h0 := oddGramNodesP37_spec 46
  have h1 := oddGramNodesP37_spec 47
  have h2 := evenGramNodesP37_spec 46
  have h3 := evenGramNodesP37_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `37`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP37N23 : slot 128 (25 * (25 + 1)) (oddOut 37 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 37 23) = 1 := by
  rw [gramOutP37N23.1, gramOutP37N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `37`, odd sector, plus the
bias. -/
def oddSumLitP37B5 : ℕ := precomputed% 20800 0x890572cd452262a6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 20 : ℤ) * pairsWide 650 oddOutLitP37N20)
      ((gramNodeWeight 37 21 : ℤ) * pairsWide 650 oddOutLitP37N21))
      ((gramNodeWeight 37 22 : ℤ) * pairsWide 650 oddOutLitP37N22))
      ((gramNodeWeight 37 23 : ℤ) * pairsWide 650 oddOutLitP37N23))
    (zBias 256 650)))

/-- On panel `37`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP37B5 : (oddSumLitP37B5 : ℤ) =
    (gramNodeWeight 37 20 : ℤ) * pairsWide 650 (oddOut 37 20) +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 650 (oddOut 37 21) +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 650 (oddOut 37 22) +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 650 (oddOut 37 23) + zBias 256 650 := by
  rw [gramOutP37N20.1, gramOutP37N21.1, gramOutP37N22.1, gramOutP37N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `37`, even sector, plus the
bias. -/
def evenSumLitP37B5 : ℕ := precomputed% 12160 0x1b89d118e292b468
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 37 20 : ℤ) * pairsWide 380 evenOutLitP37N20)
      ((gramNodeWeight 37 21 : ℤ) * pairsWide 380 evenOutLitP37N21))
      ((gramNodeWeight 37 22 : ℤ) * pairsWide 380 evenOutLitP37N22))
      ((gramNodeWeight 37 23 : ℤ) * pairsWide 380 evenOutLitP37N23))
    (zBias 256 380)))

/-- On panel `37`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP37B5 : (evenSumLitP37B5 : ℤ) =
    (gramNodeWeight 37 20 : ℤ) * pairsWide 380 (evenOut 37 20) +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 380 (evenOut 37 21) +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 380 (evenOut 37 22) +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 380 (evenOut 37 23) + zBias 256 380 := by
  rw [gramOutP37N20.2, gramOutP37N21.2, gramOutP37N22.2, gramOutP37N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
