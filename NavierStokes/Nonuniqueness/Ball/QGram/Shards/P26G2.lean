/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `26`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `26`, odd sector. -/
def oddOutLitP26N16 : ℕ := precomputed% 10816 0xc386f45538cb4f72
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP26) (slot (80 * 1260) 33 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `26`, even sector. -/
def evenOutLitP26N16 : ℕ := precomputed% 6400 0x64e3746c5e591bd5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP26) (slot (80 * 1257) 33 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N16 : oddOut 26 16 = oddOutLitP26N16 ∧
    evenOut 26 16 = evenOutLitP26N16 := by
  have h0 := oddGramNodesP26_spec 32
  have h1 := oddGramNodesP26_spec 33
  have h2 := evenGramNodesP26_spec 32
  have h3 := evenGramNodesP26_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N16 : slot 128 (25 * (25 + 1)) (oddOut 26 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 16) = 1 := by
  rw [gramOutP26N16.1, gramOutP26N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `26`, odd sector. -/
def oddOutLitP26N17 : ℕ := precomputed% 10816 0x0e5afc840a49250b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP26) (slot (80 * 1260) 35 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `26`, even sector. -/
def evenOutLitP26N17 : ℕ := precomputed% 6400 0x0051c1d052dfc360
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP26) (slot (80 * 1257) 35 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N17 : oddOut 26 17 = oddOutLitP26N17 ∧
    evenOut 26 17 = evenOutLitP26N17 := by
  have h0 := oddGramNodesP26_spec 34
  have h1 := oddGramNodesP26_spec 35
  have h2 := evenGramNodesP26_spec 34
  have h3 := evenGramNodesP26_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N17 : slot 128 (25 * (25 + 1)) (oddOut 26 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 17) = 1 := by
  rw [gramOutP26N17.1, gramOutP26N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `26`, odd sector. -/
def oddOutLitP26N18 : ℕ := precomputed% 10816 0x60ffdee8aa6600c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP26) (slot (80 * 1260) 37 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `26`, even sector. -/
def evenOutLitP26N18 : ℕ := precomputed% 6400 0x5317f120c8a9d6ce
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP26) (slot (80 * 1257) 37 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N18 : oddOut 26 18 = oddOutLitP26N18 ∧
    evenOut 26 18 = evenOutLitP26N18 := by
  have h0 := oddGramNodesP26_spec 36
  have h1 := oddGramNodesP26_spec 37
  have h2 := evenGramNodesP26_spec 36
  have h3 := evenGramNodesP26_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N18 : slot 128 (25 * (25 + 1)) (oddOut 26 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 18) = 1 := by
  rw [gramOutP26N18.1, gramOutP26N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `26`, odd sector. -/
def oddOutLitP26N19 : ℕ := precomputed% 10816 0x14d26dd9808acf37
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP26) (slot (80 * 1260) 39 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `26`, even sector. -/
def evenOutLitP26N19 : ℕ := precomputed% 6400 0x2ff6c93566c52e24
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP26) (slot (80 * 1257) 39 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N19 : oddOut 26 19 = oddOutLitP26N19 ∧
    evenOut 26 19 = evenOutLitP26N19 := by
  have h0 := oddGramNodesP26_spec 38
  have h1 := oddGramNodesP26_spec 39
  have h2 := evenGramNodesP26_spec 38
  have h3 := evenGramNodesP26_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N19 : slot 128 (25 * (25 + 1)) (oddOut 26 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 19) = 1 := by
  rw [gramOutP26N19.1, gramOutP26N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `26`, odd sector, plus the
bias. -/
def oddSumLitP26B4 : ℕ := precomputed% 20800 0x92bc6c435f72a3f4
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 16 : ℤ) * pairsWide 650 oddOutLitP26N16)
      ((gramNodeWeight 26 17 : ℤ) * pairsWide 650 oddOutLitP26N17))
      ((gramNodeWeight 26 18 : ℤ) * pairsWide 650 oddOutLitP26N18))
      ((gramNodeWeight 26 19 : ℤ) * pairsWide 650 oddOutLitP26N19))
    (zBias 256 650)))

/-- On panel `26`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP26B4 : (oddSumLitP26B4 : ℤ) =
    (gramNodeWeight 26 16 : ℤ) * pairsWide 650 (oddOut 26 16) +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 650 (oddOut 26 17) +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 650 (oddOut 26 18) +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 650 (oddOut 26 19) + zBias 256 650 := by
  rw [gramOutP26N16.1, gramOutP26N17.1, gramOutP26N18.1, gramOutP26N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `26`, even sector, plus the
bias. -/
def evenSumLitP26B4 : ℕ := precomputed% 12160 0xff7d36088be5876f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 16 : ℤ) * pairsWide 380 evenOutLitP26N16)
      ((gramNodeWeight 26 17 : ℤ) * pairsWide 380 evenOutLitP26N17))
      ((gramNodeWeight 26 18 : ℤ) * pairsWide 380 evenOutLitP26N18))
      ((gramNodeWeight 26 19 : ℤ) * pairsWide 380 evenOutLitP26N19))
    (zBias 256 380)))

/-- On panel `26`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP26B4 : (evenSumLitP26B4 : ℤ) =
    (gramNodeWeight 26 16 : ℤ) * pairsWide 380 (evenOut 26 16) +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 380 (evenOut 26 17) +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 380 (evenOut 26 18) +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 380 (evenOut 26 19) + zBias 256 380 := by
  rw [gramOutP26N16.2, gramOutP26N17.2, gramOutP26N18.2, gramOutP26N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `26`, odd sector. -/
def oddOutLitP26N20 : ℕ := precomputed% 10816 0x5a560bf0299ef514
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP26) (slot (80 * 1260) 41 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `26`, even sector. -/
def evenOutLitP26N20 : ℕ := precomputed% 6400 0x1ef6a5c03cf06f5f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP26) (slot (80 * 1257) 41 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N20 : oddOut 26 20 = oddOutLitP26N20 ∧
    evenOut 26 20 = evenOutLitP26N20 := by
  have h0 := oddGramNodesP26_spec 40
  have h1 := oddGramNodesP26_spec 41
  have h2 := evenGramNodesP26_spec 40
  have h3 := evenGramNodesP26_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N20 : slot 128 (25 * (25 + 1)) (oddOut 26 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 20) = 1 := by
  rw [gramOutP26N20.1, gramOutP26N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `26`, odd sector. -/
def oddOutLitP26N21 : ℕ := precomputed% 10816 0x50a20c2c3a0c76c5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP26) (slot (80 * 1260) 43 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `26`, even sector. -/
def evenOutLitP26N21 : ℕ := precomputed% 6400 0xfae3a59dd9ffb9be
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP26) (slot (80 * 1257) 43 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N21 : oddOut 26 21 = oddOutLitP26N21 ∧
    evenOut 26 21 = evenOutLitP26N21 := by
  have h0 := oddGramNodesP26_spec 42
  have h1 := oddGramNodesP26_spec 43
  have h2 := evenGramNodesP26_spec 42
  have h3 := evenGramNodesP26_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N21 : slot 128 (25 * (25 + 1)) (oddOut 26 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 21) = 1 := by
  rw [gramOutP26N21.1, gramOutP26N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `26`, odd sector. -/
def oddOutLitP26N22 : ℕ := precomputed% 10816 0x5c94fd5080ff182c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP26) (slot (80 * 1260) 45 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `26`, even sector. -/
def evenOutLitP26N22 : ℕ := precomputed% 6400 0x03d76f66fe85c84e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP26) (slot (80 * 1257) 45 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N22 : oddOut 26 22 = oddOutLitP26N22 ∧
    evenOut 26 22 = evenOutLitP26N22 := by
  have h0 := oddGramNodesP26_spec 44
  have h1 := oddGramNodesP26_spec 45
  have h2 := evenGramNodesP26_spec 44
  have h3 := evenGramNodesP26_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N22 : slot 128 (25 * (25 + 1)) (oddOut 26 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 22) = 1 := by
  rw [gramOutP26N22.1, gramOutP26N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `26`, odd sector. -/
def oddOutLitP26N23 : ℕ := precomputed% 10816 0xb32af0f6f997a534
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 26 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP26) (slot (80 * 1260) 47 oddGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `26`, even sector. -/
def evenOutLitP26N23 : ℕ := precomputed% 6400 0xfa3ae4b04b5abe9d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 26 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP26) (slot (80 * 1257) 47 evenGramNodesP26)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `26` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 26 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP26N23 : oddOut 26 23 = oddOutLitP26N23 ∧
    evenOut 26 23 = evenOutLitP26N23 := by
  have h0 := oddGramNodesP26_spec 46
  have h1 := oddGramNodesP26_spec 47
  have h2 := evenGramNodesP26_spec 46
  have h3 := evenGramNodesP26_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `26`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP26N23 : slot 128 (25 * (25 + 1)) (oddOut 26 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 26 23) = 1 := by
  rw [gramOutP26N23.1, gramOutP26N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `26`, odd sector, plus the
bias. -/
def oddSumLitP26B5 : ℕ := precomputed% 20800 0x846a1424a99423a1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 20 : ℤ) * pairsWide 650 oddOutLitP26N20)
      ((gramNodeWeight 26 21 : ℤ) * pairsWide 650 oddOutLitP26N21))
      ((gramNodeWeight 26 22 : ℤ) * pairsWide 650 oddOutLitP26N22))
      ((gramNodeWeight 26 23 : ℤ) * pairsWide 650 oddOutLitP26N23))
    (zBias 256 650)))

/-- On panel `26`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP26B5 : (oddSumLitP26B5 : ℤ) =
    (gramNodeWeight 26 20 : ℤ) * pairsWide 650 (oddOut 26 20) +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 650 (oddOut 26 21) +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 650 (oddOut 26 22) +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 650 (oddOut 26 23) + zBias 256 650 := by
  rw [gramOutP26N20.1, gramOutP26N21.1, gramOutP26N22.1, gramOutP26N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `26`, even sector, plus the
bias. -/
def evenSumLitP26B5 : ℕ := precomputed% 12160 0x1201ac6bfa3a7843
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 26 20 : ℤ) * pairsWide 380 evenOutLitP26N20)
      ((gramNodeWeight 26 21 : ℤ) * pairsWide 380 evenOutLitP26N21))
      ((gramNodeWeight 26 22 : ℤ) * pairsWide 380 evenOutLitP26N22))
      ((gramNodeWeight 26 23 : ℤ) * pairsWide 380 evenOutLitP26N23))
    (zBias 256 380)))

/-- On panel `26`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP26B5 : (evenSumLitP26B5 : ℤ) =
    (gramNodeWeight 26 20 : ℤ) * pairsWide 380 (evenOut 26 20) +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 380 (evenOut 26 21) +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 380 (evenOut 26 22) +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 380 (evenOut 26 23) + zBias 256 380 := by
  rw [gramOutP26N20.2, gramOutP26N21.2, gramOutP26N22.2, gramOutP26N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
