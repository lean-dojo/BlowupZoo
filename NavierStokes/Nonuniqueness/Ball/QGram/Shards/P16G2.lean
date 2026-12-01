/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `16`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `16`, odd sector. -/
def oddOutLitP16N16 : ℕ := precomputed% 10816 0x8815298a2c1872f6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP16) (slot (80 * 1260) 33 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `16`, even sector. -/
def evenOutLitP16N16 : ℕ := precomputed% 6400 0x8a31cea6a92de632
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP16) (slot (80 * 1257) 33 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N16 : oddOut 16 16 = oddOutLitP16N16 ∧
    evenOut 16 16 = evenOutLitP16N16 := by
  have h0 := oddGramNodesP16_spec 32
  have h1 := oddGramNodesP16_spec 33
  have h2 := evenGramNodesP16_spec 32
  have h3 := evenGramNodesP16_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N16 : slot 128 (25 * (25 + 1)) (oddOut 16 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 16) = 1 := by
  rw [gramOutP16N16.1, gramOutP16N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `16`, odd sector. -/
def oddOutLitP16N17 : ℕ := precomputed% 10816 0xd88c465c2c0a1d71
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP16) (slot (80 * 1260) 35 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `16`, even sector. -/
def evenOutLitP16N17 : ℕ := precomputed% 6400 0xb14d775e2344198a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP16) (slot (80 * 1257) 35 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N17 : oddOut 16 17 = oddOutLitP16N17 ∧
    evenOut 16 17 = evenOutLitP16N17 := by
  have h0 := oddGramNodesP16_spec 34
  have h1 := oddGramNodesP16_spec 35
  have h2 := evenGramNodesP16_spec 34
  have h3 := evenGramNodesP16_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N17 : slot 128 (25 * (25 + 1)) (oddOut 16 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 17) = 1 := by
  rw [gramOutP16N17.1, gramOutP16N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `16`, odd sector. -/
def oddOutLitP16N18 : ℕ := precomputed% 10816 0x87bb121ccc221498
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP16) (slot (80 * 1260) 37 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `16`, even sector. -/
def evenOutLitP16N18 : ℕ := precomputed% 6400 0x33d12ab645c4fb9b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP16) (slot (80 * 1257) 37 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N18 : oddOut 16 18 = oddOutLitP16N18 ∧
    evenOut 16 18 = evenOutLitP16N18 := by
  have h0 := oddGramNodesP16_spec 36
  have h1 := oddGramNodesP16_spec 37
  have h2 := evenGramNodesP16_spec 36
  have h3 := evenGramNodesP16_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N18 : slot 128 (25 * (25 + 1)) (oddOut 16 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 18) = 1 := by
  rw [gramOutP16N18.1, gramOutP16N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `16`, odd sector. -/
def oddOutLitP16N19 : ℕ := precomputed% 10816 0x24a45ab38d60750c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP16) (slot (80 * 1260) 39 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `16`, even sector. -/
def evenOutLitP16N19 : ℕ := precomputed% 6400 0x54044ed512e20880
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP16) (slot (80 * 1257) 39 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N19 : oddOut 16 19 = oddOutLitP16N19 ∧
    evenOut 16 19 = evenOutLitP16N19 := by
  have h0 := oddGramNodesP16_spec 38
  have h1 := oddGramNodesP16_spec 39
  have h2 := evenGramNodesP16_spec 38
  have h3 := evenGramNodesP16_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N19 : slot 128 (25 * (25 + 1)) (oddOut 16 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 19) = 1 := by
  rw [gramOutP16N19.1, gramOutP16N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B4 : ℕ := precomputed% 20800 0xc85fd32b708dbc66
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 16 : ℤ) * pairsWide 650 oddOutLitP16N16)
      ((gramNodeWeight 16 17 : ℤ) * pairsWide 650 oddOutLitP16N17))
      ((gramNodeWeight 16 18 : ℤ) * pairsWide 650 oddOutLitP16N18))
      ((gramNodeWeight 16 19 : ℤ) * pairsWide 650 oddOutLitP16N19))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B4 : (oddSumLitP16B4 : ℤ) =
    (gramNodeWeight 16 16 : ℤ) * pairsWide 650 (oddOut 16 16) +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 650 (oddOut 16 17) +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 650 (oddOut 16 18) +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 650 (oddOut 16 19) + zBias 256 650 := by
  rw [gramOutP16N16.1, gramOutP16N17.1, gramOutP16N18.1, gramOutP16N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B4 : ℕ := precomputed% 12160 0xc707cf2a297b8d2c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 16 : ℤ) * pairsWide 380 evenOutLitP16N16)
      ((gramNodeWeight 16 17 : ℤ) * pairsWide 380 evenOutLitP16N17))
      ((gramNodeWeight 16 18 : ℤ) * pairsWide 380 evenOutLitP16N18))
      ((gramNodeWeight 16 19 : ℤ) * pairsWide 380 evenOutLitP16N19))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B4 : (evenSumLitP16B4 : ℤ) =
    (gramNodeWeight 16 16 : ℤ) * pairsWide 380 (evenOut 16 16) +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 380 (evenOut 16 17) +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 380 (evenOut 16 18) +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 380 (evenOut 16 19) + zBias 256 380 := by
  rw [gramOutP16N16.2, gramOutP16N17.2, gramOutP16N18.2, gramOutP16N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `16`, odd sector. -/
def oddOutLitP16N20 : ℕ := precomputed% 10816 0x4eaf41b6c660fabd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP16) (slot (80 * 1260) 41 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `16`, even sector. -/
def evenOutLitP16N20 : ℕ := precomputed% 6400 0x1b37d452d4dc50e2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP16) (slot (80 * 1257) 41 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N20 : oddOut 16 20 = oddOutLitP16N20 ∧
    evenOut 16 20 = evenOutLitP16N20 := by
  have h0 := oddGramNodesP16_spec 40
  have h1 := oddGramNodesP16_spec 41
  have h2 := evenGramNodesP16_spec 40
  have h3 := evenGramNodesP16_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N20 : slot 128 (25 * (25 + 1)) (oddOut 16 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 20) = 1 := by
  rw [gramOutP16N20.1, gramOutP16N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `16`, odd sector. -/
def oddOutLitP16N21 : ℕ := precomputed% 10816 0x037be93e8e859e2e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP16) (slot (80 * 1260) 43 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `16`, even sector. -/
def evenOutLitP16N21 : ℕ := precomputed% 6400 0xe855edbeed0b8a81
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP16) (slot (80 * 1257) 43 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N21 : oddOut 16 21 = oddOutLitP16N21 ∧
    evenOut 16 21 = evenOutLitP16N21 := by
  have h0 := oddGramNodesP16_spec 42
  have h1 := oddGramNodesP16_spec 43
  have h2 := evenGramNodesP16_spec 42
  have h3 := evenGramNodesP16_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N21 : slot 128 (25 * (25 + 1)) (oddOut 16 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 21) = 1 := by
  rw [gramOutP16N21.1, gramOutP16N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `16`, odd sector. -/
def oddOutLitP16N22 : ℕ := precomputed% 10816 0x85ede9921547a5df
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP16) (slot (80 * 1260) 45 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `16`, even sector. -/
def evenOutLitP16N22 : ℕ := precomputed% 6400 0xa49f91ced79f70a8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP16) (slot (80 * 1257) 45 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N22 : oddOut 16 22 = oddOutLitP16N22 ∧
    evenOut 16 22 = evenOutLitP16N22 := by
  have h0 := oddGramNodesP16_spec 44
  have h1 := oddGramNodesP16_spec 45
  have h2 := evenGramNodesP16_spec 44
  have h3 := evenGramNodesP16_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N22 : slot 128 (25 * (25 + 1)) (oddOut 16 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 22) = 1 := by
  rw [gramOutP16N22.1, gramOutP16N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `16`, odd sector. -/
def oddOutLitP16N23 : ℕ := precomputed% 10816 0x7b9f4170590352cb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP16) (slot (80 * 1260) 47 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `16`, even sector. -/
def evenOutLitP16N23 : ℕ := precomputed% 6400 0x69bc7650ff216523
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP16) (slot (80 * 1257) 47 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N23 : oddOut 16 23 = oddOutLitP16N23 ∧
    evenOut 16 23 = evenOutLitP16N23 := by
  have h0 := oddGramNodesP16_spec 46
  have h1 := oddGramNodesP16_spec 47
  have h2 := evenGramNodesP16_spec 46
  have h3 := evenGramNodesP16_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N23 : slot 128 (25 * (25 + 1)) (oddOut 16 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 23) = 1 := by
  rw [gramOutP16N23.1, gramOutP16N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B5 : ℕ := precomputed% 20800 0x772abdd0fc98a4bf
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 20 : ℤ) * pairsWide 650 oddOutLitP16N20)
      ((gramNodeWeight 16 21 : ℤ) * pairsWide 650 oddOutLitP16N21))
      ((gramNodeWeight 16 22 : ℤ) * pairsWide 650 oddOutLitP16N22))
      ((gramNodeWeight 16 23 : ℤ) * pairsWide 650 oddOutLitP16N23))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B5 : (oddSumLitP16B5 : ℤ) =
    (gramNodeWeight 16 20 : ℤ) * pairsWide 650 (oddOut 16 20) +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 650 (oddOut 16 21) +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 650 (oddOut 16 22) +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 650 (oddOut 16 23) + zBias 256 650 := by
  rw [gramOutP16N20.1, gramOutP16N21.1, gramOutP16N22.1, gramOutP16N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B5 : ℕ := precomputed% 12160 0x8680a022f7c5a8f5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 20 : ℤ) * pairsWide 380 evenOutLitP16N20)
      ((gramNodeWeight 16 21 : ℤ) * pairsWide 380 evenOutLitP16N21))
      ((gramNodeWeight 16 22 : ℤ) * pairsWide 380 evenOutLitP16N22))
      ((gramNodeWeight 16 23 : ℤ) * pairsWide 380 evenOutLitP16N23))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B5 : (evenSumLitP16B5 : ℤ) =
    (gramNodeWeight 16 20 : ℤ) * pairsWide 380 (evenOut 16 20) +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 380 (evenOut 16 21) +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 380 (evenOut 16 22) +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 380 (evenOut 16 23) + zBias 256 380 := by
  rw [gramOutP16N20.2, gramOutP16N21.2, gramOutP16N22.2, gramOutP16N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
