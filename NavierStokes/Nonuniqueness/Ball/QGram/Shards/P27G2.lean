/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `27`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `27`, odd sector. -/
def oddOutLitP27N16 : ℕ := precomputed% 10816 0x8a4197b38e5f4e84
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP27) (slot (80 * 1260) 33 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `27`, even sector. -/
def evenOutLitP27N16 : ℕ := precomputed% 6400 0x8403593994b9f12f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP27) (slot (80 * 1257) 33 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N16 : oddOut 27 16 = oddOutLitP27N16 ∧
    evenOut 27 16 = evenOutLitP27N16 := by
  have h0 := oddGramNodesP27_spec 32
  have h1 := oddGramNodesP27_spec 33
  have h2 := evenGramNodesP27_spec 32
  have h3 := evenGramNodesP27_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N16 : slot 128 (25 * (25 + 1)) (oddOut 27 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 16) = 1 := by
  rw [gramOutP27N16.1, gramOutP27N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `27`, odd sector. -/
def oddOutLitP27N17 : ℕ := precomputed% 10816 0x5a291c0e52cbcec7
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP27) (slot (80 * 1260) 35 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `27`, even sector. -/
def evenOutLitP27N17 : ℕ := precomputed% 6400 0x1b33f2935a16fad2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP27) (slot (80 * 1257) 35 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N17 : oddOut 27 17 = oddOutLitP27N17 ∧
    evenOut 27 17 = evenOutLitP27N17 := by
  have h0 := oddGramNodesP27_spec 34
  have h1 := oddGramNodesP27_spec 35
  have h2 := evenGramNodesP27_spec 34
  have h3 := evenGramNodesP27_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N17 : slot 128 (25 * (25 + 1)) (oddOut 27 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 17) = 1 := by
  rw [gramOutP27N17.1, gramOutP27N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `27`, odd sector. -/
def oddOutLitP27N18 : ℕ := precomputed% 10816 0x913b4567b10d8dc6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP27) (slot (80 * 1260) 37 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `27`, even sector. -/
def evenOutLitP27N18 : ℕ := precomputed% 6400 0xbb3ba89a44dd17e7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP27) (slot (80 * 1257) 37 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N18 : oddOut 27 18 = oddOutLitP27N18 ∧
    evenOut 27 18 = evenOutLitP27N18 := by
  have h0 := oddGramNodesP27_spec 36
  have h1 := oddGramNodesP27_spec 37
  have h2 := evenGramNodesP27_spec 36
  have h3 := evenGramNodesP27_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N18 : slot 128 (25 * (25 + 1)) (oddOut 27 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 18) = 1 := by
  rw [gramOutP27N18.1, gramOutP27N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `27`, odd sector. -/
def oddOutLitP27N19 : ℕ := precomputed% 10816 0x81ffc4465e8cda7f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP27) (slot (80 * 1260) 39 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `27`, even sector. -/
def evenOutLitP27N19 : ℕ := precomputed% 6400 0xd9df77434fc413ae
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP27) (slot (80 * 1257) 39 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N19 : oddOut 27 19 = oddOutLitP27N19 ∧
    evenOut 27 19 = evenOutLitP27N19 := by
  have h0 := oddGramNodesP27_spec 38
  have h1 := oddGramNodesP27_spec 39
  have h2 := evenGramNodesP27_spec 38
  have h3 := evenGramNodesP27_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N19 : slot 128 (25 * (25 + 1)) (oddOut 27 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 19) = 1 := by
  rw [gramOutP27N19.1, gramOutP27N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `27`, odd sector, plus the
bias. -/
def oddSumLitP27B4 : ℕ := precomputed% 20800 0x8764e225b4a3fe7d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 16 : ℤ) * pairsWide 650 oddOutLitP27N16)
      ((gramNodeWeight 27 17 : ℤ) * pairsWide 650 oddOutLitP27N17))
      ((gramNodeWeight 27 18 : ℤ) * pairsWide 650 oddOutLitP27N18))
      ((gramNodeWeight 27 19 : ℤ) * pairsWide 650 oddOutLitP27N19))
    (zBias 256 650)))

/-- On panel `27`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP27B4 : (oddSumLitP27B4 : ℤ) =
    (gramNodeWeight 27 16 : ℤ) * pairsWide 650 (oddOut 27 16) +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 650 (oddOut 27 17) +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 650 (oddOut 27 18) +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 650 (oddOut 27 19) + zBias 256 650 := by
  rw [gramOutP27N16.1, gramOutP27N17.1, gramOutP27N18.1, gramOutP27N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `27`, even sector, plus the
bias. -/
def evenSumLitP27B4 : ℕ := precomputed% 12160 0xb565d71913c10e3d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 16 : ℤ) * pairsWide 380 evenOutLitP27N16)
      ((gramNodeWeight 27 17 : ℤ) * pairsWide 380 evenOutLitP27N17))
      ((gramNodeWeight 27 18 : ℤ) * pairsWide 380 evenOutLitP27N18))
      ((gramNodeWeight 27 19 : ℤ) * pairsWide 380 evenOutLitP27N19))
    (zBias 256 380)))

/-- On panel `27`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP27B4 : (evenSumLitP27B4 : ℤ) =
    (gramNodeWeight 27 16 : ℤ) * pairsWide 380 (evenOut 27 16) +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 380 (evenOut 27 17) +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 380 (evenOut 27 18) +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 380 (evenOut 27 19) + zBias 256 380 := by
  rw [gramOutP27N16.2, gramOutP27N17.2, gramOutP27N18.2, gramOutP27N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `27`, odd sector. -/
def oddOutLitP27N20 : ℕ := precomputed% 10816 0x01f828fccf4d6637
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP27) (slot (80 * 1260) 41 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `27`, even sector. -/
def evenOutLitP27N20 : ℕ := precomputed% 6400 0xed2c0a8179a950be
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP27) (slot (80 * 1257) 41 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N20 : oddOut 27 20 = oddOutLitP27N20 ∧
    evenOut 27 20 = evenOutLitP27N20 := by
  have h0 := oddGramNodesP27_spec 40
  have h1 := oddGramNodesP27_spec 41
  have h2 := evenGramNodesP27_spec 40
  have h3 := evenGramNodesP27_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N20 : slot 128 (25 * (25 + 1)) (oddOut 27 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 20) = 1 := by
  rw [gramOutP27N20.1, gramOutP27N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `27`, odd sector. -/
def oddOutLitP27N21 : ℕ := precomputed% 10816 0xe9d1a2de14c266cf
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP27) (slot (80 * 1260) 43 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `27`, even sector. -/
def evenOutLitP27N21 : ℕ := precomputed% 6400 0xd8681d393fcb2078
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP27) (slot (80 * 1257) 43 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N21 : oddOut 27 21 = oddOutLitP27N21 ∧
    evenOut 27 21 = evenOutLitP27N21 := by
  have h0 := oddGramNodesP27_spec 42
  have h1 := oddGramNodesP27_spec 43
  have h2 := evenGramNodesP27_spec 42
  have h3 := evenGramNodesP27_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N21 : slot 128 (25 * (25 + 1)) (oddOut 27 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 21) = 1 := by
  rw [gramOutP27N21.1, gramOutP27N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `27`, odd sector. -/
def oddOutLitP27N22 : ℕ := precomputed% 10816 0xb4a6ccb331f08b19
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP27) (slot (80 * 1260) 45 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `27`, even sector. -/
def evenOutLitP27N22 : ℕ := precomputed% 6400 0x8b3fe8a0f1de52df
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP27) (slot (80 * 1257) 45 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N22 : oddOut 27 22 = oddOutLitP27N22 ∧
    evenOut 27 22 = evenOutLitP27N22 := by
  have h0 := oddGramNodesP27_spec 44
  have h1 := oddGramNodesP27_spec 45
  have h2 := evenGramNodesP27_spec 44
  have h3 := evenGramNodesP27_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N22 : slot 128 (25 * (25 + 1)) (oddOut 27 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 22) = 1 := by
  rw [gramOutP27N22.1, gramOutP27N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `27`, odd sector. -/
def oddOutLitP27N23 : ℕ := precomputed% 10816 0x1cf94753940f8031
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 27 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP27) (slot (80 * 1260) 47 oddGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `27`, even sector. -/
def evenOutLitP27N23 : ℕ := precomputed% 6400 0xbbd5c8cc5c7374c5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 27 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP27) (slot (80 * 1257) 47 evenGramNodesP27)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `27` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 27 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP27N23 : oddOut 27 23 = oddOutLitP27N23 ∧
    evenOut 27 23 = evenOutLitP27N23 := by
  have h0 := oddGramNodesP27_spec 46
  have h1 := oddGramNodesP27_spec 47
  have h2 := evenGramNodesP27_spec 46
  have h3 := evenGramNodesP27_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `27`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP27N23 : slot 128 (25 * (25 + 1)) (oddOut 27 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 27 23) = 1 := by
  rw [gramOutP27N23.1, gramOutP27N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `27`, odd sector, plus the
bias. -/
def oddSumLitP27B5 : ℕ := precomputed% 20800 0x79b4f87b191f0164
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 20 : ℤ) * pairsWide 650 oddOutLitP27N20)
      ((gramNodeWeight 27 21 : ℤ) * pairsWide 650 oddOutLitP27N21))
      ((gramNodeWeight 27 22 : ℤ) * pairsWide 650 oddOutLitP27N22))
      ((gramNodeWeight 27 23 : ℤ) * pairsWide 650 oddOutLitP27N23))
    (zBias 256 650)))

/-- On panel `27`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP27B5 : (oddSumLitP27B5 : ℤ) =
    (gramNodeWeight 27 20 : ℤ) * pairsWide 650 (oddOut 27 20) +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 650 (oddOut 27 21) +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 650 (oddOut 27 22) +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 650 (oddOut 27 23) + zBias 256 650 := by
  rw [gramOutP27N20.1, gramOutP27N21.1, gramOutP27N22.1, gramOutP27N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `27`, even sector, plus the
bias. -/
def evenSumLitP27B5 : ℕ := precomputed% 12160 0x98a88454dbf7fe14
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 27 20 : ℤ) * pairsWide 380 evenOutLitP27N20)
      ((gramNodeWeight 27 21 : ℤ) * pairsWide 380 evenOutLitP27N21))
      ((gramNodeWeight 27 22 : ℤ) * pairsWide 380 evenOutLitP27N22))
      ((gramNodeWeight 27 23 : ℤ) * pairsWide 380 evenOutLitP27N23))
    (zBias 256 380)))

/-- On panel `27`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP27B5 : (evenSumLitP27B5 : ℤ) =
    (gramNodeWeight 27 20 : ℤ) * pairsWide 380 (evenOut 27 20) +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 380 (evenOut 27 21) +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 380 (evenOut 27 22) +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 380 (evenOut 27 23) + zBias 256 380 := by
  rw [gramOutP27N20.2, gramOutP27N21.2, gramOutP27N22.2, gramOutP27N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
