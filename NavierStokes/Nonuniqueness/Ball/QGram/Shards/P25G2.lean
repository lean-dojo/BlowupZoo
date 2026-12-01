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
# The Gram kernel at nodes `16`, …, `23` of panel `25`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `25`, odd sector. -/
def oddOutLitP25N16 : ℕ := precomputed% 10816 0xa6c5d15574f3b16b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP25) (slot (80 * 1260) 33 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `25`, even sector. -/
def evenOutLitP25N16 : ℕ := precomputed% 6400 0xd3afb7ae2738885a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP25) (slot (80 * 1257) 33 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N16 : oddOut 25 16 = oddOutLitP25N16 ∧
    evenOut 25 16 = evenOutLitP25N16 := by
  have h0 := oddGramNodesP25_spec 32
  have h1 := oddGramNodesP25_spec 33
  have h2 := evenGramNodesP25_spec 32
  have h3 := evenGramNodesP25_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N16 : slot 128 (25 * (25 + 1)) (oddOut 25 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 16) = 1 := by
  rw [gramOutP25N16.1, gramOutP25N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `25`, odd sector. -/
def oddOutLitP25N17 : ℕ := precomputed% 10816 0xeb6d75023bbcb897
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP25) (slot (80 * 1260) 35 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `25`, even sector. -/
def evenOutLitP25N17 : ℕ := precomputed% 6400 0x26cc8a4e14efcc6a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP25) (slot (80 * 1257) 35 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N17 : oddOut 25 17 = oddOutLitP25N17 ∧
    evenOut 25 17 = evenOutLitP25N17 := by
  have h0 := oddGramNodesP25_spec 34
  have h1 := oddGramNodesP25_spec 35
  have h2 := evenGramNodesP25_spec 34
  have h3 := evenGramNodesP25_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N17 : slot 128 (25 * (25 + 1)) (oddOut 25 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 17) = 1 := by
  rw [gramOutP25N17.1, gramOutP25N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `25`, odd sector. -/
def oddOutLitP25N18 : ℕ := precomputed% 10816 0x2e9b6a3aa8bc8d5c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP25) (slot (80 * 1260) 37 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `25`, even sector. -/
def evenOutLitP25N18 : ℕ := precomputed% 6400 0x26795caad90591f3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP25) (slot (80 * 1257) 37 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N18 : oddOut 25 18 = oddOutLitP25N18 ∧
    evenOut 25 18 = evenOutLitP25N18 := by
  have h0 := oddGramNodesP25_spec 36
  have h1 := oddGramNodesP25_spec 37
  have h2 := evenGramNodesP25_spec 36
  have h3 := evenGramNodesP25_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N18 : slot 128 (25 * (25 + 1)) (oddOut 25 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 18) = 1 := by
  rw [gramOutP25N18.1, gramOutP25N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `25`, odd sector. -/
def oddOutLitP25N19 : ℕ := precomputed% 10816 0x71236f43befb9878
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP25) (slot (80 * 1260) 39 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `25`, even sector. -/
def evenOutLitP25N19 : ℕ := precomputed% 6400 0xe7e999a74a502aa7
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP25) (slot (80 * 1257) 39 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N19 : oddOut 25 19 = oddOutLitP25N19 ∧
    evenOut 25 19 = evenOutLitP25N19 := by
  have h0 := oddGramNodesP25_spec 38
  have h1 := oddGramNodesP25_spec 39
  have h2 := evenGramNodesP25_spec 38
  have h3 := evenGramNodesP25_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N19 : slot 128 (25 * (25 + 1)) (oddOut 25 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 19) = 1 := by
  rw [gramOutP25N19.1, gramOutP25N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B4 : ℕ := precomputed% 20800 0x2e54cafddfcbd930
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 16 : ℤ) * pairsWide 650 oddOutLitP25N16)
      ((gramNodeWeight 25 17 : ℤ) * pairsWide 650 oddOutLitP25N17))
      ((gramNodeWeight 25 18 : ℤ) * pairsWide 650 oddOutLitP25N18))
      ((gramNodeWeight 25 19 : ℤ) * pairsWide 650 oddOutLitP25N19))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B4 : (oddSumLitP25B4 : ℤ) =
    (gramNodeWeight 25 16 : ℤ) * pairsWide 650 (oddOut 25 16) +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 650 (oddOut 25 17) +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 650 (oddOut 25 18) +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 650 (oddOut 25 19) + zBias 256 650 := by
  rw [gramOutP25N16.1, gramOutP25N17.1, gramOutP25N18.1, gramOutP25N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B4 : ℕ := precomputed% 12160 0x15732d51e7c109eb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 16 : ℤ) * pairsWide 380 evenOutLitP25N16)
      ((gramNodeWeight 25 17 : ℤ) * pairsWide 380 evenOutLitP25N17))
      ((gramNodeWeight 25 18 : ℤ) * pairsWide 380 evenOutLitP25N18))
      ((gramNodeWeight 25 19 : ℤ) * pairsWide 380 evenOutLitP25N19))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B4 : (evenSumLitP25B4 : ℤ) =
    (gramNodeWeight 25 16 : ℤ) * pairsWide 380 (evenOut 25 16) +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 380 (evenOut 25 17) +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 380 (evenOut 25 18) +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 380 (evenOut 25 19) + zBias 256 380 := by
  rw [gramOutP25N16.2, gramOutP25N17.2, gramOutP25N18.2, gramOutP25N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `25`, odd sector. -/
def oddOutLitP25N20 : ℕ := precomputed% 10816 0xdcfa824750894e9b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP25) (slot (80 * 1260) 41 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `25`, even sector. -/
def evenOutLitP25N20 : ℕ := precomputed% 6400 0xe1a00e296446ce52
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP25) (slot (80 * 1257) 41 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N20 : oddOut 25 20 = oddOutLitP25N20 ∧
    evenOut 25 20 = evenOutLitP25N20 := by
  have h0 := oddGramNodesP25_spec 40
  have h1 := oddGramNodesP25_spec 41
  have h2 := evenGramNodesP25_spec 40
  have h3 := evenGramNodesP25_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N20 : slot 128 (25 * (25 + 1)) (oddOut 25 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 20) = 1 := by
  rw [gramOutP25N20.1, gramOutP25N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `25`, odd sector. -/
def oddOutLitP25N21 : ℕ := precomputed% 10816 0xdf977de183a018ac
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP25) (slot (80 * 1260) 43 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `25`, even sector. -/
def evenOutLitP25N21 : ℕ := precomputed% 6400 0x5c7f60a3dfcb2fa5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP25) (slot (80 * 1257) 43 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N21 : oddOut 25 21 = oddOutLitP25N21 ∧
    evenOut 25 21 = evenOutLitP25N21 := by
  have h0 := oddGramNodesP25_spec 42
  have h1 := oddGramNodesP25_spec 43
  have h2 := evenGramNodesP25_spec 42
  have h3 := evenGramNodesP25_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N21 : slot 128 (25 * (25 + 1)) (oddOut 25 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 21) = 1 := by
  rw [gramOutP25N21.1, gramOutP25N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `25`, odd sector. -/
def oddOutLitP25N22 : ℕ := precomputed% 10816 0x198a265aac993ac3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP25) (slot (80 * 1260) 45 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `25`, even sector. -/
def evenOutLitP25N22 : ℕ := precomputed% 6400 0x3d926982a81783cf
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP25) (slot (80 * 1257) 45 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N22 : oddOut 25 22 = oddOutLitP25N22 ∧
    evenOut 25 22 = evenOutLitP25N22 := by
  have h0 := oddGramNodesP25_spec 44
  have h1 := oddGramNodesP25_spec 45
  have h2 := evenGramNodesP25_spec 44
  have h3 := evenGramNodesP25_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N22 : slot 128 (25 * (25 + 1)) (oddOut 25 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 22) = 1 := by
  rw [gramOutP25N22.1, gramOutP25N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `25`, odd sector. -/
def oddOutLitP25N23 : ℕ := precomputed% 10816 0x5b22c55557d7404c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 25 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP25) (slot (80 * 1260) 47 oddGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `25`, even sector. -/
def evenOutLitP25N23 : ℕ := precomputed% 6400 0xb5bdd2c5098bebd2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 25 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP25) (slot (80 * 1257) 47 evenGramNodesP25)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `25` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 25 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP25N23 : oddOut 25 23 = oddOutLitP25N23 ∧
    evenOut 25 23 = evenOutLitP25N23 := by
  have h0 := oddGramNodesP25_spec 46
  have h1 := oddGramNodesP25_spec 47
  have h2 := evenGramNodesP25_spec 46
  have h3 := evenGramNodesP25_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `25`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP25N23 : slot 128 (25 * (25 + 1)) (oddOut 25 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 25 23) = 1 := by
  rw [gramOutP25N23.1, gramOutP25N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `25`, odd sector, plus the
bias. -/
def oddSumLitP25B5 : ℕ := precomputed% 20800 0x44639966a09ad03f
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 20 : ℤ) * pairsWide 650 oddOutLitP25N20)
      ((gramNodeWeight 25 21 : ℤ) * pairsWide 650 oddOutLitP25N21))
      ((gramNodeWeight 25 22 : ℤ) * pairsWide 650 oddOutLitP25N22))
      ((gramNodeWeight 25 23 : ℤ) * pairsWide 650 oddOutLitP25N23))
    (zBias 256 650)))

/-- On panel `25`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP25B5 : (oddSumLitP25B5 : ℤ) =
    (gramNodeWeight 25 20 : ℤ) * pairsWide 650 (oddOut 25 20) +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 650 (oddOut 25 21) +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 650 (oddOut 25 22) +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 650 (oddOut 25 23) + zBias 256 650 := by
  rw [gramOutP25N20.1, gramOutP25N21.1, gramOutP25N22.1, gramOutP25N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `25`, even sector, plus the
bias. -/
def evenSumLitP25B5 : ℕ := precomputed% 12160 0x1a586292d5854e28
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 25 20 : ℤ) * pairsWide 380 evenOutLitP25N20)
      ((gramNodeWeight 25 21 : ℤ) * pairsWide 380 evenOutLitP25N21))
      ((gramNodeWeight 25 22 : ℤ) * pairsWide 380 evenOutLitP25N22))
      ((gramNodeWeight 25 23 : ℤ) * pairsWide 380 evenOutLitP25N23))
    (zBias 256 380)))

/-- On panel `25`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP25B5 : (evenSumLitP25B5 : ℤ) =
    (gramNodeWeight 25 20 : ℤ) * pairsWide 380 (evenOut 25 20) +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 380 (evenOut 25 21) +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 380 (evenOut 25 22) +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 380 (evenOut 25 23) + zBias 256 380 := by
  rw [gramOutP25N20.2, gramOutP25N21.2, gramOutP25N22.2, gramOutP25N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
