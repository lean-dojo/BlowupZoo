/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `35`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `35`, odd sector. -/
def oddOutLitP35N16 : ℕ := precomputed% 10816 0xa944d64655b846fd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP35) (slot (80 * 1260) 33 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `35`, even sector. -/
def evenOutLitP35N16 : ℕ := precomputed% 6400 0xa3bf0716c038e9d5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP35) (slot (80 * 1257) 33 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N16 : oddOut 35 16 = oddOutLitP35N16 ∧
    evenOut 35 16 = evenOutLitP35N16 := by
  have h0 := oddGramNodesP35_spec 32
  have h1 := oddGramNodesP35_spec 33
  have h2 := evenGramNodesP35_spec 32
  have h3 := evenGramNodesP35_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N16 : slot 128 (25 * (25 + 1)) (oddOut 35 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 16) = 1 := by
  rw [gramOutP35N16.1, gramOutP35N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `35`, odd sector. -/
def oddOutLitP35N17 : ℕ := precomputed% 10816 0xb3b1145ac420e9ef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP35) (slot (80 * 1260) 35 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `35`, even sector. -/
def evenOutLitP35N17 : ℕ := precomputed% 6400 0xcb52db22bfc69662
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP35) (slot (80 * 1257) 35 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N17 : oddOut 35 17 = oddOutLitP35N17 ∧
    evenOut 35 17 = evenOutLitP35N17 := by
  have h0 := oddGramNodesP35_spec 34
  have h1 := oddGramNodesP35_spec 35
  have h2 := evenGramNodesP35_spec 34
  have h3 := evenGramNodesP35_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N17 : slot 128 (25 * (25 + 1)) (oddOut 35 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 17) = 1 := by
  rw [gramOutP35N17.1, gramOutP35N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `35`, odd sector. -/
def oddOutLitP35N18 : ℕ := precomputed% 10816 0x3cfb21a30b26bfbb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP35) (slot (80 * 1260) 37 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `35`, even sector. -/
def evenOutLitP35N18 : ℕ := precomputed% 6400 0xab071019ae93e462
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP35) (slot (80 * 1257) 37 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N18 : oddOut 35 18 = oddOutLitP35N18 ∧
    evenOut 35 18 = evenOutLitP35N18 := by
  have h0 := oddGramNodesP35_spec 36
  have h1 := oddGramNodesP35_spec 37
  have h2 := evenGramNodesP35_spec 36
  have h3 := evenGramNodesP35_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N18 : slot 128 (25 * (25 + 1)) (oddOut 35 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 18) = 1 := by
  rw [gramOutP35N18.1, gramOutP35N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `35`, odd sector. -/
def oddOutLitP35N19 : ℕ := precomputed% 10816 0x8402bbf4fb071a32
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP35) (slot (80 * 1260) 39 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `35`, even sector. -/
def evenOutLitP35N19 : ℕ := precomputed% 6400 0xc3b35bd79fbef317
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP35) (slot (80 * 1257) 39 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N19 : oddOut 35 19 = oddOutLitP35N19 ∧
    evenOut 35 19 = evenOutLitP35N19 := by
  have h0 := oddGramNodesP35_spec 38
  have h1 := oddGramNodesP35_spec 39
  have h2 := evenGramNodesP35_spec 38
  have h3 := evenGramNodesP35_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N19 : slot 128 (25 * (25 + 1)) (oddOut 35 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 19) = 1 := by
  rw [gramOutP35N19.1, gramOutP35N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B4 : ℕ := precomputed% 20800 0x827e0e4ee2e7b3b5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 16 : ℤ) * pairsWide 650 oddOutLitP35N16)
      ((gramNodeWeight 35 17 : ℤ) * pairsWide 650 oddOutLitP35N17))
      ((gramNodeWeight 35 18 : ℤ) * pairsWide 650 oddOutLitP35N18))
      ((gramNodeWeight 35 19 : ℤ) * pairsWide 650 oddOutLitP35N19))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B4 : (oddSumLitP35B4 : ℤ) =
    (gramNodeWeight 35 16 : ℤ) * pairsWide 650 (oddOut 35 16) +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 650 (oddOut 35 17) +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 650 (oddOut 35 18) +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 650 (oddOut 35 19) + zBias 256 650 := by
  rw [gramOutP35N16.1, gramOutP35N17.1, gramOutP35N18.1, gramOutP35N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B4 : ℕ := precomputed% 12160 0xd76f8f90622e19e9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 16 : ℤ) * pairsWide 380 evenOutLitP35N16)
      ((gramNodeWeight 35 17 : ℤ) * pairsWide 380 evenOutLitP35N17))
      ((gramNodeWeight 35 18 : ℤ) * pairsWide 380 evenOutLitP35N18))
      ((gramNodeWeight 35 19 : ℤ) * pairsWide 380 evenOutLitP35N19))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B4 : (evenSumLitP35B4 : ℤ) =
    (gramNodeWeight 35 16 : ℤ) * pairsWide 380 (evenOut 35 16) +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 380 (evenOut 35 17) +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 380 (evenOut 35 18) +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 380 (evenOut 35 19) + zBias 256 380 := by
  rw [gramOutP35N16.2, gramOutP35N17.2, gramOutP35N18.2, gramOutP35N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `35`, odd sector. -/
def oddOutLitP35N20 : ℕ := precomputed% 10816 0xe10ff548b13e2c87
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP35) (slot (80 * 1260) 41 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `35`, even sector. -/
def evenOutLitP35N20 : ℕ := precomputed% 6400 0x7f741b8fa0644d4d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP35) (slot (80 * 1257) 41 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N20 : oddOut 35 20 = oddOutLitP35N20 ∧
    evenOut 35 20 = evenOutLitP35N20 := by
  have h0 := oddGramNodesP35_spec 40
  have h1 := oddGramNodesP35_spec 41
  have h2 := evenGramNodesP35_spec 40
  have h3 := evenGramNodesP35_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N20 : slot 128 (25 * (25 + 1)) (oddOut 35 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 20) = 1 := by
  rw [gramOutP35N20.1, gramOutP35N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `35`, odd sector. -/
def oddOutLitP35N21 : ℕ := precomputed% 10816 0x6326e3149996e8fd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP35) (slot (80 * 1260) 43 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `35`, even sector. -/
def evenOutLitP35N21 : ℕ := precomputed% 6400 0x90211ecc31d95245
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP35) (slot (80 * 1257) 43 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N21 : oddOut 35 21 = oddOutLitP35N21 ∧
    evenOut 35 21 = evenOutLitP35N21 := by
  have h0 := oddGramNodesP35_spec 42
  have h1 := oddGramNodesP35_spec 43
  have h2 := evenGramNodesP35_spec 42
  have h3 := evenGramNodesP35_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N21 : slot 128 (25 * (25 + 1)) (oddOut 35 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 21) = 1 := by
  rw [gramOutP35N21.1, gramOutP35N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `35`, odd sector. -/
def oddOutLitP35N22 : ℕ := precomputed% 10816 0x7250b0d1dce1db86
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP35) (slot (80 * 1260) 45 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `35`, even sector. -/
def evenOutLitP35N22 : ℕ := precomputed% 6400 0xfcf49d08fdc60a18
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP35) (slot (80 * 1257) 45 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N22 : oddOut 35 22 = oddOutLitP35N22 ∧
    evenOut 35 22 = evenOutLitP35N22 := by
  have h0 := oddGramNodesP35_spec 44
  have h1 := oddGramNodesP35_spec 45
  have h2 := evenGramNodesP35_spec 44
  have h3 := evenGramNodesP35_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N22 : slot 128 (25 * (25 + 1)) (oddOut 35 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 22) = 1 := by
  rw [gramOutP35N22.1, gramOutP35N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `35`, odd sector. -/
def oddOutLitP35N23 : ℕ := precomputed% 10816 0xfa7cad0907ccf61d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP35) (slot (80 * 1260) 47 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `35`, even sector. -/
def evenOutLitP35N23 : ℕ := precomputed% 6400 0xe89f4b3f5eca78aa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP35) (slot (80 * 1257) 47 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N23 : oddOut 35 23 = oddOutLitP35N23 ∧
    evenOut 35 23 = evenOutLitP35N23 := by
  have h0 := oddGramNodesP35_spec 46
  have h1 := oddGramNodesP35_spec 47
  have h2 := evenGramNodesP35_spec 46
  have h3 := evenGramNodesP35_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N23 : slot 128 (25 * (25 + 1)) (oddOut 35 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 23) = 1 := by
  rw [gramOutP35N23.1, gramOutP35N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B5 : ℕ := precomputed% 20800 0xc9dcb7e2c8dbe4ab
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 20 : ℤ) * pairsWide 650 oddOutLitP35N20)
      ((gramNodeWeight 35 21 : ℤ) * pairsWide 650 oddOutLitP35N21))
      ((gramNodeWeight 35 22 : ℤ) * pairsWide 650 oddOutLitP35N22))
      ((gramNodeWeight 35 23 : ℤ) * pairsWide 650 oddOutLitP35N23))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B5 : (oddSumLitP35B5 : ℤ) =
    (gramNodeWeight 35 20 : ℤ) * pairsWide 650 (oddOut 35 20) +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 650 (oddOut 35 21) +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 650 (oddOut 35 22) +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 650 (oddOut 35 23) + zBias 256 650 := by
  rw [gramOutP35N20.1, gramOutP35N21.1, gramOutP35N22.1, gramOutP35N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B5 : ℕ := precomputed% 12160 0x9ed34d677d082a1c
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 20 : ℤ) * pairsWide 380 evenOutLitP35N20)
      ((gramNodeWeight 35 21 : ℤ) * pairsWide 380 evenOutLitP35N21))
      ((gramNodeWeight 35 22 : ℤ) * pairsWide 380 evenOutLitP35N22))
      ((gramNodeWeight 35 23 : ℤ) * pairsWide 380 evenOutLitP35N23))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B5 : (evenSumLitP35B5 : ℤ) =
    (gramNodeWeight 35 20 : ℤ) * pairsWide 380 (evenOut 35 20) +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 380 (evenOut 35 21) +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 380 (evenOut 35 22) +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 380 (evenOut 35 23) + zBias 256 380 := by
  rw [gramOutP35N20.2, gramOutP35N21.2, gramOutP35N22.2, gramOutP35N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
