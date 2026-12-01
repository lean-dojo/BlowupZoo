/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `8`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `8`, odd sector. -/
def oddOutLitP8N16 : ℕ := precomputed% 10816 0x163362acbad7e65f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP8) (slot (80 * 1260) 33 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `8`, even sector. -/
def evenOutLitP8N16 : ℕ := precomputed% 6400 0xcc8fd370f3957f67
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP8) (slot (80 * 1257) 33 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N16 : oddOut 8 16 = oddOutLitP8N16 ∧
    evenOut 8 16 = evenOutLitP8N16 := by
  have h0 := oddGramNodesP8_spec 32
  have h1 := oddGramNodesP8_spec 33
  have h2 := evenGramNodesP8_spec 32
  have h3 := evenGramNodesP8_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N16 : slot 128 (25 * (25 + 1)) (oddOut 8 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 16) = 1 := by
  rw [gramOutP8N16.1, gramOutP8N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `8`, odd sector. -/
def oddOutLitP8N17 : ℕ := precomputed% 10816 0xa1fec557135fb316
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP8) (slot (80 * 1260) 35 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `8`, even sector. -/
def evenOutLitP8N17 : ℕ := precomputed% 6400 0x1fb877d7fb8b0bfb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP8) (slot (80 * 1257) 35 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N17 : oddOut 8 17 = oddOutLitP8N17 ∧
    evenOut 8 17 = evenOutLitP8N17 := by
  have h0 := oddGramNodesP8_spec 34
  have h1 := oddGramNodesP8_spec 35
  have h2 := evenGramNodesP8_spec 34
  have h3 := evenGramNodesP8_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N17 : slot 128 (25 * (25 + 1)) (oddOut 8 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 17) = 1 := by
  rw [gramOutP8N17.1, gramOutP8N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `8`, odd sector. -/
def oddOutLitP8N18 : ℕ := precomputed% 10816 0x178a7c3670adb9d9
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP8) (slot (80 * 1260) 37 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `8`, even sector. -/
def evenOutLitP8N18 : ℕ := precomputed% 6400 0x92fa430bba57151d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP8) (slot (80 * 1257) 37 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N18 : oddOut 8 18 = oddOutLitP8N18 ∧
    evenOut 8 18 = evenOutLitP8N18 := by
  have h0 := oddGramNodesP8_spec 36
  have h1 := oddGramNodesP8_spec 37
  have h2 := evenGramNodesP8_spec 36
  have h3 := evenGramNodesP8_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N18 : slot 128 (25 * (25 + 1)) (oddOut 8 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 18) = 1 := by
  rw [gramOutP8N18.1, gramOutP8N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `8`, odd sector. -/
def oddOutLitP8N19 : ℕ := precomputed% 10816 0xb21894daba501802
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP8) (slot (80 * 1260) 39 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `8`, even sector. -/
def evenOutLitP8N19 : ℕ := precomputed% 6400 0x11544cc402ca689e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP8) (slot (80 * 1257) 39 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N19 : oddOut 8 19 = oddOutLitP8N19 ∧
    evenOut 8 19 = evenOutLitP8N19 := by
  have h0 := oddGramNodesP8_spec 38
  have h1 := oddGramNodesP8_spec 39
  have h2 := evenGramNodesP8_spec 38
  have h3 := evenGramNodesP8_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N19 : slot 128 (25 * (25 + 1)) (oddOut 8 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 19) = 1 := by
  rw [gramOutP8N19.1, gramOutP8N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B4 : ℕ := precomputed% 20800 0xe9100bcb1d36be65
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 16 : ℤ) * pairsWide 650 oddOutLitP8N16)
      ((gramNodeWeight 8 17 : ℤ) * pairsWide 650 oddOutLitP8N17))
      ((gramNodeWeight 8 18 : ℤ) * pairsWide 650 oddOutLitP8N18))
      ((gramNodeWeight 8 19 : ℤ) * pairsWide 650 oddOutLitP8N19))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B4 : (oddSumLitP8B4 : ℤ) =
    (gramNodeWeight 8 16 : ℤ) * pairsWide 650 (oddOut 8 16) +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 650 (oddOut 8 17) +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 650 (oddOut 8 18) +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 650 (oddOut 8 19) + zBias 256 650 := by
  rw [gramOutP8N16.1, gramOutP8N17.1, gramOutP8N18.1, gramOutP8N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B4 : ℕ := precomputed% 12160 0x9a083621c298530a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 16 : ℤ) * pairsWide 380 evenOutLitP8N16)
      ((gramNodeWeight 8 17 : ℤ) * pairsWide 380 evenOutLitP8N17))
      ((gramNodeWeight 8 18 : ℤ) * pairsWide 380 evenOutLitP8N18))
      ((gramNodeWeight 8 19 : ℤ) * pairsWide 380 evenOutLitP8N19))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B4 : (evenSumLitP8B4 : ℤ) =
    (gramNodeWeight 8 16 : ℤ) * pairsWide 380 (evenOut 8 16) +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 380 (evenOut 8 17) +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 380 (evenOut 8 18) +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 380 (evenOut 8 19) + zBias 256 380 := by
  rw [gramOutP8N16.2, gramOutP8N17.2, gramOutP8N18.2, gramOutP8N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `8`, odd sector. -/
def oddOutLitP8N20 : ℕ := precomputed% 10816 0x55bfecc8df919302
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP8) (slot (80 * 1260) 41 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `8`, even sector. -/
def evenOutLitP8N20 : ℕ := precomputed% 6400 0x4ff9da25ccf149fb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP8) (slot (80 * 1257) 41 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N20 : oddOut 8 20 = oddOutLitP8N20 ∧
    evenOut 8 20 = evenOutLitP8N20 := by
  have h0 := oddGramNodesP8_spec 40
  have h1 := oddGramNodesP8_spec 41
  have h2 := evenGramNodesP8_spec 40
  have h3 := evenGramNodesP8_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N20 : slot 128 (25 * (25 + 1)) (oddOut 8 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 20) = 1 := by
  rw [gramOutP8N20.1, gramOutP8N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `8`, odd sector. -/
def oddOutLitP8N21 : ℕ := precomputed% 10816 0xfda3730d62bccb5f
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP8) (slot (80 * 1260) 43 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `8`, even sector. -/
def evenOutLitP8N21 : ℕ := precomputed% 6400 0xe2dc213d6284c6eb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP8) (slot (80 * 1257) 43 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N21 : oddOut 8 21 = oddOutLitP8N21 ∧
    evenOut 8 21 = evenOutLitP8N21 := by
  have h0 := oddGramNodesP8_spec 42
  have h1 := oddGramNodesP8_spec 43
  have h2 := evenGramNodesP8_spec 42
  have h3 := evenGramNodesP8_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N21 : slot 128 (25 * (25 + 1)) (oddOut 8 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 21) = 1 := by
  rw [gramOutP8N21.1, gramOutP8N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `8`, odd sector. -/
def oddOutLitP8N22 : ℕ := precomputed% 10816 0x3be6665504904f63
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP8) (slot (80 * 1260) 45 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `8`, even sector. -/
def evenOutLitP8N22 : ℕ := precomputed% 6400 0xf7100ae4fb58bc17
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP8) (slot (80 * 1257) 45 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N22 : oddOut 8 22 = oddOutLitP8N22 ∧
    evenOut 8 22 = evenOutLitP8N22 := by
  have h0 := oddGramNodesP8_spec 44
  have h1 := oddGramNodesP8_spec 45
  have h2 := evenGramNodesP8_spec 44
  have h3 := evenGramNodesP8_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N22 : slot 128 (25 * (25 + 1)) (oddOut 8 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 22) = 1 := by
  rw [gramOutP8N22.1, gramOutP8N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `8`, odd sector. -/
def oddOutLitP8N23 : ℕ := precomputed% 10816 0x0c20151dd361d4b6
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 8 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP8) (slot (80 * 1260) 47 oddGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `8`, even sector. -/
def evenOutLitP8N23 : ℕ := precomputed% 6400 0xf9ca8cfade55aebc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 8 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP8) (slot (80 * 1257) 47 evenGramNodesP8)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `8` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 8 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP8N23 : oddOut 8 23 = oddOutLitP8N23 ∧
    evenOut 8 23 = evenOutLitP8N23 := by
  have h0 := oddGramNodesP8_spec 46
  have h1 := oddGramNodesP8_spec 47
  have h2 := evenGramNodesP8_spec 46
  have h3 := evenGramNodesP8_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `8`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP8N23 : slot 128 (25 * (25 + 1)) (oddOut 8 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 8 23) = 1 := by
  rw [gramOutP8N23.1, gramOutP8N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `8`, odd sector, plus the
bias. -/
def oddSumLitP8B5 : ℕ := precomputed% 20800 0xd698e514d55930df
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 20 : ℤ) * pairsWide 650 oddOutLitP8N20)
      ((gramNodeWeight 8 21 : ℤ) * pairsWide 650 oddOutLitP8N21))
      ((gramNodeWeight 8 22 : ℤ) * pairsWide 650 oddOutLitP8N22))
      ((gramNodeWeight 8 23 : ℤ) * pairsWide 650 oddOutLitP8N23))
    (zBias 256 650)))

/-- On panel `8`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP8B5 : (oddSumLitP8B5 : ℤ) =
    (gramNodeWeight 8 20 : ℤ) * pairsWide 650 (oddOut 8 20) +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 650 (oddOut 8 21) +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 650 (oddOut 8 22) +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 650 (oddOut 8 23) + zBias 256 650 := by
  rw [gramOutP8N20.1, gramOutP8N21.1, gramOutP8N22.1, gramOutP8N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `8`, even sector, plus the
bias. -/
def evenSumLitP8B5 : ℕ := precomputed% 12160 0xdbc0eb7796ad3b9e
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 8 20 : ℤ) * pairsWide 380 evenOutLitP8N20)
      ((gramNodeWeight 8 21 : ℤ) * pairsWide 380 evenOutLitP8N21))
      ((gramNodeWeight 8 22 : ℤ) * pairsWide 380 evenOutLitP8N22))
      ((gramNodeWeight 8 23 : ℤ) * pairsWide 380 evenOutLitP8N23))
    (zBias 256 380)))

/-- On panel `8`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP8B5 : (evenSumLitP8B5 : ℤ) =
    (gramNodeWeight 8 20 : ℤ) * pairsWide 380 (evenOut 8 20) +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 380 (evenOut 8 21) +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 380 (evenOut 8 22) +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 380 (evenOut 8 23) + zBias 256 380 := by
  rw [gramOutP8N20.2, gramOutP8N21.2, gramOutP8N22.2, gramOutP8N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
