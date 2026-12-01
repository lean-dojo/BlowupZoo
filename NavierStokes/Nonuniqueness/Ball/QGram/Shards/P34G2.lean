/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34

/-!
# The Gram kernel at nodes `16`, …, `23` of panel `34`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `4` and `5`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `16` of panel `34`, odd sector. -/
def oddOutLitP34N16 : ℕ := precomputed% 10816 0x7d1cadd59c2ac304
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1260) 32 oddGramNodesP34) (slot (80 * 1260) 33 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `16` of panel `34`, even sector. -/
def evenOutLitP34N16 : ℕ := precomputed% 6400 0xf15cb7c44793f293
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 16) (gramNodeV 40 16)) gramMomentZ
    (slot (80 * 1257) 32 evenGramNodesP34) (slot (80 * 1257) 33 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `16` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 16 / gramNodeV 40 16`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N16 : oddOut 34 16 = oddOutLitP34N16 ∧
    evenOut 34 16 = evenOutLitP34N16 := by
  have h0 := oddGramNodesP34_spec 32
  have h1 := oddGramNodesP34_spec 33
  have h2 := evenGramNodesP34_spec 32
  have h3 := evenGramNodesP34_spec 33
  rw [show ((32 : Fin 64) : ℕ) = 32 from rfl, show (32 : ℕ) % 2 = 0 from rfl,
    show (32 : ℕ) / 2 = 16 from rfl] at h0 h2
  rw [show ((33 : Fin 64) : ℕ) = 33 from rfl, show (33 : ℕ) % 2 = 1 from rfl,
    show (33 : ℕ) / 2 = 16 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `16` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N16 : slot 128 (25 * (25 + 1)) (oddOut 34 16) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 16) = 1 := by
  rw [gramOutP34N16.1, gramOutP34N16.2]
  decide +kernel

/-- The output of the kernel at node `17` of panel `34`, odd sector. -/
def oddOutLitP34N17 : ℕ := precomputed% 10816 0x6165a6ef948a3698
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1260) 34 oddGramNodesP34) (slot (80 * 1260) 35 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `17` of panel `34`, even sector. -/
def evenOutLitP34N17 : ℕ := precomputed% 6400 0xaad6c3fa28a6329b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 17) (gramNodeV 40 17)) gramMomentZ
    (slot (80 * 1257) 34 evenGramNodesP34) (slot (80 * 1257) 35 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `17` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 17 / gramNodeV 40 17`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N17 : oddOut 34 17 = oddOutLitP34N17 ∧
    evenOut 34 17 = evenOutLitP34N17 := by
  have h0 := oddGramNodesP34_spec 34
  have h1 := oddGramNodesP34_spec 35
  have h2 := evenGramNodesP34_spec 34
  have h3 := evenGramNodesP34_spec 35
  rw [show ((34 : Fin 64) : ℕ) = 34 from rfl, show (34 : ℕ) % 2 = 0 from rfl,
    show (34 : ℕ) / 2 = 17 from rfl] at h0 h2
  rw [show ((35 : Fin 64) : ℕ) = 35 from rfl, show (35 : ℕ) % 2 = 1 from rfl,
    show (35 : ℕ) / 2 = 17 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `17` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N17 : slot 128 (25 * (25 + 1)) (oddOut 34 17) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 17) = 1 := by
  rw [gramOutP34N17.1, gramOutP34N17.2]
  decide +kernel

/-- The output of the kernel at node `18` of panel `34`, odd sector. -/
def oddOutLitP34N18 : ℕ := precomputed% 10816 0xa26f0593e4605a80
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1260) 36 oddGramNodesP34) (slot (80 * 1260) 37 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `18` of panel `34`, even sector. -/
def evenOutLitP34N18 : ℕ := precomputed% 6400 0x607e679704c1ce9b
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 18) (gramNodeV 40 18)) gramMomentZ
    (slot (80 * 1257) 36 evenGramNodesP34) (slot (80 * 1257) 37 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `18` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 18 / gramNodeV 40 18`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N18 : oddOut 34 18 = oddOutLitP34N18 ∧
    evenOut 34 18 = evenOutLitP34N18 := by
  have h0 := oddGramNodesP34_spec 36
  have h1 := oddGramNodesP34_spec 37
  have h2 := evenGramNodesP34_spec 36
  have h3 := evenGramNodesP34_spec 37
  rw [show ((36 : Fin 64) : ℕ) = 36 from rfl, show (36 : ℕ) % 2 = 0 from rfl,
    show (36 : ℕ) / 2 = 18 from rfl] at h0 h2
  rw [show ((37 : Fin 64) : ℕ) = 37 from rfl, show (37 : ℕ) % 2 = 1 from rfl,
    show (37 : ℕ) / 2 = 18 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `18` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N18 : slot 128 (25 * (25 + 1)) (oddOut 34 18) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 18) = 1 := by
  rw [gramOutP34N18.1, gramOutP34N18.2]
  decide +kernel

/-- The output of the kernel at node `19` of panel `34`, odd sector. -/
def oddOutLitP34N19 : ℕ := precomputed% 10816 0xd0122cbc368c5244
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1260) 38 oddGramNodesP34) (slot (80 * 1260) 39 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `19` of panel `34`, even sector. -/
def evenOutLitP34N19 : ℕ := precomputed% 6400 0x6c709a3a971d9987
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 19) (gramNodeV 40 19)) gramMomentZ
    (slot (80 * 1257) 38 evenGramNodesP34) (slot (80 * 1257) 39 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `19` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 19 / gramNodeV 40 19`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N19 : oddOut 34 19 = oddOutLitP34N19 ∧
    evenOut 34 19 = evenOutLitP34N19 := by
  have h0 := oddGramNodesP34_spec 38
  have h1 := oddGramNodesP34_spec 39
  have h2 := evenGramNodesP34_spec 38
  have h3 := evenGramNodesP34_spec 39
  rw [show ((38 : Fin 64) : ℕ) = 38 from rfl, show (38 : ℕ) % 2 = 0 from rfl,
    show (38 : ℕ) / 2 = 19 from rfl] at h0 h2
  rw [show ((39 : Fin 64) : ℕ) = 39 from rfl, show (39 : ℕ) % 2 = 1 from rfl,
    show (39 : ℕ) / 2 = 19 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `19` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N19 : slot 128 (25 * (25 + 1)) (oddOut 34 19) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 19) = 1 := by
  rw [gramOutP34N19.1, gramOutP34N19.2]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B4 : ℕ := precomputed% 20800 0x8b12bee84c6ca00b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 16 : ℤ) * pairsWide 650 oddOutLitP34N16)
      ((gramNodeWeight 34 17 : ℤ) * pairsWide 650 oddOutLitP34N17))
      ((gramNodeWeight 34 18 : ℤ) * pairsWide 650 oddOutLitP34N18))
      ((gramNodeWeight 34 19 : ℤ) * pairsWide 650 oddOutLitP34N19))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B4 : (oddSumLitP34B4 : ℤ) =
    (gramNodeWeight 34 16 : ℤ) * pairsWide 650 (oddOut 34 16) +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 650 (oddOut 34 17) +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 650 (oddOut 34 18) +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 650 (oddOut 34 19) + zBias 256 650 := by
  rw [gramOutP34N16.1, gramOutP34N17.1, gramOutP34N18.1, gramOutP34N19.1]
  decide +kernel

/-- The weighted pair rows of the nodes `16`, …, `19` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B4 : ℕ := precomputed% 12160 0x86c93544768218b7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 16 : ℤ) * pairsWide 380 evenOutLitP34N16)
      ((gramNodeWeight 34 17 : ℤ) * pairsWide 380 evenOutLitP34N17))
      ((gramNodeWeight 34 18 : ℤ) * pairsWide 380 evenOutLitP34N18))
      ((gramNodeWeight 34 19 : ℤ) * pairsWide 380 evenOutLitP34N19))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `16 ≤ i < 20`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B4 : (evenSumLitP34B4 : ℤ) =
    (gramNodeWeight 34 16 : ℤ) * pairsWide 380 (evenOut 34 16) +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 380 (evenOut 34 17) +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 380 (evenOut 34 18) +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 380 (evenOut 34 19) + zBias 256 380 := by
  rw [gramOutP34N16.2, gramOutP34N17.2, gramOutP34N18.2, gramOutP34N19.2]
  decide +kernel

/-- The output of the kernel at node `20` of panel `34`, odd sector. -/
def oddOutLitP34N20 : ℕ := precomputed% 10816 0x36ffb9a373b44c20
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1260) 40 oddGramNodesP34) (slot (80 * 1260) 41 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `20` of panel `34`, even sector. -/
def evenOutLitP34N20 : ℕ := precomputed% 6400 0xbb39206e0d0c4840
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 20) (gramNodeV 40 20)) gramMomentZ
    (slot (80 * 1257) 40 evenGramNodesP34) (slot (80 * 1257) 41 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `20` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 20 / gramNodeV 40 20`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N20 : oddOut 34 20 = oddOutLitP34N20 ∧
    evenOut 34 20 = evenOutLitP34N20 := by
  have h0 := oddGramNodesP34_spec 40
  have h1 := oddGramNodesP34_spec 41
  have h2 := evenGramNodesP34_spec 40
  have h3 := evenGramNodesP34_spec 41
  rw [show ((40 : Fin 64) : ℕ) = 40 from rfl, show (40 : ℕ) % 2 = 0 from rfl,
    show (40 : ℕ) / 2 = 20 from rfl] at h0 h2
  rw [show ((41 : Fin 64) : ℕ) = 41 from rfl, show (41 : ℕ) % 2 = 1 from rfl,
    show (41 : ℕ) / 2 = 20 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `20` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N20 : slot 128 (25 * (25 + 1)) (oddOut 34 20) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 20) = 1 := by
  rw [gramOutP34N20.1, gramOutP34N20.2]
  decide +kernel

/-- The output of the kernel at node `21` of panel `34`, odd sector. -/
def oddOutLitP34N21 : ℕ := precomputed% 10816 0xdfbbf2ea21655b7d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1260) 42 oddGramNodesP34) (slot (80 * 1260) 43 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `21` of panel `34`, even sector. -/
def evenOutLitP34N21 : ℕ := precomputed% 6400 0x478ac377d7e652af
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 21) (gramNodeV 40 21)) gramMomentZ
    (slot (80 * 1257) 42 evenGramNodesP34) (slot (80 * 1257) 43 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `21` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 21 / gramNodeV 40 21`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N21 : oddOut 34 21 = oddOutLitP34N21 ∧
    evenOut 34 21 = evenOutLitP34N21 := by
  have h0 := oddGramNodesP34_spec 42
  have h1 := oddGramNodesP34_spec 43
  have h2 := evenGramNodesP34_spec 42
  have h3 := evenGramNodesP34_spec 43
  rw [show ((42 : Fin 64) : ℕ) = 42 from rfl, show (42 : ℕ) % 2 = 0 from rfl,
    show (42 : ℕ) / 2 = 21 from rfl] at h0 h2
  rw [show ((43 : Fin 64) : ℕ) = 43 from rfl, show (43 : ℕ) % 2 = 1 from rfl,
    show (43 : ℕ) / 2 = 21 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `21` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N21 : slot 128 (25 * (25 + 1)) (oddOut 34 21) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 21) = 1 := by
  rw [gramOutP34N21.1, gramOutP34N21.2]
  decide +kernel

/-- The output of the kernel at node `22` of panel `34`, odd sector. -/
def oddOutLitP34N22 : ℕ := precomputed% 10816 0x19d76c08fe7badad
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1260) 44 oddGramNodesP34) (slot (80 * 1260) 45 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `22` of panel `34`, even sector. -/
def evenOutLitP34N22 : ℕ := precomputed% 6400 0x0d8de41103db9475
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 22) (gramNodeV 40 22)) gramMomentZ
    (slot (80 * 1257) 44 evenGramNodesP34) (slot (80 * 1257) 45 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `22` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 22 / gramNodeV 40 22`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N22 : oddOut 34 22 = oddOutLitP34N22 ∧
    evenOut 34 22 = evenOutLitP34N22 := by
  have h0 := oddGramNodesP34_spec 44
  have h1 := oddGramNodesP34_spec 45
  have h2 := evenGramNodesP34_spec 44
  have h3 := evenGramNodesP34_spec 45
  rw [show ((44 : Fin 64) : ℕ) = 44 from rfl, show (44 : ℕ) % 2 = 0 from rfl,
    show (44 : ℕ) / 2 = 22 from rfl] at h0 h2
  rw [show ((45 : Fin 64) : ℕ) = 45 from rfl, show (45 : ℕ) % 2 = 1 from rfl,
    show (45 : ℕ) / 2 = 22 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `22` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N22 : slot 128 (25 * (25 + 1)) (oddOut 34 22) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 22) = 1 := by
  rw [gramOutP34N22.1, gramOutP34N22.2]
  decide +kernel

/-- The output of the kernel at node `23` of panel `34`, odd sector. -/
def oddOutLitP34N23 : ℕ := precomputed% 10816 0x19add294a69c671e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 34 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1260) 46 oddGramNodesP34) (slot (80 * 1260) 47 oddGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `23` of panel `34`, even sector. -/
def evenOutLitP34N23 : ℕ := precomputed% 6400 0xacc0225f4b05ce2a
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 34 23) (gramNodeV 40 23)) gramMomentZ
    (slot (80 * 1257) 46 evenGramNodesP34) (slot (80 * 1257) 47 evenGramNodesP34)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `23` of panel `34` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 34 23 / gramNodeV 40 23`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP34N23 : oddOut 34 23 = oddOutLitP34N23 ∧
    evenOut 34 23 = evenOutLitP34N23 := by
  have h0 := oddGramNodesP34_spec 46
  have h1 := oddGramNodesP34_spec 47
  have h2 := evenGramNodesP34_spec 46
  have h3 := evenGramNodesP34_spec 47
  rw [show ((46 : Fin 64) : ℕ) = 46 from rfl, show (46 : ℕ) % 2 = 0 from rfl,
    show (46 : ℕ) / 2 = 23 from rfl] at h0 h2
  rw [show ((47 : Fin 64) : ℕ) = 47 from rfl, show (47 : ℕ) % 2 = 1 from rfl,
    show (47 : ℕ) / 2 = 23 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `23` of panel `34`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP34N23 : slot 128 (25 * (25 + 1)) (oddOut 34 23) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 34 23) = 1 := by
  rw [gramOutP34N23.1, gramOutP34N23.2]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `34`, odd sector, plus the
bias. -/
def oddSumLitP34B5 : ℕ := precomputed% 20800 0x97c7dd99e228b531
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 20 : ℤ) * pairsWide 650 oddOutLitP34N20)
      ((gramNodeWeight 34 21 : ℤ) * pairsWide 650 oddOutLitP34N21))
      ((gramNodeWeight 34 22 : ℤ) * pairsWide 650 oddOutLitP34N22))
      ((gramNodeWeight 34 23 : ℤ) * pairsWide 650 oddOutLitP34N23))
    (zBias 256 650)))

/-- On panel `34`, the stored odd sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP34B5 : (oddSumLitP34B5 : ℤ) =
    (gramNodeWeight 34 20 : ℤ) * pairsWide 650 (oddOut 34 20) +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 650 (oddOut 34 21) +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 650 (oddOut 34 22) +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 650 (oddOut 34 23) + zBias 256 650 := by
  rw [gramOutP34N20.1, gramOutP34N21.1, gramOutP34N22.1, gramOutP34N23.1]
  decide +kernel

/-- The weighted pair rows of the nodes `20`, …, `23` of panel `34`, even sector, plus the
bias. -/
def evenSumLitP34B5 : ℕ := precomputed% 12160 0xc65a04a522eb2924
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 34 20 : ℤ) * pairsWide 380 evenOutLitP34N20)
      ((gramNodeWeight 34 21 : ℤ) * pairsWide 380 evenOutLitP34N21))
      ((gramNodeWeight 34 22 : ℤ) * pairsWide 380 evenOutLitP34N22))
      ((gramNodeWeight 34 23 : ℤ) * pairsWide 380 evenOutLitP34N23))
    (zBias 256 380)))

/-- On panel `34`, the stored even sum over nodes `20 ≤ i < 24`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP34B5 : (evenSumLitP34B5 : ℤ) =
    (gramNodeWeight 34 20 : ℤ) * pairsWide 380 (evenOut 34 20) +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 380 (evenOut 34 21) +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 380 (evenOut 34 22) +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 380 (evenOut 34 23) + zBias 256 380 := by
  rw [gramOutP34N20.2, gramOutP34N21.2, gramOutP34N22.2, gramOutP34N23.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
