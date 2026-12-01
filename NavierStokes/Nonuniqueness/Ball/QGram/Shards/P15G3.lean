/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The Gram kernel at nodes `24`, …, `31` of panel `15`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `6` and `7`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `24` of panel `15`, odd sector. -/
def oddOutLitP15N24 : ℕ := precomputed% 10816 0x183080be9b692449
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1260) 48 oddGramNodesP15) (slot (80 * 1260) 49 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `24` of panel `15`, even sector. -/
def evenOutLitP15N24 : ℕ := precomputed% 6400 0x5756eae3c83a07b5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 24) (gramNodeV 40 24)) gramMomentZ
    (slot (80 * 1257) 48 evenGramNodesP15) (slot (80 * 1257) 49 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `24` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 24 / gramNodeV 40 24`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N24 : oddOut 15 24 = oddOutLitP15N24 ∧
    evenOut 15 24 = evenOutLitP15N24 := by
  have h0 := oddGramNodesP15_spec 48
  have h1 := oddGramNodesP15_spec 49
  have h2 := evenGramNodesP15_spec 48
  have h3 := evenGramNodesP15_spec 49
  rw [show ((48 : Fin 64) : ℕ) = 48 from rfl, show (48 : ℕ) % 2 = 0 from rfl,
    show (48 : ℕ) / 2 = 24 from rfl] at h0 h2
  rw [show ((49 : Fin 64) : ℕ) = 49 from rfl, show (49 : ℕ) % 2 = 1 from rfl,
    show (49 : ℕ) / 2 = 24 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `24` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N24 : slot 128 (25 * (25 + 1)) (oddOut 15 24) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 24) = 1 := by
  rw [gramOutP15N24.1, gramOutP15N24.2]
  decide +kernel

/-- The output of the kernel at node `25` of panel `15`, odd sector. -/
def oddOutLitP15N25 : ℕ := precomputed% 10816 0xefe9957ba2fc12dc
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1260) 50 oddGramNodesP15) (slot (80 * 1260) 51 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `25` of panel `15`, even sector. -/
def evenOutLitP15N25 : ℕ := precomputed% 6400 0xa7af72629e9f4244
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 25) (gramNodeV 40 25)) gramMomentZ
    (slot (80 * 1257) 50 evenGramNodesP15) (slot (80 * 1257) 51 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `25` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 25 / gramNodeV 40 25`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N25 : oddOut 15 25 = oddOutLitP15N25 ∧
    evenOut 15 25 = evenOutLitP15N25 := by
  have h0 := oddGramNodesP15_spec 50
  have h1 := oddGramNodesP15_spec 51
  have h2 := evenGramNodesP15_spec 50
  have h3 := evenGramNodesP15_spec 51
  rw [show ((50 : Fin 64) : ℕ) = 50 from rfl, show (50 : ℕ) % 2 = 0 from rfl,
    show (50 : ℕ) / 2 = 25 from rfl] at h0 h2
  rw [show ((51 : Fin 64) : ℕ) = 51 from rfl, show (51 : ℕ) % 2 = 1 from rfl,
    show (51 : ℕ) / 2 = 25 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `25` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N25 : slot 128 (25 * (25 + 1)) (oddOut 15 25) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 25) = 1 := by
  rw [gramOutP15N25.1, gramOutP15N25.2]
  decide +kernel

/-- The output of the kernel at node `26` of panel `15`, odd sector. -/
def oddOutLitP15N26 : ℕ := precomputed% 10816 0x6f537ccf088daa0a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1260) 52 oddGramNodesP15) (slot (80 * 1260) 53 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `26` of panel `15`, even sector. -/
def evenOutLitP15N26 : ℕ := precomputed% 6400 0x393007882d9ee0b2
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 26) (gramNodeV 40 26)) gramMomentZ
    (slot (80 * 1257) 52 evenGramNodesP15) (slot (80 * 1257) 53 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `26` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 26 / gramNodeV 40 26`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N26 : oddOut 15 26 = oddOutLitP15N26 ∧
    evenOut 15 26 = evenOutLitP15N26 := by
  have h0 := oddGramNodesP15_spec 52
  have h1 := oddGramNodesP15_spec 53
  have h2 := evenGramNodesP15_spec 52
  have h3 := evenGramNodesP15_spec 53
  rw [show ((52 : Fin 64) : ℕ) = 52 from rfl, show (52 : ℕ) % 2 = 0 from rfl,
    show (52 : ℕ) / 2 = 26 from rfl] at h0 h2
  rw [show ((53 : Fin 64) : ℕ) = 53 from rfl, show (53 : ℕ) % 2 = 1 from rfl,
    show (53 : ℕ) / 2 = 26 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `26` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N26 : slot 128 (25 * (25 + 1)) (oddOut 15 26) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 26) = 1 := by
  rw [gramOutP15N26.1, gramOutP15N26.2]
  decide +kernel

/-- The output of the kernel at node `27` of panel `15`, odd sector. -/
def oddOutLitP15N27 : ℕ := precomputed% 10816 0x08bf3f19e42b5134
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1260) 54 oddGramNodesP15) (slot (80 * 1260) 55 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `27` of panel `15`, even sector. -/
def evenOutLitP15N27 : ℕ := precomputed% 6400 0x3f803aebbb5c1cb0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 27) (gramNodeV 40 27)) gramMomentZ
    (slot (80 * 1257) 54 evenGramNodesP15) (slot (80 * 1257) 55 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `27` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 27 / gramNodeV 40 27`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N27 : oddOut 15 27 = oddOutLitP15N27 ∧
    evenOut 15 27 = evenOutLitP15N27 := by
  have h0 := oddGramNodesP15_spec 54
  have h1 := oddGramNodesP15_spec 55
  have h2 := evenGramNodesP15_spec 54
  have h3 := evenGramNodesP15_spec 55
  rw [show ((54 : Fin 64) : ℕ) = 54 from rfl, show (54 : ℕ) % 2 = 0 from rfl,
    show (54 : ℕ) / 2 = 27 from rfl] at h0 h2
  rw [show ((55 : Fin 64) : ℕ) = 55 from rfl, show (55 : ℕ) % 2 = 1 from rfl,
    show (55 : ℕ) / 2 = 27 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `27` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N27 : slot 128 (25 * (25 + 1)) (oddOut 15 27) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 27) = 1 := by
  rw [gramOutP15N27.1, gramOutP15N27.2]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B6 : ℕ := precomputed% 20800 0xc80441d9072c58a1
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 24 : ℤ) * pairsWide 650 oddOutLitP15N24)
      ((gramNodeWeight 15 25 : ℤ) * pairsWide 650 oddOutLitP15N25))
      ((gramNodeWeight 15 26 : ℤ) * pairsWide 650 oddOutLitP15N26))
      ((gramNodeWeight 15 27 : ℤ) * pairsWide 650 oddOutLitP15N27))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B6 : (oddSumLitP15B6 : ℤ) =
    (gramNodeWeight 15 24 : ℤ) * pairsWide 650 (oddOut 15 24) +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 650 (oddOut 15 25) +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 650 (oddOut 15 26) +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 650 (oddOut 15 27) + zBias 256 650 := by
  rw [gramOutP15N24.1, gramOutP15N25.1, gramOutP15N26.1, gramOutP15N27.1]
  decide +kernel

/-- The weighted pair rows of the nodes `24`, …, `27` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B6 : ℕ := precomputed% 12160 0xca7bce9bca71fbd8
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 24 : ℤ) * pairsWide 380 evenOutLitP15N24)
      ((gramNodeWeight 15 25 : ℤ) * pairsWide 380 evenOutLitP15N25))
      ((gramNodeWeight 15 26 : ℤ) * pairsWide 380 evenOutLitP15N26))
      ((gramNodeWeight 15 27 : ℤ) * pairsWide 380 evenOutLitP15N27))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `24 ≤ i < 28`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B6 : (evenSumLitP15B6 : ℤ) =
    (gramNodeWeight 15 24 : ℤ) * pairsWide 380 (evenOut 15 24) +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 380 (evenOut 15 25) +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 380 (evenOut 15 26) +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 380 (evenOut 15 27) + zBias 256 380 := by
  rw [gramOutP15N24.2, gramOutP15N25.2, gramOutP15N26.2, gramOutP15N27.2]
  decide +kernel

/-- The output of the kernel at node `28` of panel `15`, odd sector. -/
def oddOutLitP15N28 : ℕ := precomputed% 10816 0xbb84ba02455c6999
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1260) 56 oddGramNodesP15) (slot (80 * 1260) 57 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `28` of panel `15`, even sector. -/
def evenOutLitP15N28 : ℕ := precomputed% 6400 0x7cbea76750e845ed
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 28) (gramNodeV 40 28)) gramMomentZ
    (slot (80 * 1257) 56 evenGramNodesP15) (slot (80 * 1257) 57 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `28` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 28 / gramNodeV 40 28`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N28 : oddOut 15 28 = oddOutLitP15N28 ∧
    evenOut 15 28 = evenOutLitP15N28 := by
  have h0 := oddGramNodesP15_spec 56
  have h1 := oddGramNodesP15_spec 57
  have h2 := evenGramNodesP15_spec 56
  have h3 := evenGramNodesP15_spec 57
  rw [show ((56 : Fin 64) : ℕ) = 56 from rfl, show (56 : ℕ) % 2 = 0 from rfl,
    show (56 : ℕ) / 2 = 28 from rfl] at h0 h2
  rw [show ((57 : Fin 64) : ℕ) = 57 from rfl, show (57 : ℕ) % 2 = 1 from rfl,
    show (57 : ℕ) / 2 = 28 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `28` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N28 : slot 128 (25 * (25 + 1)) (oddOut 15 28) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 28) = 1 := by
  rw [gramOutP15N28.1, gramOutP15N28.2]
  decide +kernel

/-- The output of the kernel at node `29` of panel `15`, odd sector. -/
def oddOutLitP15N29 : ℕ := precomputed% 10816 0xe223aa1dc65bf657
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1260) 58 oddGramNodesP15) (slot (80 * 1260) 59 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `29` of panel `15`, even sector. -/
def evenOutLitP15N29 : ℕ := precomputed% 6400 0xba3265798e6925ae
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 29) (gramNodeV 40 29)) gramMomentZ
    (slot (80 * 1257) 58 evenGramNodesP15) (slot (80 * 1257) 59 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `29` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 29 / gramNodeV 40 29`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N29 : oddOut 15 29 = oddOutLitP15N29 ∧
    evenOut 15 29 = evenOutLitP15N29 := by
  have h0 := oddGramNodesP15_spec 58
  have h1 := oddGramNodesP15_spec 59
  have h2 := evenGramNodesP15_spec 58
  have h3 := evenGramNodesP15_spec 59
  rw [show ((58 : Fin 64) : ℕ) = 58 from rfl, show (58 : ℕ) % 2 = 0 from rfl,
    show (58 : ℕ) / 2 = 29 from rfl] at h0 h2
  rw [show ((59 : Fin 64) : ℕ) = 59 from rfl, show (59 : ℕ) % 2 = 1 from rfl,
    show (59 : ℕ) / 2 = 29 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `29` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N29 : slot 128 (25 * (25 + 1)) (oddOut 15 29) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 29) = 1 := by
  rw [gramOutP15N29.1, gramOutP15N29.2]
  decide +kernel

/-- The output of the kernel at node `30` of panel `15`, odd sector. -/
def oddOutLitP15N30 : ℕ := precomputed% 10816 0xaaffbd38dab9d6aa
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1260) 60 oddGramNodesP15) (slot (80 * 1260) 61 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `30` of panel `15`, even sector. -/
def evenOutLitP15N30 : ℕ := precomputed% 6400 0x01020cc034251a12
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 30) (gramNodeV 40 30)) gramMomentZ
    (slot (80 * 1257) 60 evenGramNodesP15) (slot (80 * 1257) 61 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `30` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 30 / gramNodeV 40 30`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N30 : oddOut 15 30 = oddOutLitP15N30 ∧
    evenOut 15 30 = evenOutLitP15N30 := by
  have h0 := oddGramNodesP15_spec 60
  have h1 := oddGramNodesP15_spec 61
  have h2 := evenGramNodesP15_spec 60
  have h3 := evenGramNodesP15_spec 61
  rw [show ((60 : Fin 64) : ℕ) = 60 from rfl, show (60 : ℕ) % 2 = 0 from rfl,
    show (60 : ℕ) / 2 = 30 from rfl] at h0 h2
  rw [show ((61 : Fin 64) : ℕ) = 61 from rfl, show (61 : ℕ) % 2 = 1 from rfl,
    show (61 : ℕ) / 2 = 30 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `30` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N30 : slot 128 (25 * (25 + 1)) (oddOut 15 30) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 30) = 1 := by
  rw [gramOutP15N30.1, gramOutP15N30.2]
  decide +kernel

/-- The output of the kernel at node `31` of panel `15`, odd sector. -/
def oddOutLitP15N31 : ℕ := precomputed% 10816 0x9210db9b82f0dc37
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1260) 62 oddGramNodesP15) (slot (80 * 1260) 63 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `31` of panel `15`, even sector. -/
def evenOutLitP15N31 : ℕ := precomputed% 6400 0x03514857cd0bbbb8
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 31) (gramNodeV 40 31)) gramMomentZ
    (slot (80 * 1257) 62 evenGramNodesP15) (slot (80 * 1257) 63 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `31` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 31 / gramNodeV 40 31`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N31 : oddOut 15 31 = oddOutLitP15N31 ∧
    evenOut 15 31 = evenOutLitP15N31 := by
  have h0 := oddGramNodesP15_spec 62
  have h1 := oddGramNodesP15_spec 63
  have h2 := evenGramNodesP15_spec 62
  have h3 := evenGramNodesP15_spec 63
  rw [show ((62 : Fin 64) : ℕ) = 62 from rfl, show (62 : ℕ) % 2 = 0 from rfl,
    show (62 : ℕ) / 2 = 31 from rfl] at h0 h2
  rw [show ((63 : Fin 64) : ℕ) = 63 from rfl, show (63 : ℕ) % 2 = 1 from rfl,
    show (63 : ℕ) / 2 = 31 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `31` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N31 : slot 128 (25 * (25 + 1)) (oddOut 15 31) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 31) = 1 := by
  rw [gramOutP15N31.1, gramOutP15N31.2]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B7 : ℕ := precomputed% 20800 0x2e02c0d8dc20f5fb
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 28 : ℤ) * pairsWide 650 oddOutLitP15N28)
      ((gramNodeWeight 15 29 : ℤ) * pairsWide 650 oddOutLitP15N29))
      ((gramNodeWeight 15 30 : ℤ) * pairsWide 650 oddOutLitP15N30))
      ((gramNodeWeight 15 31 : ℤ) * pairsWide 650 oddOutLitP15N31))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B7 : (oddSumLitP15B7 : ℤ) =
    (gramNodeWeight 15 28 : ℤ) * pairsWide 650 (oddOut 15 28) +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 650 (oddOut 15 29) +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 650 (oddOut 15 30) +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 650 (oddOut 15 31) + zBias 256 650 := by
  rw [gramOutP15N28.1, gramOutP15N29.1, gramOutP15N30.1, gramOutP15N31.1]
  decide +kernel

/-- The weighted pair rows of the nodes `28`, …, `31` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B7 : ℕ := precomputed% 12160 0x7e4129330d4714b7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 28 : ℤ) * pairsWide 380 evenOutLitP15N28)
      ((gramNodeWeight 15 29 : ℤ) * pairsWide 380 evenOutLitP15N29))
      ((gramNodeWeight 15 30 : ℤ) * pairsWide 380 evenOutLitP15N30))
      ((gramNodeWeight 15 31 : ℤ) * pairsWide 380 evenOutLitP15N31))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `28 ≤ i < 32`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B7 : (evenSumLitP15B7 : ℤ) =
    (gramNodeWeight 15 28 : ℤ) * pairsWide 380 (evenOut 15 28) +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 380 (evenOut 15 29) +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 380 (evenOut 15 30) +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 380 (evenOut 15 31) + zBias 256 380 := by
  rw [gramOutP15N28.2, gramOutP15N29.2, gramOutP15N30.2, gramOutP15N31.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
