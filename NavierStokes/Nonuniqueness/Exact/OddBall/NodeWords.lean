/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeWordPrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.NodeRecords
public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallSound
import Upstream.SymLean.Numerics.RotationRowsApprox
import PDE.Analysis.Scalar.ElementaryBounds
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The words of a node of the ball rule are sound

## Motivation

The row programs of `Exact/OddPrograms/` are sound at an angle `β` if the literal of the node
holds, for every frequency `k` that they read, words within `2^-62` of `cos (kβ)` and
`sin (kβ)` (`OddPrograms.WordsSoundAt`). At a node `r = 32 u / v` of the ball rule of the raw
residual columns of the odd family of Hou, Wang and Yang (arXiv:2509.25116v3, (4.78), p. 43)
the literal is computed by the program `ballWords u v`. Are its words within `2^-62` of the
cosines and sines at `β = arctan (16 u / (11 v))`, for every `k < 1404`?

## The idea

There are three sources of error, all far below half a unit of `2^-62`, and one rounding of
at most half a unit.

* The even multiples. The rounded powers of the rotation by `2β` are within `4m` units of
  `2^-100` of `cos 2mβ`, `sin 2mβ` (the staged `rotationRowsStrict_approx`, from level 8's
  base).
* The angle itself. The two numbers of `ballBetaTrig` are within one unit of `2^-100` of
  `cos β`, `sin β` (the staged `abs_arctanTrig_sub_le`).
* The odd multiples. A product of two numbers within `e` and `1` units of `2^100 a` and
  `2^100 b`, with `|a|, |b| ≤ 1`, is within `e (2^100 + 1) + 2^100` of `2^200 a b`. The
  addition formulas have two products, so the numbers `angleSumCos`, `angleSumSin` are within
  `2 (4m (2^100 + 1) + 2^100)` of `2^202 + 2^200 cos ((2m+1)β)` and the sine alike. This is
  below `2^200`, so the natural subtraction of the program is exact.
* The rounding. An offset word of a number within `E ≤ 2^(s-1)` of its value on the grid
  `2^-(s+62)` decodes to within `2^-62` (`offsetWord_spec`): here `E = 4m ≤ 2^37` with
  `s = 38`, and `E ≤ 2^137` with `s = 138`.

The four words of an `m` fit `64` bits, so the slot `4m + j` of the literal is the word `j` of
the block `m`, and `betaWord 351 lit i k 1` is the slot `2k + i` for `k < 1404`.

## Main results

* `abs_slot_rotationRowsStrict_ballNodeCos_sub_le` (scope: all nodes `v > 0`, all numbers `n`
  of entries with `20 n ≤ 2^100`, all `m < n`): both rotation rows of a ball node at the
  precision `100`. Level 8's `abs_slot_ballModeRows_sub_le` is the cosine row at `n = 301`
  (an `example` proves the link), and `abs_slot_ballWordRows_sub_le` is the case `n = 702`.
* `abs_ballBetaTrig_sub_le` (all nodes `v > 0`): the two numbers of the angle.
* `abs_angleSum_sub_le` (all natural numbers and angles with the stated distances): the two
  numbers of a sum of two angles.
* `ballWordBlock_spec`, `slot_ballWords`, `abs_slot_ballWords_sub_le` (all nodes `v > 0`, all
  `m < 702`, all `k < 1404`): the words of a block and of a frequency.
* `abs_betaModesOf_ballWords_sub_le` (all nodes `v > 0`, both kinds, all `k < 1404`): the
  stored modes of the literal `ballWords u v`, read with the mesh parameter `351` at the node
  index `1`, are within `2^-62` of the exact modes at `ballBeta u v`.
* `wordsSoundAt_ballWords` (all nodes `v > 0`, all `1 ≤ F ≤ 1403`): the hypothesis
  `WordsSoundAt` of the row programs, with the tolerance `1`.

No statement asks `u > 0`: at `u = 0` the angle is `0`.

## Relations

`ballWords`, `ballWordBlock`, `ballWordRows`, `ballBetaTrig`, `angleSumCos`, `angleSumSin`
(`NodeWordPrograms.lean`). Level 8: `FiniteRank.abs_ballNodeCos_sub_le`,
`abs_ballNodeSin_sub_le`, `ballNodeBeta` (`Profile/FiniteRank/IntermediateBallSound.lean`),
`Determinant.ballBeta` (`Determinant/OddBallRowsSpec.lean`), which is the same angle.
SymLean: `slot_slot_mul`, `slot_packed_eq` (`CAS/Numerics/PackedSlots.lean`), and the staged
`rotationRowsStrict_approx` (`Upstream/SymLean/Numerics/RotationRowsApprox.lean`),
`abs_arctanTrig_sub_le` (`Upstream/SymLean/Numerics/ArctanRotation.lean`), `offsetWord_spec`,
`slot_wordQuad` (`Upstream/SymLean/Numerics/OffsetWords.lean`). PDEAtlas:
`PDE.Analysis.abs_mul_sub_mul_le_of_le` (`PDE/Analysis/Scalar/ElementaryBounds.lean`).
`OddFields.abs_slot_rotationRowsStrict_sub_le` (`Exact/OddFields/BallStageCoefs.lean`) is the
statement of the rotation rows at the precision `70`, for the base `oddBallCos`, `oddBallSin`.
`OddPrograms.wordsSoundAt_of_forall_le` (`Exact/OddPrograms/NodeRecords.lean`) takes
`abs_betaModesOf_ballWords_sub_le` as its hypothesis.

## What stays open

The literal has the frequencies `k < 1404`; the statement for another number of frequencies
is not written. The bound is one unit of `2^-62`, the tolerance of the stored tables; the
errors before the rounding are at most `2^-25` units. The kernel computes the literal of a
node in about `0.3` s.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open CAS.Numerics
open PDE.Analysis (abs_mul_sub_mul_le_of_le)
open PDE.Analysis.TrigPoly2 (trigModes)
open NavierStokes.SpectralProfile (betaWord betaModesOf)
open NavierStokes.Nonuniqueness.FiniteRank (ballNodeDen ballNodeCos ballNodeSin ballNodeBeta
  abs_ballNodeCos_sub_le abs_ballNodeSin_sub_le abs_slot_ballModeRows_sub_le)
open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.OddPrograms (WordsSoundAt wordsSoundAt_of_forall_le)

variable {u v : ℕ}

/-! ### The rotation rows of the even multiples -/

/-- **Both rotation rows of a ball node at the precision `100`.** For all nodes with `v > 0`,
every number `n` of entries with `20 n ≤ 2^100` and every `m < n`: in the rows of the rounded
rotation from level 8's base `ballNodeCos u v`, `ballNodeSin u v`, the slot `m` of the cosine
row is within `4m` of `2^102 + 2^100 cos (m · 2β)` and the slot `m` of the sine row within
`4m` of `2^102 + 2^100 sin (m · 2β)`, `β = ballBeta u v`. The case of the staged
`rotationRowsStrict_approx` for this base, which is within one unit of
`2^102 + 2^100 (cos 2β, sin 2β)` by level 8. -/
theorem abs_slot_rotationRowsStrict_ballNodeCos_sub_le (hv : 0 < v) {n m : ℕ}
    (hn : 20 * n ≤ 2 ^ 100) (hm : m < n) :
    |(slot 104 m
          (rotationRowsStrict 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) 104 n).1 : ℝ) -
        2 ^ 102 - 2 ^ 100 * Real.cos (m * (2 * ballBeta u v))| ≤ 4 * (m : ℝ) ∧
      |(slot 104 m
          (rotationRowsStrict 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) 104 n).2 : ℝ) -
        2 ^ 102 - 2 ^ 100 * Real.sin (m * (2 * ballBeta u v))| ≤ 4 * (m : ℝ) := by
  have hβ : ballNodeBeta u v = ballBeta u v := rfl
  have e102 : ((2 ^ 102 : ℕ) : ℝ) = 2 ^ 102 := by norm_num
  have h1 : |(ballNodeCos u v : ℝ) - ((2 ^ 102 : ℕ) : ℝ) -
      2 ^ 100 * Real.cos (2 * ballBeta u v)| ≤ 1 := by
    rw [e102, ← hβ]
    exact abs_ballNodeCos_sub_le hv
  have h2 : |(ballNodeSin u v : ℝ) - ((2 ^ 102 : ℕ) : ℝ) -
      2 ^ 100 * Real.sin (2 * ballBeta u v)| ≤ 1 := by
    rw [e102, ← hβ]
    exact abs_ballNodeSin_sub_le hv
  have h := rotationRowsStrict_approx (p := 100) (b := 2 ^ 102) (w := 104) rfl h1 h2
    (by norm_num) hn hm
  rw [e102] at h
  exact h

/-- Level 8's statement for its cosine row of `301` entries is the first part of
`abs_slot_rotationRowsStrict_ballNodeCos_sub_le` at `n = 301`. -/
example : type_of% @abs_slot_ballModeRows_sub_le := by
  intro u v hv m hm
  have h := (abs_slot_rotationRowsStrict_ballNodeCos_sub_le (u := u) hv (n := 301)
    (by norm_num) (show m < 301 by omega)).1
  have e : (m : ℝ) * (2 * ballBeta u v) = 2 * m * ballNodeBeta u v := by
    rw [show ballNodeBeta u v = ballBeta u v from rfl]
    ring
  rw [e] at h
  exact h

/-- **The rotation rows of the literal.** For all nodes with `v > 0` and every `m < 702`: the
slots `m` of the two rows of `ballWordRows u v` are within `4m` of `2^102 + 2^100 cos (m · 2β)`
and `2^102 + 2^100 sin (m · 2β)`, `β = ballBeta u v`. The case `n = 702` of
`abs_slot_rotationRowsStrict_ballNodeCos_sub_le`. -/
theorem abs_slot_ballWordRows_sub_le (hv : 0 < v) {m : ℕ} (hm : m < 702) :
    |(slot 104 m (ballWordRows u v).1 : ℝ) - 2 ^ 102 -
        2 ^ 100 * Real.cos (m * (2 * ballBeta u v))| ≤ 4 * (m : ℝ) ∧
      |(slot 104 m (ballWordRows u v).2 : ℝ) - 2 ^ 102 -
        2 ^ 100 * Real.sin (m * (2 * ballBeta u v))| ≤ 4 * (m : ℝ) :=
  abs_slot_rotationRowsStrict_ballNodeCos_sub_le hv (n := 702) (by norm_num) hm

/-! ### The angle itself -/

/-- **The cosine and the sine of the angle of a node.** For all nodes with `v > 0`: the two
numbers of `ballBetaTrig u v` are within `1` of `2^100 cos β` and `2^100 sin β`,
`β = ballBeta u v`. By the staged `abs_arctanTrig_sub_le` for the fraction `16 u / (11 v)`,
whose square root is Mathlib's `Nat.sqrt` of `4^102 (121 v² + 256 u²)`. -/
theorem abs_ballBetaTrig_sub_le (hv : 0 < v) :
    |((ballBetaTrig u v).1 : ℝ) - 2 ^ 100 * Real.cos (ballBeta u v)| ≤ 1 ∧
      |((ballBetaTrig u v).2 : ℝ) - 2 ^ 100 * Real.sin (ballBeta u v)| ≤ 1 := by
  have hb : 0 < 11 * v := Nat.mul_pos (by norm_num) hv
  have hN : Nat.mul (4 ^ 102) (ballNodeDen u v) =
      4 ^ (100 + 2) * (Nat.mul 16 u ^ 2 + Nat.mul 11 v ^ 2) := by
    simp only [ballNodeDen, Nat.add_eq, Nat.mul_eq]
    ring
  have hβ : Real.arctan (((Nat.mul 16 u : ℕ) : ℝ) / ((Nat.mul 11 v : ℕ) : ℝ)) =
      ballBeta u v := by
    have e : ((Nat.mul 16 u : ℕ) : ℝ) / ((Nat.mul 11 v : ℕ) : ℝ) =
        16 * (u : ℝ) / (11 * (v : ℝ)) := by
      rw [Nat.mul_eq, Nat.mul_eq]
      push_cast
      ring
    rw [e]
    rfl
  have h := abs_arctanTrig_sub_le (p := 100) (a := Nat.mul 16 u) (b := Nat.mul 11 v)
    (r := Nat.sqrt (Nat.mul (4 ^ 102) (ballNodeDen u v))) hb ((Nat.sqrt_le' _).trans_eq hN)
    (hN.symm.trans_lt (Nat.lt_succ_sqrt' _))
  rw [hβ] at h
  exact h

/-! ### The odd multiples: the addition formulas in fixed point -/

/-- The cast of a biased difference. If the natural numbers `P`, `Q` have the real difference
`z`, and `z` is within `E ≤ 2^200` of `2^200 t` with `|t| ≤ 1`, then the natural subtraction
`2^202 + P - Q` is exact, and the result is within `E` of `2^202 + 2^200 t`. -/
private theorem abs_biased_sub_le {P Q : ℕ} {z t E : ℝ} (hz : (P : ℝ) - Q = z) (ht : |t| ≤ 1)
    (hE : E ≤ 2 ^ 200) (h : |z - 2 ^ 200 * t| ≤ E) :
    |((2 ^ 202 + P - Q : ℕ) : ℝ) - 2 ^ 202 - 2 ^ 200 * t| ≤ E := by
  obtain ⟨h1, -⟩ := abs_le.mp h
  obtain ⟨t1, -⟩ := abs_le.mp ht
  have hle : Q ≤ 2 ^ 202 + P := by
    have hr : (Q : ℝ) ≤ 2 ^ 202 + P := by linarith
    exact_mod_cast hr
  have e : ((2 ^ 202 + P - Q : ℕ) : ℝ) - 2 ^ 202 - 2 ^ 200 * t = z - 2 ^ 200 * t := by
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← hz]
    ring
  rw [e]
  exact h

/-- **The cosine and the sine of a sum of two angles in fixed point.** Let the natural numbers
`X`, `Y` be within `e ≤ 2^90` of `2^102 + 2^100 cos φ` and `2^102 + 2^100 sin φ`, and `c`, `s`
within `1` of `2^100 cos ψ` and `2^100 sin ψ`. Then `angleSumCos c s X Y` is within
`2 (e (2^100 + 1) + 2^100)` of `2^202 + 2^200 cos (φ + ψ)`, and `angleSumSin c s X Y` within
the same distance of `2^202 + 2^200 sin (φ + ψ)`. Each of the four products of the addition
formulas is within `e (2^100 + 1) + 2^100` of the product of the exact factors
(`PDE.Analysis.abs_mul_sub_mul_le_of_le`). For all such numbers and angles. -/
theorem abs_angleSum_sub_le {c s X Y : ℕ} {φ ψ e : ℝ} (he : e ≤ 2 ^ 90)
    (hX : |(X : ℝ) - 2 ^ 102 - 2 ^ 100 * Real.cos φ| ≤ e)
    (hY : |(Y : ℝ) - 2 ^ 102 - 2 ^ 100 * Real.sin φ| ≤ e)
    (hc : |(c : ℝ) - 2 ^ 100 * Real.cos ψ| ≤ 1) (hs : |(s : ℝ) - 2 ^ 100 * Real.sin ψ| ≤ 1) :
    |(angleSumCos c s X Y : ℝ) - 2 ^ 202 - 2 ^ 200 * Real.cos (φ + ψ)| ≤
        2 * (e * (2 ^ 100 + 1) + 2 ^ 100) ∧
      |(angleSumSin c s X Y : ℝ) - 2 ^ 202 - 2 ^ 200 * Real.sin (φ + ψ)| ≤
        2 * (e * (2 ^ 100 + 1) + 2 ^ 100) := by
  have hP : (0 : ℝ) ≤ 2 ^ 100 := by positivity
  have key : ∀ t : ℝ, |t| ≤ 1 → |(2 : ℝ) ^ 100 * t| ≤ 2 ^ 100 := fun t ht ↦ by
    rw [abs_mul, abs_of_nonneg hP]
    exact mul_le_of_le_one_right hP ht
  have hcφ := key _ (Real.abs_cos_le_one φ)
  have hsφ := key _ (Real.abs_sin_le_one φ)
  have hcψ := key _ (Real.abs_cos_le_one ψ)
  have hsψ := key _ (Real.abs_sin_le_one ψ)
  have hcB : |(c : ℝ)| ≤ 2 ^ 100 + 1 := by
    have h := abs_add_le ((c : ℝ) - 2 ^ 100 * Real.cos ψ) (2 ^ 100 * Real.cos ψ)
    rw [sub_add_cancel] at h
    linarith
  have hsB : |(s : ℝ)| ≤ 2 ^ 100 + 1 := by
    have h := abs_add_le ((s : ℝ) - 2 ^ 100 * Real.sin ψ) (2 ^ 100 * Real.sin ψ)
    rw [sub_add_cancel] at h
    linarith
  have h1 := abs_mul_sub_mul_le_of_le hX hc hcφ hcB
  have h2 := abs_mul_sub_mul_le_of_le hY hs hsφ hsB
  have h3 := abs_mul_sub_mul_le_of_le hX hs hcφ hsB
  have h4 := abs_mul_sub_mul_le_of_le hY hc hsφ hcB
  have hB : 2 * (e * (2 ^ 100 + 1) + 2 ^ 100) ≤ (2 : ℝ) ^ 200 := by linarith
  constructor
  · have hz : ((X * c + 2 ^ 102 * s : ℕ) : ℝ) - ((2 ^ 102 * c + Y * s : ℕ) : ℝ) =
        ((X : ℝ) - 2 ^ 102) * c - ((Y : ℝ) - 2 ^ 102) * s := by
      push_cast
      ring
    have hd : |((X : ℝ) - 2 ^ 102) * c - ((Y : ℝ) - 2 ^ 102) * s -
        2 ^ 200 * Real.cos (φ + ψ)| ≤ 2 * (e * (2 ^ 100 + 1) + 2 ^ 100) := by
      have e1 : ((X : ℝ) - 2 ^ 102) * c - ((Y : ℝ) - 2 ^ 102) * s -
          2 ^ 200 * Real.cos (φ + ψ) =
          (((X : ℝ) - 2 ^ 102) * c - 2 ^ 100 * Real.cos φ * (2 ^ 100 * Real.cos ψ)) -
            (((Y : ℝ) - 2 ^ 102) * s - 2 ^ 100 * Real.sin φ * (2 ^ 100 * Real.sin ψ)) := by
        rw [Real.cos_add]
        ring
      rw [e1]
      exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hdef : angleSumCos c s X Y =
        2 ^ 202 + (X * c + 2 ^ 102 * s) - (2 ^ 102 * c + Y * s) := by
      simp only [angleSumCos, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    rw [hdef]
    exact abs_biased_sub_le hz (Real.abs_cos_le_one _) hB hd
  · have hz : ((X * s + Y * c : ℕ) : ℝ) - ((2 ^ 102 * s + 2 ^ 102 * c : ℕ) : ℝ) =
        ((X : ℝ) - 2 ^ 102) * s + ((Y : ℝ) - 2 ^ 102) * c := by
      push_cast
      ring
    have hd : |((X : ℝ) - 2 ^ 102) * s + ((Y : ℝ) - 2 ^ 102) * c -
        2 ^ 200 * Real.sin (φ + ψ)| ≤ 2 * (e * (2 ^ 100 + 1) + 2 ^ 100) := by
      have e1 : ((X : ℝ) - 2 ^ 102) * s + ((Y : ℝ) - 2 ^ 102) * c -
          2 ^ 200 * Real.sin (φ + ψ) =
          (((X : ℝ) - 2 ^ 102) * s - 2 ^ 100 * Real.cos φ * (2 ^ 100 * Real.sin ψ)) +
            (((Y : ℝ) - 2 ^ 102) * c - 2 ^ 100 * Real.sin φ * (2 ^ 100 * Real.cos ψ)) := by
        rw [Real.sin_add]
        ring
      rw [e1]
      exact ((abs_add_le _ _).trans (add_le_add h3 h4)).trans_eq (by ring)
    have hdef : angleSumSin c s X Y =
        2 ^ 202 + (X * s + Y * c) - (2 ^ 102 * s + 2 ^ 102 * c) := by
      simp only [angleSumSin, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    rw [hdef]
    exact abs_biased_sub_le hz (Real.abs_sin_le_one _) hB hd

/-! ### The words of a block and of the literal -/

/-- **The four words of a block.** For all nodes with `v > 0` and every `m < 702`: the block
`ballWordBlock u v m` is below `2^256`, and its slots `0`, `1`, `2`, `3` of width `64`,
decoded as `(W - 2^63) / 2^62`, are within `2^-62` of `cos (m · 2β)`, `sin (m · 2β)`,
`cos (m · 2β + β)` and `sin (m · 2β + β)`, `β = ballBeta u v`. -/
theorem ballWordBlock_spec (hv : 0 < v) {m : ℕ} (hm : m < 702) :
    ballWordBlock u v m < 2 ^ 256 ∧
      |((slot 64 0 (ballWordBlock u v m) : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.cos (m * (2 * ballBeta u v))| ≤ 1 / 2 ^ 62 ∧
      |((slot 64 1 (ballWordBlock u v m) : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.sin (m * (2 * ballBeta u v))| ≤ 1 / 2 ^ 62 ∧
      |((slot 64 2 (ballWordBlock u v m) : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.cos (m * (2 * ballBeta u v) + ballBeta u v)| ≤ 1 / 2 ^ 62 ∧
      |((slot 64 3 (ballWordBlock u v m) : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.sin (m * (2 * ballBeta u v) + ballBeta u v)| ≤ 1 / 2 ^ 62 := by
  obtain ⟨hX, hY⟩ := abs_slot_ballWordRows_sub_le (u := u) hv hm
  obtain ⟨hC, hS⟩ := abs_ballBetaTrig_sub_le (u := u) hv
  have hmR : (m : ℝ) < 702 := by exact_mod_cast hm
  have he : 4 * (m : ℝ) ≤ 2 ^ 90 := by linarith [show (2808 : ℝ) ≤ 2 ^ 90 by norm_num]
  have h37 : 4 * (m : ℝ) ≤ 2 ^ 37 := by linarith [show (2808 : ℝ) ≤ 2 ^ 37 by norm_num]
  have h137 : 2 * (4 * (m : ℝ) * (2 ^ 100 + 1) + 2 ^ 100) ≤ 2 ^ 137 := by linarith
  obtain ⟨hNc, hNs⟩ := abs_angleSum_sub_le he hX hY hC hS
  obtain ⟨l0, e0⟩ := offsetWord_spec (s := 38) (by norm_num) (Real.abs_cos_le_one _) h37 hX
  obtain ⟨l1, e1⟩ := offsetWord_spec (s := 38) (by norm_num) (Real.abs_sin_le_one _) h37 hY
  obtain ⟨l2, e2⟩ :=
    offsetWord_spec (s := 138) (by norm_num) (Real.abs_cos_le_one _) h137 hNc
  obtain ⟨l3, e3⟩ :=
    offsetWord_spec (s := 138) (by norm_num) (Real.abs_sin_le_one _) h137 hNs
  obtain ⟨r0, r1, r2, r3, rlt⟩ := slot_wordQuad l0 l1 l2 l3
  rw [ballWordBlock, r0, r1, r2, r3]
  exact ⟨rlt, e0, e1, e2, e3⟩

/-- **A word of the literal is a word of its block.** For all nodes with `v > 0`, every
`m < 702` and every `j < 4`: the slot `4m + j` of width `64` of `ballWords u v` is the slot
`j` of the block `ballWordBlock u v m`. -/
theorem slot_ballWords (hv : 0 < v) {m : ℕ} (hm : m < 702) {j : ℕ} (hj : j < 4) :
    slot 64 (4 * m + j) (ballWords u v) = slot 64 j (ballWordBlock u v m) := by
  have hlt : ∀ k < 702, ballWordBlock u v k < 2 ^ 256 := fun k hk ↦
    (ballWordBlock_spec hv hk).1
  have h : slot 64 (4 * m + j) (ballWords u v) = slot 64 j (slot 256 m (ballWords u v)) :=
    (slot_slot_mul (w := 64) (q := 4) hj (ballWords u v)).symm
  rw [h, ballWords, slot_packed_eq hlt, ite_eq_left hm]

/-- **The two words of a frequency.** For all nodes with `v > 0` and every `k < 1404`: the
slots `2k` and `2k + 1` of width `64` of `ballWords u v`, decoded as `(W - 2^63) / 2^62`, are
within `2^-62` of `cos (kβ)` and `sin (kβ)`, `β = ballBeta u v`. -/
theorem abs_slot_ballWords_sub_le (hv : 0 < v) {k : ℕ} (hk : k < 1404) :
    |((slot 64 (2 * k) (ballWords u v) : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.cos (k * ballBeta u v)| ≤ 1 / 2 ^ 62 ∧
      |((slot 64 (2 * k + 1) (ballWords u v) : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.sin (k * ballBeta u v)| ≤ 1 / 2 ^ 62 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hm : m < 702 := by omega
    obtain ⟨-, c0, s0, -, -⟩ := ballWordBlock_spec (u := u) hv hm
    have i0 : slot 64 (2 * (2 * m)) (ballWords u v) = slot 64 0 (ballWordBlock u v m) := by
      rw [show 2 * (2 * m) = 4 * m + 0 by omega]
      exact slot_ballWords hv hm (j := 0) (by norm_num)
    have i1 : slot 64 (2 * (2 * m) + 1) (ballWords u v) = slot 64 1 (ballWordBlock u v m) := by
      rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega]
      exact slot_ballWords hv hm (j := 1) (by norm_num)
    have hφ : ((2 * m : ℕ) : ℝ) * ballBeta u v = (m : ℝ) * (2 * ballBeta u v) := by
      push_cast
      ring
    rw [i0, i1, hφ]
    exact ⟨c0, s0⟩
  · have hm : m < 702 := by omega
    obtain ⟨-, -, -, c1, s1⟩ := ballWordBlock_spec (u := u) hv hm
    have i0 : slot 64 (2 * (2 * m + 1)) (ballWords u v) = slot 64 2 (ballWordBlock u v m) := by
      rw [show 2 * (2 * m + 1) = 4 * m + 2 by omega]
      exact slot_ballWords hv hm (j := 2) (by norm_num)
    have i1 : slot 64 (2 * (2 * m + 1) + 1) (ballWords u v) =
        slot 64 3 (ballWordBlock u v m) := by
      rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega]
      exact slot_ballWords hv hm (j := 3) (by norm_num)
    have hφ : ((2 * m + 1 : ℕ) : ℝ) * ballBeta u v =
        (m : ℝ) * (2 * ballBeta u v) + ballBeta u v := by
      push_cast
      ring
    rw [i0, i1, hφ]
    exact ⟨c1, s1⟩

/-! ### The stored modes of the literal -/

/-- **The stored modes of the literal of a ball node are within `2^-62` of the exact modes.**
For all nodes with `v > 0`, both kinds `i` (cosine, sine) and every frequency `k < 1404`: the
mode that `betaModesOf` reads from `ballWords u v` with the mesh parameter `351` at the node
index `1` is within `2^-62` of `trigModes (ballBeta u v) i k`, the cosine or the sine of `kβ`
at `β = arctan (16 u / (11 v))`. The index `k · 1 mod 1404` is `k`, so the word read is the
slot `2k + i` of the literal. -/
theorem abs_betaModesOf_ballWords_sub_le (hv : 0 < v) (i : Fin 2) {k : ℕ} (hk : k < 1404) :
    |betaModesOf 351 (ballWords u v) 1 i k - trigModes (ballBeta u v) i k| ≤ 1 / 2 ^ 62 := by
  have hidx : k * 1 % (4 * 351) = k := by omega
  obtain ⟨hc, hs⟩ := abs_slot_ballWords_sub_le (u := u) hv hk
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  have key : ∀ i : Fin 2,
      |betaModesOf 351 (ballWords u v) 1 i k - trigModes (ballBeta u v) i k| ≤ 1 / 2 ^ 62 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change |((betaWord 351 (ballWords u v) ((0 : Fin 2) : ℕ) k 1 : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.cos ((k : ℝ) * ballBeta u v)| ≤ 1 / 2 ^ 62
      rw [betaWord, hidx, h0, Nat.add_zero]
      exact hc
    · change |((betaWord 351 (ballWords u v) ((1 : Fin 2) : ℕ) k 1 : ℝ) - 2 ^ 63) / 2 ^ 62 -
        Real.sin ((k : ℝ) * ballBeta u v)| ≤ 1 / 2 ^ 62
      rw [betaWord, hidx, h1]
      exact hs
  exact key i

/-- **The words of a ball node are sound at its angle**, the hypothesis of the row programs:
for all nodes with `v > 0` and every frequency bound `1 ≤ F ≤ 1403`,
`WordsSoundAt 351 (ballWords u v) 1 (ballBeta u v) F 1`. By
`OddPrograms.wordsSoundAt_of_forall_le`. -/
theorem wordsSoundAt_ballWords (hv : 0 < v) {F : ℕ} (hF1 : 1 ≤ F) (hF : F ≤ 1403) :
    WordsSoundAt 351 (ballWords u v) 1 (ballBeta u v) F 1 :=
  wordsSoundAt_of_forall_le hF1 fun i k hk ↦
    abs_betaModesOf_ballWords_sub_le hv i (show k < 1404 by omega)

end NavierStokes.Nonuniqueness.Exact.OddBall
