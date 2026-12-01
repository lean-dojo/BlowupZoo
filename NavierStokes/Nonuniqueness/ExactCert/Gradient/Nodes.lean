/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Checks
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords1410
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Fields
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly
public import Upstream.SymLean.Numerics.PackedWordEntry

/-!
# What a passing node test says about the gradient of a November even inverse field

## Motivation

The kernel runs the test `rowCheck j σ a` on integers. What does a passing test say about the
gradient of the field `Φ_j` of the authors' file?

## The idea

At each of the 613 nodes `θ = b π / 1224` of the row `β = a π / 2820`, the sum of the squares of
the nine entries of the gradient of `Φ_j`, in the spherical frame, is at most the square of
`nodeBound σ = (σ + 3 Δ) / (2^60 · 8 · 22)`. Here `2^60 · 8 · 22` is the unit of the node
program, and `Δ` bounds the error of one entry of the integer node matrix: the rounding of the
two contractions, of the trigonometric words and of the angular rows. `Δ` is about `6·10⁹` of
these units, and `σ` is about `10¹⁹`.

This is level 8's soundness theorem for the node program, which holds for every field of the
layout whose data rows are certified. The certificate of (4.85) has checked the data rows of
the 18 November fields against the stored words, so the theorem applies to them. The table of
mesh `1410` enters through one more fact: its words are within one unit of `2^62 cos` and
`2^62 sin`.

## Main results

All for one example, the 18 even inverse fields of the November data.

* `etaQ`, `vbQ`, `nodeBound`: the error constants and the bound at a node, as rationals.
* `nodeBound_sq`: the square of the bound at a node is level 8's `gradientVertexBoundQ`.
* `sum_sq_gradientTrig_le_of_rowCheck`: a passing test of the row `a` bounds the sum of the
  nine squared gradient tables of `Φ_j` at every node of the row by `nodeBound σ ^ 2`.

## Relations

The general theorem is `FiniteRank.sum_sq_gradientTrig_le_of_gradientTraceNodesCheck`
(`Profile/FiniteRank/GradientTraceChecks.lean`), with one field. Its inputs are
`Interaction.fieldRows` and `Interaction.coeffSum` (`ExactCert/Interaction/Fields.lean`),
level 8's `FiniteRank.EvenSup.evenAngularRowsSoundWide`, `EvenOp.angularT_le`,
`EvenOp.angularErr_le`, and `Residual.wordsSound_trigTableLiteral1410`
(`Exact/InverseResidual/MeshWords1410.lean`): the words of the table of mesh `1410` are sound,
in the form that the node program of level 8 asks for. Level 8 uses the same theorem
for its 19 combined fields (`FiniteRank.EvenGrad.sum_sq_le_of_traceRowCheck`). The constants
`etaQ` and `vbQ` are those of level 8's `EvenOp.etaQ` and `EvenOp.vbQ` with the coefficient
sum `Interaction.coeffBound / 2^103` of the November fields in the place of
`EvenOp.coeffBound / 2^36`; level 8 has no definition with the sum as a parameter, and it is
not changed here. `Sound.lean` passes from the nodes to all points.

## What stays open

Nothing here: the tests themselves are in the modules `Rows‹jj›x‹kk›.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Gradient

open Finset CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenSup
open NavierStokes.SpectralProfile (trigTableLiteral612)

/-- The error of a factor value of a November even inverse field in units of `2^-60`, plus one:
level 8's bound with the coefficient sum `Interaction.coeffBound / 2^103`. -/
def etaQ : ℚ := 2 ^ 60 * (8 * ((Interaction.coeffBound : ℚ) / 2 ^ 103) *
  (1 / 2 ^ 62 * 45150 + (1 + 1 / 2 ^ 62) * (1 / 2 ^ 46))) + 1

/-- The bound of the factor value of index `8` of a November even inverse field
(`gradientFactorValue … 8` of the level 8 theorem). -/
def vbQ : ℚ := 8 * ((Interaction.coeffBound : ℚ) / 2 ^ 103) * 45150

/-- **The bound at a tested node.** If the node test with target `σ` passes, the Frobenius norm
of the gradient at the node is at most `(σ + 3 (3 etaQ + 1 + vbQ / 4)) / (2^60 · 8 · 22)`. -/
def nodeBound (σ : ℕ) : ℚ := (σ + 3 * (3 * etaQ + 1 + vbQ / 4)) / (2 ^ 60 * (8 * 22))

/-- The square of the bound at a node is level 8's vertex bound `gradientVertexBoundQ` with the
constants of this module and the scale `22`. -/
theorem nodeBound_sq (σ : ℕ) : nodeBound σ ^ 2 = gradientVertexBoundQ σ etaQ vbQ 22 := rfl

/-- The first contraction of the node program fits its slots of 186 bits, for numerators below
`2^103`. -/
theorem fit₁ :
    2 * (∑ m ∈ range (300 + 1), gradientRho m) * Interaction.dataBound < 2 ^ 186 := by
  rw [sum_range_gradientRho]
  norm_num [Interaction.dataBound]

set_option exponentiation.threshold 700 in
-- the bound compares numbers of 300 bits
/-- The second contraction of the node program fits its slots of 300 bits. -/
theorem fit₂ : 2 * 150 * ((∑ m ∈ range (300 + 1), gradientRho m) * Interaction.dataBound) *
    2 ^ 99 < 2 ^ 300 := by
  rw [sum_range_gradientRho]
  norm_num [Interaction.dataBound]

set_option exponentiation.threshold 700 in
-- the side conditions of the node program compare numbers of 300 bits
/-- **A passing node test bounds the gradient at the nodes of its row.** For the even inverse
field `Φ_j` of the November data, if `rowCheck j σ a` passes with `a ≤ 1410`, then at every node
`θ = b π / 1224`, `b ≤ 612`, of the row `β = a π / 2820` the sum of the nine squared gradient
tables of `Φ_j` is at most `nodeBound σ ^ 2`. -/
theorem sum_sq_gradientTrig_le_of_rowCheck (j : Fin 18) {σ a : ℕ} (ha : a ≤ 1410)
    (h : rowCheck j σ a = true) {b : ℕ} (hb : b ≤ 612) :
    ∑ p : Fin 3, ∑ r : Fin 3, ((November.rawInverseEven j).gradientTrig p r).eval
      ((a : ℝ) * Real.pi / (2 * 1410)) ((b : ℝ) * Real.pi / (2 * 612)) ^ 2 ≤
        ((nodeBound σ : ℚ) : ℝ) ^ 2 := by
  have hq := sum_sq_gradientTrig_le_of_gradientTraceNodesCheck
    (fun _ ↦ November.rawInverseEven j) (sc := 22) (by norm_num)
    (fun _ ↦ November.rawInverseEven_scale j) (nf := 1) fit₁ fit₂
    (rad := fun _ ↦ Interaction.rad j) (pol := fun _ ↦ Interaction.pol j)
    (sw := fun _ ↦ Interaction.sw j) (fun _ _ ↦ Interaction.fieldRows j)
    (fun _ _ ↦ Interaction.coeffSum j) evenAngularRowsSoundWide (Tm := 45150)
    (em := 1 / 2 ^ 46) (by norm_num) (by norm_num) (fun κ hκ ↦ EvenOp.angularT_le hκ)
    (fun κ hκ ↦ EvenOp.angularErr_le hκ) (by norm_num) (by norm_num)
    Residual.wordsSound_trigTableLiteral1410
    NavierStokes.Nonuniqueness.FiniteRank.wordsSound_trigTableLiteral612 (by norm_num)
    (by rw [show 300 = 299 + 1 from rfl, slotBias_succ]; norm_num)
    (by norm_num [Interaction.coeffBound]) ha h (i := b) (by omega) (by omega)
  have h3 : √(9 * ((1 : ℕ) : ℝ)) = 3 := by
    rw [Nat.cast_one, mul_one, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : ((nodeBound σ : ℚ) : ℝ) = (σ + 3 * (3 * (2 ^ 60 *
      gradientFactorError 103 Interaction.coeffBound 45150 (1 / 2 ^ 46) + 1) + 1 +
        8 * ((Interaction.coeffBound : ℝ) / 2 ^ 103) * 45150 / 4)) / (2 ^ 60 * (8 * 22)) := by
    simp only [nodeBound, etaQ, vbQ, gradientFactorError]
    push_cast
    ring
  rw [sum_range_one, h3, one_mul] at hq
  rw [e]
  push_cast at hq
  exact hq

end NavierStokes.Nonuniqueness.Exact.Gradient
