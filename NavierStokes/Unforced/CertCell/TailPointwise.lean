/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.TailStatements
public import PDE.Analysis.Scalar.Inequalities

/-!
# Two inequalities between real numbers: the absorption of the tails and the pointwise test

Two estimates of the tail part reduce to inequalities between real numbers.
`Breakdown.CertCell.TailBand.pointwiseQuadraticTest` is the pointwise test: for `r > 0`, `kLow ≤ k`
and `0 ≤ a.curlGrad`, if `a` dominates `lo` with `lo.PassesTest kLow r shift` and
`AngularRelations k r x2 xc x1 xo x0` holds, then `0 ≤ a.quad x2 xc x1 xo x0`.
`Breakdown.CertCell.TailBand.tailAbsorption` is the absorption: under four inequalities between
nonnegative tails, a tail budget `b` that holds, with nonnegative floors, has remainder at least
`-(b.velCharge * lowTop)`. `NavierStokes.Unforced.CertCell.AssemblyOffModes` uses the first,
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` the second.

## Motivation

The tail part of the cell layer reduces two families of estimates to inequalities between
finitely many real numbers. This module proves the two reductions. The first absorbs the part
of a resolved mode beyond the polynomial degree of its cell. The second shows that the
quadratic form of a mode is nonnegative at a point when its coefficients pass a test. It
serves the tail part of the cell layer (question `unforced`).

## The idea

Absorption. For a resolved mode in a cell, `gradTail`, `curlTail` and `velTail` stand for the
squared norms of the parts of the gradient, of the curl and of the velocity beyond the degree
`Q`, and `hessTail`, `curlGradTail` for the corresponding tail quantities built from the
second derivative and from the gradient of the curl. In the statement they are real numbers.
The hypotheses are the gains `hessTail ≥ hessTailGain · gradTail` and
`curlGradTail ≥ curlTailGain · curlTail`, and `curlTail ≤ 2 gradTail`,
`velTail ≤ lowTop + gradTail/velTailGain`. A tail budget lists floors for the two good
coefficients and the amounts charged to the three tails. If the budget holds, that is
`gradCharge + gradPotential + gradLeak + globalLeak + velCharge/velTailGain` is at most
`hessFloor · hessTailGain`, then the remainder is at least `-velCharge · lowTop`.

Pointwise test. Let `x2, xc, x1, xo, x0 ≥ 0` be the norms of the second derivative, of the
gradient of the curl, of the gradient, of the curl and of the velocity of a mode at distance
`r` from the axis, with the angular relations for the azimuthal frequency `k`. The second
derivative pays `hess (k - 2)₊²/r²` to the gradient, the gradient of the curl pays
`curlGrad (k - 1)₊²/r²` to the curl, a negative coefficient of the curl is charged twice to
the gradient because `xo² ≤ 2 x1²`, and a shift `s ≥ 0` moves `s (k - 1)₊²/r²` from the
gradient to the velocity. The remaining form in `(x1, x0)` is nonnegative when its
discriminant condition holds. This is the test `PassesTest`.

## Main results

* **general lemma** `Breakdown.CertCell.TailBand.tailAbsorption`: the proposition `TailAbsorption`.
  For every tail budget `b`, cell box `K`, degree `Q` and real numbers `k`, `hessTail`,
  `curlGradTail`, `gradTail`, `curlTail`, `velTail`, `lowTop`: if `b.Holds K Q k`, the two
  floors and the three tails are nonnegative and the four hypotheses above hold, then
  `-(b.velCharge * lowTop) ≤ b.remainder hessTail curlGradTail gradTail curlTail velTail`.
* **general lemma** `Breakdown.CertCell.TailBand.pointwiseQuadraticTest`: the proposition
  `PointwiseQuadraticTest`. For coefficients `a` and `lo` with `a.Dominates lo` and
  `0 ≤ a.curlGrad`, numbers `kLow ≤ k`, `r > 0`, a shift with `lo.PassesTest kLow r shift`
  and numbers with `AngularRelations k r x2 xc x1 xo x0`: `0 ≤ a.quad x2 xc x1 xo x0`.

The two other declarations are private: a quadratic form `A x² + B y² - c x y` with
`A, B ≥ 0` and `c² ≤ 4 A B` is nonnegative, and `m u ≤ r v` gives `(m²/r²) u² ≤ v²`.

## Relations

`Breakdown.CertCell.TailBand.TailAbsorption` and
`Breakdown.CertCell.TailBand.PointwiseQuadraticTest` are defined in
`NavierStokes.Unforced.CertCell.TailStatements`; `Breakdown.CertCell.TailBand.TailBudget` and
`Breakdown.CertCell.TailBand.PointCoef` in `NavierStokes.Unforced.CertCell.StatementDefs`.
`tailAbsorption` is used in `NavierStokes.Unforced.CertCell.CellLayerResidualClosed`, as a
hypothesis of `Breakdown.CertCell.Assembly.tailStage_of_parts`. `pointwiseQuadraticTest` is
used in `NavierStokes.Unforced.CertCell.AssemblyOffModes`, as a hypothesis of
`Breakdown.CertCell.TailBand.offModeConditionSound_of`, and in
`NavierStokes.Unforced.CertCell.TailExteriorLinks`.

## What stays open

Nothing: both are inequalities between real numbers, proved for all values. The gains of the
tails are proved in `NavierStokes.Unforced.CertCell.AssemblyTailGain` and
`NavierStokes.Unforced.CertCell.AssemblyTopBound`, the angular relations in
`NavierStokes.Unforced.CertCell.TailAngularPlane`. That a budget holds or that coefficients
pass the test is a condition of a cell system (`Breakdown.CertCell.Assembly.TailConditions`,
`Breakdown.CertCell.TailBand.IsOffModeCondition`).
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

/-- The proposition `TailAbsorption`. For a tail budget `b` with `b.Holds K Q k`, nonnegative floors
`hessFloor`, `curlGradFloor` of `b` and nonnegative `gradTail`, `curlTail`, `velTail`, four
inequalities between the tails give `-(b.velCharge * lowTop) ≤ b.remainder hessTail curlGradTail
gradTail curlTail velTail`. The four are `curlTail ≤ 2 * gradTail`,
`hessTailGain K Q k * gradTail ≤ hessTail`, `curlTailGain K Q k * curlTail ≤ curlGradTail` and
`velTail ≤ lowTop + gradTail / velTailGain K Q`. -/
theorem tailAbsorption : TailAbsorption := by
  intro b K Q k hT cT gT oT vT lowTop hB hF hC hg ho hv hog hH hCc hvl
  unfold TailBudget.Holds TailBudget.gradCharge at hB
  unfold TailBudget.remainder
  have hW0 : 0 ≤ b.velCharge := le_max_right _ _
  have hWv : b.velAbsorb + b.velPotential + b.velLeak ≤ b.velCharge := le_max_left _ _
  have hM0 : 0 ≤ max (b.curlAbsorb - b.curlGradFloor * curlTailGain K Q k) 0 := le_max_right _ _
  have hMc : b.curlAbsorb - b.curlGradFloor * curlTailGain K Q k ≤
      max (b.curlAbsorb - b.curlGradFloor * curlTailGain K Q k) 0 := le_max_left _ _
  have h1 : b.hessFloor * (hessTailGain K Q k * gT) ≤ b.hessFloor * hT :=
    mul_le_mul_of_nonneg_left hH hF
  have h2 : b.curlGradFloor * (curlTailGain K Q k * oT) ≤ b.curlGradFloor * cT :=
    mul_le_mul_of_nonneg_left hCc hC
  have h3 : (b.curlAbsorb - b.curlGradFloor * curlTailGain K Q k) * oT ≤
      max (b.curlAbsorb - b.curlGradFloor * curlTailGain K Q k) 0 * (2 * gT) :=
    (mul_le_mul_of_nonneg_right hMc ho).trans (mul_le_mul_of_nonneg_left hog hM0)
  have h4 : (b.velAbsorb + b.velPotential + b.velLeak) * vT ≤
      b.velCharge * (lowTop + gT / velTailGain K Q) :=
    (mul_le_mul_of_nonneg_right hWv hv).trans (mul_le_mul_of_nonneg_left hvl hW0)
  have h5 := mul_le_mul_of_nonneg_right hB hg
  have h6 : b.velCharge * (lowTop + gT / velTailGain K Q) =
      b.velCharge * lowTop + b.velCharge / velTailGain K Q * gT := by ring
  rw [h6] at h4
  nlinarith [h1, h2, h3, h4, h5]

/-- The proposition `PointwiseQuadraticTest`. For coefficients `a` and `lo` with `a.Dominates lo`
and `0 ≤ a.curlGrad`, numbers `kLow ≤ k`, `r > 0`, a shift with `lo.PassesTest kLow r shift` and
numbers with `AngularRelations k r x2 xc x1 xo x0`: `0 ≤ a.quad x2 xc x1 xo x0`. -/
theorem pointwiseQuadraticTest : PointwiseQuadraticTest := by
  intro lo a kLow k r s x2 xc x1 xo x0 hr hk hcg hD hP hR
  obtain ⟨dh, dcg, dc, dg, dv, dx⟩ := hD
  obtain ⟨ph, ps, pG, pV, pX⟩ := hP
  obtain ⟨h2, hc, h1, ho, h0, hoo, r01, r12, rco⟩ := hR
  simp only [PointCoef.gradFloor, PointCoef.curlWithGain, PointCoef.velWithShift, mul_div_assoc]
    at pG pV pX
  unfold PointCoef.quad
  have m1n : 0 ≤ max (kLow - 1) 0 := le_max_right _ _
  have m2n : 0 ≤ max (kLow - 2) 0 := le_max_right _ _
  have m1k : max (kLow - 1) 0 ≤ max (k - 1) 0 := max_le_max (by linarith) le_rfl
  have m2k : max (kLow - 2) 0 ≤ max (k - 2) 0 := max_le_max (by linarith) le_rfl
  have q01 := sq_div_sq_mul_sq_le_sq hr m1n h0 ((mul_le_mul_of_nonneg_right m1k h0).trans r01)
  have q12 := sq_div_sq_mul_sq_le_sq hr m2n h1 ((mul_le_mul_of_nonneg_right m2k h1).trans r12)
  have qco := sq_div_sq_mul_sq_le_sq hr m1n ho ((mul_le_mul_of_nonneg_right m1k ho).trans rco)
  have t1n : 0 ≤ max (kLow - 1) 0 ^ 2 / r ^ 2 := by positivity
  generalize max (kLow - 1) 0 ^ 2 / r ^ 2 = t1 at q01 qco t1n pG pV pX
  generalize max (kLow - 2) 0 ^ 2 / r ^ 2 = t2 at q12 pG pV pX
  have T1 : lo.hess * t2 * x1 ^ 2 ≤ a.hess * x2 ^ 2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left q12 ph).trans
      (mul_le_mul_of_nonneg_right dh (sq_nonneg _))
  have T2 : lo.curlGrad * t1 * xo ^ 2 ≤ a.curlGrad * xc ^ 2 := by
    rcases le_or_gt 0 lo.curlGrad with hl | hl
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left qco hl).trans
        (mul_le_mul_of_nonneg_right dcg (sq_nonneg _))
    · have : lo.curlGrad * t1 * xo ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hl.le t1n) (sq_nonneg _)
      exact this.trans (mul_nonneg hcg (sq_nonneg _))
  have T3 : lo.curl * xo ^ 2 ≤ a.curl * xo ^ 2 := mul_le_mul_of_nonneg_right dc (sq_nonneg _)
  have T4 : min (lo.curl + lo.curlGrad * t1) 0 * (2 * x1 ^ 2) ≤
      (lo.curl + lo.curlGrad * t1) * xo ^ 2 :=
    (mul_le_mul_of_nonpos_left hoo (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have T5 : lo.grad * x1 ^ 2 ≤ a.grad * x1 ^ 2 := mul_le_mul_of_nonneg_right dg (sq_nonneg _)
  have T6 : lo.vel * x0 ^ 2 ≤ a.vel * x0 ^ 2 := mul_le_mul_of_nonneg_right dv (sq_nonneg _)
  have T7 : a.cross * (x1 * x0) ≤ lo.cross * (x1 * x0) :=
    mul_le_mul_of_nonneg_right dx (mul_nonneg h1 h0)
  have T8 : s * (t1 * x0 ^ 2) ≤ s * x1 ^ 2 := mul_le_mul_of_nonneg_left q01 ps
  have QF := mul_sq_add_mul_sq_sub_nonneg (x := x1) (y := x0) pG pV pX
  nlinarith [T1, T2, T3, T4, T5, T6, T7, T8, QF]

end TailBand

end CertCell

end Breakdown
