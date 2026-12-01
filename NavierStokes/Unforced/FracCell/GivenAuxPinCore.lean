/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCell.GivenProfileDefs
public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.FracCell.GivenAuxPinSmooth

/-!
# A compactly supported field given by chart data: smooth, compact support, Lipschitz gradient

## Motivation

The pin potentials are fields `fieldOf P D β` whose splines vanish beyond a break `tb < 1`. The
proofs about pins need three facts in one statement: the field is `C¹`, it has compact support,
and its derivative is Lipschitz on `ℝ³`. This module adds the compact support to the two other
facts. It serves the step from a cell system to the certificate in the analogue with fractional
dissipation (question `unforced`).

## The idea

The chart variable `t = |y| / (|y| + L0)` is at least `tb` exactly when `|y|` is at least
`L0 tb / (1 - tb)`. Beyond the break all splines of the data vanish, so the reduced field and
the field vanish there, and the support lies in a closed ball. The private lemmas prove this
vanishing from the position of the break in the sorted mesh. Smoothness and the Lipschitz
gradient come from the imported module.

## Main results

* **all** `Breakdown.CellCert.GivenFields.compactField_regular`: for valid chart parameters and
  `IsCompactFieldData P e tb D`, the field `fieldOf P D β` is `C¹`, has compact support, and
  its derivative is Lipschitz on `ℝ³`.

The 6 private lemmas treat the cell index of a point beyond the break and the vanishing of the
splines, of the reduced field and of the field there.

## Relations

The module uses `Breakdown.CellCert.GivenFields.compactField_smooth` of
`NavierStokes.Unforced.FracCell.GivenAuxPinSmooth`. Its result is used by
`NavierStokes.Unforced.FracCell.GivenAuxPin`.

## What stays open

Nothing: the statement is proved for all compact field data. The Lipschitz constant is not
explicit.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace FracInternal

open CellCert.GivenFields

private theorem compactFieldSupport (P : ChartParams) (hP : IsChartParams P) {e : ℕ} {tb : ℝ} (D : FieldData)
    (hD : IsCompactFieldData P e tb D) (β : ℝ) : HasCompactSupport (fieldOf P D β) := by
  have h1 : 0 < 1 - tb := by linarith [hD.tb_lt]
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) (P.L0 * tb / (1 - tb))) (fun y hy => ?_)
  apply Breakdown.FracInternal.pinFieldZero P D hD β y
  rw [Metric.mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ h1] at hy
  have hL := hP.L0_pos
  simp only [chartT]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg y]

end FracInternal

namespace CellCert

namespace GivenFields

theorem compactField_regular (P : ChartParams) (hP : IsChartParams P) {e : ℕ} {tb : ℝ} (D : FieldData)
    (hD : IsCompactFieldData P e tb D) (β : ℝ) :
    ContDiff ℝ 1 (fieldOf P D β) ∧ HasCompactSupport (fieldOf P D β) ∧
      ∃ K : NNReal, LipschitzWith K (fun y => fderiv ℝ (fieldOf P D β) y) :=
  ⟨(compactField_smooth P hP D hD β).1, FracInternal.compactFieldSupport P hP D hD β,
    (compactField_smooth P hP D hD β).2⟩

end GivenFields

end CellCert

end Breakdown
