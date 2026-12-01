/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupNorms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupNode
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupMoments
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupRows
import FloatLib.Tactic.Interval

/-!
# The size of the November eigenfunction at every point, and (4.68)

## Motivation

(4.68) of arXiv:2509.25116v3 (p. 42) says `‖v̄‖_∞ ≤ 0.0319` for the normalized eigenfunction.
Does it hold for the November eigenfunction?

## The idea

Yes, given the 2009 row checks of the (4.66) certificate, which bound the mass of the stored
field `v_raw` from below by `m`, about `0.9999998`. The bound of the stored field itself needs
no row check: `|v_raw(x)| ≤ 0.0319 √m` at every point. At the point `22 tan β · ω(θ, φ)` the
square `|v_raw|²` is `cos² β ∑_k U_k²`. The kernel has tested that this is at most `9 / 10^4`
for the program values at the 2009 by 1411 nodes of the grid of the row checks
(`supRows_check`), so the exact values are at most `supNodeBound`, about `9.00000001 · 10⁻⁴`,
there. Between the nodes the squared size grows by at most `(605 h_β² + 195 h_θ²)/8`, about
`7.65 · 10⁻⁵`, with `h_β = π/4016`, `h_θ = π/2820`, by the two moment bounds. The sum is below
`0.0319² m`, about `1.0176 · 10⁻³`: one inequality between numbers. (4.68) follows after the
division by the norm, which is at least `√m` by the row checks.

## Main results

All for one example, the November eigenfunction.

* `le_eigenMassBound`: `7473 / 10^9 ≤ eigenMassBound` (the kernel compares the stored totals).
* `supNodeBound_le`: the node bound plus the cell error is at most `0.0319² · eigenMass`.
* `norm_rawVelocity_le`: `|v_raw(x)| ≤ 0.0319 √m` at every point `x` of `ℝ³`, with no
  hypothesis.
* `norm_vbar_le_of_rows`: (4.68) from the 2009 row checks of the (4.66) certificate, with no other
  hypothesis.

## Relations

`norm_rawVelocity_le_of_grid` (`EigenResidual.SupNorms`) is the frame;
`cos_sq_mul_sum_sq_le_of_supRowCheckAt` (`EigenResidual.SupNode`), `supRows_check`
(`EigenResidual.SupRows`), `sqSumβBound_supTable_le`, `sqSumθBound_supTable_le`
(`EigenResidual.SupMoments`) and `eval_supTable` (`EigenResidual.SupTables`) fill its
hypotheses, and `norm_vbar_le_of_raw` adds the mass. `EigenResidual.Bound` applies
`norm_vbar_le_of_rows` to the row checks `eigenRows_check` (`norm_vbar_le`). Level 8 bounds its even
fields in the same way (`Profile/FiniteRank/EvenSup/Final.lean`).

The paper bounds the maximum from the nodes of a grid by its (7.2), p. 67: the cell estimate
with Bernstein's inequality for the second derivatives, which closes on the maximum itself
(`PDE.Analysis.Approximation.abs_le_of_grid_of_mem_trigSums`, staged). This certificate uses
the same cell estimate with the second derivatives bounded by coefficient moments. The two
parts of the tables, column 0 and the later columns, have opposite parities about `β = 0`, so
(7.2) would need the node values of a second combination of the two parts; the moments need
none. On this grid (7.2) would give the factor `1.044` on the largest node value of both
combinations, and the moments give the additive `7.65 · 10⁻⁵`. Only the second is carried out
here.

## What stays open

The row checks of (4.66) are a hypothesis of `norm_vbar_le_of_rows`: they are the modules `Rows*`,
17 hours of kernel time. (4.69) is the subject of `EigenResidual.GradBound`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile
open scoped RealInnerProductSpace

/-- The numerator of the bound of the mass against its denominators (kernel): the stored totals
give `Q_m ≥ 7473 / 10^9`, in natural numbers. -/
theorem eigenMassTotals_le :
    7473 * (4 * 10 ^ 20 * (2 * 2008 * 2 ^ (63 + 40)) * (eigenRowDen * eigenMassUnit)) +
        10 ^ 9 * eigenMassNegTotal ≤ 10 ^ 9 * eigenMassPosTotal := by
  cega

/-- **A decimal lower bound of the bound of the mass**: `7473 / 10^9 ≤ eigenMassBound`. The
value is about `7.473465 · 10⁻⁶`. -/
theorem le_eigenMassBound : 7473 / 10 ^ 9 ≤ eigenMassBound := by
  have h : ((7473 * (4 * 10 ^ 20 * (2 * 2008 * 2 ^ (63 + 40)) *
      (eigenRowDen * eigenMassUnit)) + 10 ^ 9 * eigenMassNegTotal : ℕ) : ℝ) ≤
      ((10 ^ 9 * eigenMassPosTotal : ℕ) : ℝ) := Nat.cast_le.mpr eigenMassTotals_le
  have hden : 0 < eigenWeightDen * ((eigenRowDen : ℝ) * eigenMassUnit) :=
    mul_pos eigenWeightDen_pos (mul_pos eigenRowDen_pos (Nat.cast_pos.mpr eigenMassUnit_pos))
  rw [eigenMassBound, le_div_iff₀ hden]
  unfold eigenWeightDen
  push_cast at h ⊢
  generalize (eigenRowDen : ℝ) * (eigenMassUnit : ℝ) = d at h ⊢
  linarith

/-- **The node bound and the cell error fit under `0.0319² m`.** With `A = 605`, `C = 195`,
`h_β = π/4016`, `h_θ = π/2820` and `m = eigenMass`:
`supNodeBound ≤ 0.0319² m - (A h_β² + C h_θ²)/8`. The left side is about `9.0000 · 10⁻⁴` and the
right side about `9.41 · 10⁻⁴`. -/
theorem supNodeBound_le :
    supNodeBound ≤ (319 / 10000) ^ 2 * eigenMass -
      (605 * (Real.pi / (2 * (2008 : ℕ))) ^ 2 / 8 +
        195 * (Real.pi / (2 * (1410 : ℕ))) ^ 2 / 8) := by
  -- the inequality with the decimal lower bound of the mass, between numbers and `π`
  have hnum : supNodeBound ≤ (319 / 10000) ^ 2 * (4 * Real.pi * (22 : ℝ) ^ 3 * (7473 / 10 ^ 9)) -
      (605 * (Real.pi / (2 * 2008)) ^ 2 / 8 + 195 * (Real.pi / (2 * 1410)) ^ 2 / 8) := by
    unfold supNodeBound
    interval
  have hQ := le_eigenMassBound
  have hm : 4 * Real.pi * (22 : ℝ) ^ 3 * (7473 / 10 ^ 9) ≤ eigenMass := by
    unfold eigenMass
    rw [November.rawEigenfunction_scale]
    gcongr
  have h := mul_le_mul_of_nonneg_left hm (sq_nonneg (319 / 10000 : ℝ))
  push_cast
  linarith

/-- **The stored November eigenfunction at every point.** `|v_raw(x)| ≤ 0.0319 √m` at every
point `x` of `ℝ³`, with `m = eigenMass`, about `0.9999998`. No hypothesis: the kernel has run
the node tests of the 2009 rows, and their soundness, the two moment bounds of the cover of the
quadrant and the comparison of the numbers are theorems. -/
theorem norm_rawVelocity_le (x : ℝ^3) :
    ‖November.rawEigenfunction.cartesianVelocity x‖ ≤ 319 / 10000 * √eigenMass :=
  norm_rawVelocity_le_of_grid (supTable November.rawEigenfunction)
    (eval_supTable November.rawEigenfunction) sqSumβBound_supTable_le sqSumθBound_supTable_le
    (fun j hj _ hn ↦ (cos_sq_mul_sum_sq_le_of_supRowCheckAt
      (supRows_check ⟨j, Nat.lt_succ_of_le hj⟩) hn).trans supNodeBound_le) x

/-- **(4.68) from the row checks of (4.66).** If the 2009 row checks of the (4.66) certificate
pass, then (4.68) of arXiv:2509.25116v3 holds for the normalized November eigenfunction:
`‖v̄‖_∞ ≤ 0.0319`. The row checks give the lower bound `m` of the mass and are the only
hypothesis; the bound `norm_rawVelocity_le` of the stored field has none. -/
theorem norm_vbar_le_of_rows (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true) :
    November.NormVbarLe :=
  norm_vbar_le_of_raw hrows norm_rawVelocity_le

end NavierStokes.Nonuniqueness.Exact.EigenResidual
