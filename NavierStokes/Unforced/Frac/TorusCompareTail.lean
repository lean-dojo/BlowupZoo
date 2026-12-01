/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepCompare
public import NavierStokes.Unforced.Torus.CompareTail
import PDE.Analysis.Complex.Definitions

/-!
# All matrix entries of the linearized problems decay geometrically

## Motivation

The comparison of the linearized problems on the torus and on `ℝ³` treats finitely many
matrix entries one by one. The remaining entries must be small uniformly in `T`. This module
proves a geometric bound for all entries on both sides, the proposition `FracTailBound`. It
serves the analogue with fractional dissipation of the comparison step of the torus chain
(question `unforced`).

## The idea

An entry from step `m` to step `m + j` is a restriction to shell data, applied to the
product of `j` shift steps, applied to the source of step `m`. Each shift step has norm at
most `q = λ^κ/θ` with `κ = 1 - 3/(4α)`: the free evolution and the evaluation at the end of
a step have norm at most one, and the dilation contributes `λ^κ`. The restrictions and the
source operators are bounded uniformly in `T`; the bound of the source uses the size of the
approximant. So both entries are at most `K qʲ ‖ζ‖` with one constant `K`.

## Main results

* **all** `Breakdown.Periodic.fracTailBound`: for `α > 1` the proposition `FracTailBound α`
  holds: for a scaled framework with the fractional operators, step length at most `1/2`,
  `λ^κ < θ < 1` and an approximant there is `K ≥ 0` such that for `0 < T ≤ 1` with
  `√(simScale α T) b ≤ 1/8` both entries from `m` to `m + j` have norm at most
  `K (λ^κ/θ)ʲ ‖ζ‖`. Hypotheses: `ShiftChainNorm`, `FracOperatorNormBounds α`,
  `RestrictR3Bound`.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusStepCompare`; `ShiftChainNorm` is in
`NavierStokes.Unforced.Torus.CompareStatements`. The module imports
`NavierStokes.Unforced.Torus.CompareTail`. The norm bounds are proved in
`NavierStokes.Unforced.Frac.TorusOpNorm`. `Breakdown.Periodic.fracLambdaComparison` takes
the proposition as a hypothesis.

The module uses the shared lemma `Breakdown.Freq.norm_fracR3Shift_entry` of
`NavierStokes.Unforced.Frac.StRealize`.

## What stays open

Nothing inside the module. The three hypotheses are propositions that other modules prove.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace FracTorusCompareTail.Internal

open CompareTail.Internal

end FracTorusCompareTail.Internal

open CompareTail.Internal FracTorusCompareTail.Internal in
theorem fracTailBound (α : ℝ) (hα : 1 < α) (hN : ShiftChainNorm) (hO : FracOperatorNormBounds α hα)
    (hRR : RestrictR3Bound) : FracTailBound α hα := by
  intro F _ _ _ P k θ b A hl hl1 hP hk _ hθ _ hb
  obtain ⟨C, hC0, hR3L, hTL, -, -, -, -⟩ := hO
  obtain ⟨C3, hC3, hR3⟩ := hRR
  obtain ⟨CA, hCA⟩ := A.bound
  have hMn := norm_r3Piece_le A CA hCA
  have hM0 : 0 ≤ (A.terms : ℝ) * (max CA 0 * max CA 0) := by positivity
  have hlt : Real.exp (-(P / k)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos hP (Nat.cast_pos.2 hk)))
  have hθ0 : 0 < θ := (Real.rpow_nonneg hl.le _).trans_lt hθ
  have hc : 0 ≤ Real.exp (-(P / k)) ^ dilExponent α / θ := div_nonneg (Real.rpow_nonneg hl.le _) hθ0.le
  have hL0 : 0 < MildFramework.stepLength P k := sub_pos.2 hlt
  have hL1 : MildFramework.stepLength P k ≤ 1 := sub_le_self _ hl.le
  have hK0 : 0 ≤ max restrictTorusFun_bound.choose C3 := le_max_of_le_right hC3
  refine ⟨max restrictTorusFun_bound.choose C3 * (C * ((A.terms : ℝ) * (max CA 0 * max CA 0))),
    mul_nonneg hK0 (mul_nonneg hC0 hM0), ?_⟩
  intro T hT hT1 hsb ζ m j s
  constructor
  · have h1 := norm_chain_apply_le hN (fracTorusStep α hα T (Real.exp (-(P / k))) θ hT hT1 hl hl1) _ hc
      (fun n => by unfold fracTorusStep; exact norm_torusShift_entry _ _ _ hc)
      (restrictTorus (simScale α (stepScale T (Real.exp (-(P / k))) (m + j))) b)
      (max restrictTorusFun_bound.choose C3) ((norm_restrictTorus_le _ _).trans (le_max_left _ _))
      (fracTorusLambda α A T (Real.exp (-(P / k))) ζ m) m j s
    have hy : ‖fracTorusLambda α A T (Real.exp (-(P / k))) ζ m‖ ≤
        C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖ :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ m).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hTL b T _ _ A hT hT1 hl hlt hb hsb hMn) (norm_nonneg _)))
    calc _ ≤ _ := h1
      _ ≤ max restrictTorusFun_bound.choose C3 * (Real.exp (-(P / k)) ^ dilExponent α / θ) ^ j *
          (C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg hK0 (pow_nonneg hc _))
      _ = _ := by ring
  · have h1 := norm_chain_apply_le hN (fracR3Step F P k θ) _ hc
      (fun n => by unfold fracR3Step; exact Freq.norm_fracR3Shift_entry F P k hθ0)
      (restrictR3 b) (max restrictTorusFun_bound.choose C3) ((hR3 b).trans (le_max_right _ _))
      (fracR3Lambda α A ζ m) m j s
    have hy : ‖fracR3Lambda α A ζ m‖ ≤ C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖ :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ m).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hR3L _ b _ A hL0 hL1 hMn) (norm_nonneg _)))
    calc _ ≤ _ := h1
      _ ≤ max restrictTorusFun_bound.choose C3 * (Real.exp (-(P / k)) ^ dilExponent α / θ) ^ j *
          (C * ((A.terms : ℝ) * (max CA 0 * max CA 0)) * ‖ζ‖) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg hK0 (pow_nonneg hc _))
      _ = _ := by ring

end Breakdown.Periodic
