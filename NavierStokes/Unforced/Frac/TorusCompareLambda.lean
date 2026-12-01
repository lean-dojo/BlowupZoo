/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepCompare
public import NavierStokes.Unforced.Torus.CompareStatements
import PDE.Analysis.Complex.Definitions
import PDE.Analysis.Scalar.Powers.Basic

/-!
# The source operators of an approximant as explicit time integrals

## Motivation

The source operators `fracR3Lambda` and `fracTorusLambda` are built from convolution
operators that are defined by choice. Before their entries can be computed, one must know
that they act by the expected integral. This module proves the two formulas, the
propositions `FracR3LambdaFormula` and `FracTorusLambdaFormula`. It serves the analogue with
fractional dissipation of the comparison step of the torus chain (question `unforced`).

## The idea

Both operators are diagonal sequence operators whose `n`-th entry is a finite sum of
convolution operators `pieceConv`. A convolution operator is some operator with the required
action if one exists, and zero otherwise. The specification `PieceConvSpec` says that the
action is the integral `∫ w(σ) Λ(s - σ) ζ(σ) dσ` over `[0, s]` when `‖Λ(τ)‖ ≤ C τ^(-3/4)` on
`(0, 1]` and `τ ↦ Λ(τ) ζ` is continuous on `(0, ∞)`. The module checks the two conditions for
`fracLambdaR3` and for `fracLambdaTorus` at the scale of each step. The kernel bounds have
the exponent `-3/(4α)`, which is dominated by `-3/4` for `τ ≤ 1`.

## Main results

* **all** `Breakdown.Periodic.fracR3LambdaFormula`: for `α > 1`, `0 < L ≤ 1` and every
  approximant `A`, `fracR3Lambda α A ζ m s` is the sum over `l` of
  `∫ w_(m,l)(σ) fracLambdaR3 α φ_(m,l) b (s - σ) ζ_m(σ) dσ` over `[0, s]`. Hypotheses:
  `SeqOpSpec`, `PieceConvSpec`, `FracR3LambdaBound α`, `FracHeatSolenoidalContinuous α`.
* **all** `Breakdown.Periodic.fracTorusLambdaFormula`: the same on the torus with
  `fracLambdaTorus` at the scale `Tλᵐ`, for `0 < T ≤ 1`, `0 < λ ≤ 1`, `b > 0` and
  `√(simScale α T) b ≤ 1/8`. Hypotheses: `SeqOpSpec`, `PieceConvSpec`,
  `FracTorusLambdaBound α`, `FracSourceOpContinuous α`.
* and 5 further lemmas.

## Relations

The statements are in `NavierStokes.Unforced.Frac.StTorusStepCompare`; `pieceConv` and its
specification are in `NavierStokes.Unforced.Torus.SeqDefs`. The bounds are proved in
`NavierStokes.Unforced.Frac.TorusShellR3` and `NavierStokes.Unforced.Frac.TorusShellLambda`.
`Breakdown.Periodic.fracR3EntryFormula` and `Breakdown.Periodic.fracTorusEntryFormula` take
the two formulas as hypotheses.

The module uses the shared lemmas `Breakdown.Periodic.isShellScale_sim`,
`Breakdown.Periodic.lambda_cont` and `Breakdown.Periodic.lambdaTorus_continuousOn` of
`NavierStokes.Unforced.Frac.StTorusShell`.

## What stays open

Nothing inside the module: the formulas are identities, given the specifications and the
bounds.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace FracCompareLambda.Internal

end FracCompareLambda.Internal

open FracCompareLambda.Internal

set_option maxHeartbeats 400000 in
theorem fracR3LambdaFormula (α : ℝ) (hα : 1 < α) (hS : SeqOpSpec) (hV : PieceConvSpec)
    (hB : FracR3LambdaBound α) (hC : FracHeatSolenoidalContinuous α) : FracR3LambdaFormula α := by
  intro L b A hL0 hL1 ζ m s
  obtain ⟨C, hC0, hCb⟩ := hB
  obtain ⟨D0, hD0⟩ := A.bound
  have hD : 0 ≤ max D0 0 := le_max_right _ _
  have hq : 0 ≤ L ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hΛ : ∀ n l τ, 0 < τ → τ ≤ 1 →
      ‖fracLambdaR3 α (A.field n l) (A.isTest n l) b τ‖ ≤
        C * ‖Freq.embedX (A.field n l)‖ * τ ^ (-(3 / 4 : ℝ)) := by
    intro n l τ hτ hτ1
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (rpow_nonneg hτ.le _)) fun z => ?_
    have hr := rpow_neg_three_div_le_rpow_neg hα hτ hτ1
    calc _ ≤ _ := hCb _ (A.isTest n l) b τ hτ z
      _ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX (A.field n l)‖ * ‖z‖ := by gcongr
      _ = _ := by ring
  have hPC := fun n l => hV ShellData Freq.X L (fun τ => fracLambdaR3 α (A.field n l) (A.isTest n l) b τ)
    (A.weight n l) (C * ‖Freq.embedX (A.field n l)‖) hL0 hL1 (mul_nonneg hC0 (norm_nonneg _))
    (hΛ n l) (lambda_cont hC (A.field n l) (A.isTest n l) b)
  have hBn : ∀ n, ‖∑ l, pieceConv L (fun τ => fracLambdaR3 α (A.field n l) (A.isTest n l) b τ)
      (A.weight n l)‖ ≤ ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (hPC n l).2.trans ?_)
    have h1 : ‖Freq.embedX (A.field n l)‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).1
    have h2 : ‖A.weight n l‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).2
    gcongr
  have hM0 : 0 ≤ ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hTL := (hS (Piece ShellData L) (Piece Freq.X L) _ _ hBn hM0).1
  unfold fracR3Lambda
  rw [hTL, sum_pieceConv_apply]
  exact Finset.sum_congr rfl fun l _ => (hPC m l).1 (ζ m) s

set_option maxHeartbeats 400000 in
theorem fracTorusLambdaFormula (α : ℝ) (hα : 1 < α) (hS : SeqOpSpec) (hV : PieceConvSpec)
    (hB : FracTorusLambdaBound α) (hSC : FracSourceOpContinuous α) : FracTorusLambdaFormula α := by
  intro L b T lam A hL0 hL1 hT hT1 hl hl1 hb hTb ζ m s
  obtain ⟨C, hC0, hCb⟩ := hB
  obtain ⟨D0, hD0⟩ := A.bound
  have hD : 0 ≤ max D0 0 := le_max_right _ _
  have hq : 0 ≤ L ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hsh := isShellScale_sim hα hT hT1 hl hl1 hb hTb
  have hΛ : ∀ n l τ, 0 < τ → τ ≤ 1 →
      ‖fracLambdaTorus α (A.field n l) (A.isTest n l) b (stepScale T lam n) τ‖ ≤
        C * ‖Freq.embedX (A.field n l)‖ * τ ^ (-(3 / 4 : ℝ)) := by
    intro n l τ hτ hτ1
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (rpow_nonneg hτ.le _)) fun z => ?_
    have hr := rpow_neg_three_div_le_rpow_neg hα hτ hτ1
    calc _ ≤ _ := hCb _ (A.isTest n l) b _ τ (stepScale_pos hT hl n)
          (stepScale_le_one hT1 hl hl1 n) (hsh n) hτ
          ((mul_le_of_le_one_left hτ.le (stepScale_le_one hT1 hl hl1 n)).trans hτ1) z
      _ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX (A.field n l)‖ * ‖z‖ := by gcongr
      _ = _ := by ring
  have hPC := fun n l => hV ShellData V L
    (fun τ => fracLambdaTorus α (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
    (A.weight n l) (C * ‖Freq.embedX (A.field n l)‖) hL0 hL1 (mul_nonneg hC0 (norm_nonneg _))
    (hΛ n l) (fun z => lambdaTorus_continuousOn hSC _ _ _ (stepScale_pos hT hl n) z)
  have hBn : ∀ n, ‖∑ l, pieceConv L
      (fun τ => fracLambdaTorus α (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
        (A.weight n l)‖ ≤
        ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (hPC n l).2.trans ?_)
    have h1 : ‖Freq.embedX (A.field n l)‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).1
    have h2 : ‖A.weight n l‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).2
    gcongr
  have hM0 : 0 ≤ ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hTL := (hS (Piece ShellData L) (Piece V L) _ _ hBn hM0).1
  unfold fracTorusLambda
  rw [hTL, sum_pieceConv_apply]
  exact Finset.sum_congr rfl fun l _ => (hPC m l).1 (ζ m) s

end Breakdown.Periodic
