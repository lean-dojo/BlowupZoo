/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Torus.ChainR3
public import NavierStokes.Unforced.Torus.ChainTorus
import PDE.Analysis.Complex.Definitions

/-!
# The source operators of an approximant as time integrals

The source operators `r3Lambda A` and `torusLambda A T λ` are defined through operators chosen by a
specification, and here we read off which integrals they compute. The main result is
`Breakdown.Periodic.r3LambdaFormula`: if `SeqOpSpec`, `PieceConvSpec`, `R3LambdaBound` and
`HeatDivFreeContinuous` hold, then `r3Lambda A ζ m s = ∑ₗ ∫₀ˢ wₗ(σ) lambdaR3 φₗ b (s - σ) ζ_m(σ)
dσ`. `Breakdown.Periodic.torusLambdaFormula` is the same formula on the torus, with `lambdaTorus` at
the scale `T λᵐ`. `NavierStokes.Unforced.Torus.CompareFinal` passes both to the entry formulas.

## Motivation

The source operators `r3Lambda A` and `torusLambda A` of the linearized problems are defined
through operators chosen by a specification. Which integrals do they compute? This module
gives the formulas, the propositions `Breakdown.Periodic.R3LambdaFormula` and
`Breakdown.Periodic.TorusLambdaFormula`. It serves the comparison step of the torus chain
(question `unforced`).

## The idea

`r3Lambda A` and `torusLambda A T λ` are diagonal sequence operators whose `n`-th entry is a
finite sum of convolution operators `pieceConv`. A convolution operator is defined as some
operator with the required action if one exists, and as zero otherwise. The specification
`PieceConvSpec` says that the action is the integral `∫₀ˢ w(σ) Λ(s - σ) ζ(σ) dσ` when
`‖Λ(τ)‖ ≤ C τ^(-3/4)` on `(0, 1]` and `τ ↦ Λ(τ) ζ` is continuous on `(0, ∞)`. The module
checks these two conditions for `lambdaR3` and for `lambdaTorus` at the scale of each step,
and reads off the formulas.

## Main results

* **all** `Breakdown.Periodic.r3LambdaFormula`: for `0 < L ≤ 1` and every approximant `A`,
  `r3Lambda A ζ m s = ∑ₗ ∫₀ˢ w_{m,l}(σ) lambdaR3 φ_{m,l} b (s - σ) ζ_m(σ) dσ`. Hypotheses:
  `SeqOpSpec`, `PieceConvSpec`, `R3LambdaBound`, `HeatDivFreeContinuous`.
* **all** `Breakdown.Periodic.torusLambdaFormula`: for `0 < L ≤ 1`, `0 < T ≤ 1`, `0 < λ ≤ 1`
  and `b > 0` with `√T b ≤ 1/8`, `torusLambda A T λ ζ m s` is the same sum of integrals with
  `lambdaTorus φ_{m,l} b (T λᵐ) (s - σ)`. Hypotheses: `SeqOpSpec`, `PieceConvSpec`,
  `TorusLambdaBound`.

## Relations

The proof uses the bound and the continuity of `lambdaR3` from
`NavierStokes.Unforced.Torus.ChainR3` and the continuity of `lambdaTorus` from
`NavierStokes.Unforced.Torus.ChainTorus`. `NavierStokes.Unforced.Torus.CompareFinal` passes
the two formulas to `Breakdown.Periodic.r3EntryFormula` and
`Breakdown.Periodic.torusEntryFormula`.

The module uses the shared lemma `Breakdown.sum_pieceConv_apply` of
`NavierStokes.Unforced.Transfer.StatementsDefs`.

## What stays open

Nothing inside the module: identities for every approximant, from propositions proved in other
modules.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace CompareLambda.Internal

end CompareLambda.Internal

open CompareLambda.Internal

set_option maxHeartbeats 400000 in
/-- If `SeqOpSpec`, `PieceConvSpec`, `R3LambdaBound` and `HeatDivFreeContinuous` hold, then
`R3LambdaFormula` holds. It says that `r3Lambda A ζ m s = ∑ₗ ∫₀ˢ w_{m,l}(σ) lambdaR3 φ_{m,l} b (s -
σ) ζ_m(σ) dσ` for `0 < L ≤ 1` and every approximant `A`. Here `w_{m,l}` is `A.weight m l` and
`φ_{m,l}` is `A.field m l`. -/
theorem r3LambdaFormula (hS : SeqOpSpec) (hV : PieceConvSpec) (hB : R3LambdaBound)
    (hC : HeatDivFreeContinuous) : R3LambdaFormula := by
  intro L b A hL0 hL1 ζ m s
  obtain ⟨C, hC0, hCb⟩ := hB
  obtain ⟨D0, hD0⟩ := A.bound
  have hD : 0 ≤ max D0 0 := le_max_right _ _
  have hq : 0 ≤ L ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hPC := fun n l => hV ShellData Freq.X L (fun τ => lambdaR3 (A.field n l) (A.isTest n l) b τ)
    (A.weight n l) (C * ‖Freq.embedX (A.field n l)‖) hL0 hL1 (mul_nonneg hC0 (norm_nonneg _))
    (ChainR3.Internal.lambda_bound hC0 hCb (A.field n l) (A.isTest n l) b)
    (ChainR3.Internal.lambda_cont hC (A.field n l) (A.isTest n l) b)
  have hBn : ∀ n, ‖∑ l, pieceConv L (fun τ => lambdaR3 (A.field n l) (A.isTest n l) b τ)
      (A.weight n l)‖ ≤ ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (hPC n l).2.trans ?_)
    have h1 : ‖Freq.embedX (A.field n l)‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).1
    have h2 : ‖A.weight n l‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).2
    gcongr
  have hM0 : 0 ≤ ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hTL := (hS (Piece ShellData L) (Piece Freq.X L) _ _ hBn hM0).1
  unfold r3Lambda
  rw [hTL, sum_pieceConv_apply]
  exact Finset.sum_congr rfl fun l _ => (hPC m l).1 (ζ m) s

set_option maxHeartbeats 400000 in
/-- If `SeqOpSpec`, `PieceConvSpec` and `TorusLambdaBound` hold, then `TorusLambdaFormula` holds. It
says that `torusLambda A T lam ζ m s = ∑ₗ ∫₀ˢ w_{m,l}(σ) lambdaTorus φ_{m,l} b (T lamᵐ) (s - σ)
ζ_m(σ) dσ` for every approximant `A`, with `w_{m,l}` the weight `A.weight m l` and `φ_{m,l}` the
field `A.field m l`. Here `0 < L ≤ 1`, `0 < T ≤ 1`, `0 < lam ≤ 1` and `b > 0` with `√T b ≤ 1/8`. -/
theorem torusLambdaFormula (hS : SeqOpSpec) (hV : PieceConvSpec) (hB : TorusLambdaBound) :
    TorusLambdaFormula := by
  intro L b T lam A hL0 hL1 hT hT1 hl hl1 hb hTb ζ m s
  obtain ⟨C, hC0, hCb⟩ := hB
  obtain ⟨D0, hD0⟩ := A.bound
  have hD : 0 ≤ max D0 0 := le_max_right _ _
  have hq : 0 ≤ L ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hsh := isShellScale_step hT hT1 hl hl1 hb hTb
  have hΛ : ∀ n l τ, 0 < τ → τ ≤ 1 →
      ‖lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ‖ ≤
        C * ‖Freq.embedX (A.field n l)‖ * τ ^ (-(3 / 4 : ℝ)) := by
    intro n l τ hτ hτ1
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (rpow_nonneg hτ.le _)) fun z => ?_
    calc _ ≤ _ := hCb _ (A.isTest n l) b _ τ (hsh n) hτ
          ((mul_le_of_le_one_left hτ.le (stepScale_le_one hT1 hl hl1 n)).trans hτ1) z
      _ = _ := by ring
  have hPC := fun n l => hV ShellData V L
    (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
    (A.weight n l) (C * ‖Freq.embedX (A.field n l)‖) hL0 hL1 (mul_nonneg hC0 (norm_nonneg _))
    (hΛ n l) (fun z => ChainTorus.Internal.lambdaTorus_continuousOn _ _ _ (stepScale_pos hT hl n) z)
  have hBn : ∀ n, ‖∑ l, pieceConv L
      (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ) (A.weight n l)‖ ≤
        ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (hPC n l).2.trans ?_)
    have h1 : ‖Freq.embedX (A.field n l)‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).1
    have h2 : ‖A.weight n l‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).2
    gcongr
  have hM0 : 0 ≤ ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hTL := (hS (Piece ShellData L) (Piece V L) _ _ hBn hM0).1
  unfold torusLambda
  rw [hTL, sum_pieceConv_apply]
  exact Finset.sum_congr rfl fun l _ => (hPC m l).1 (ζ m) s

end Breakdown.Periodic
