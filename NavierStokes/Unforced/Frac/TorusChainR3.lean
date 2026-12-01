/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StTorusInverse
public import NavierStokes.Unforced.Transfer.VarConstIntegral
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# On the whole space the linearized operator at an approximant factors through shell data

## Motivation

The right inverse is carried from `ℝ³` to the torus through one common space of shell data.
For that, the linearized operator at an approximant must be written as a chain: shift, seed,
and a source operator applied to restricted shell data. Does this hold on `ℝ³` for the
fractional bilinear term? This module proves it, the proposition `FracR3ChainEq`. It serves
the analogue with fractional dissipation of the transfer of the right inverse
(question `unforced`).

## The idea

An approximant is a sequence of pieces `aₙ(s) = ∑ₗ wₙₗ(s) embedX φₙₗ` with test fields
supported in the ball of radius `b` and continuous weights. For a test field `φ`, twice the
bilinear term `B(τ)(embedX φ, v)` needs only `∇v` and `v` on the support of `φ`: it is
`fracLambdaR3 α φ b τ` applied to the shell data `restrictR3 b v` (`FracR3Factor`).
Integrated in time against the weights this gives
`2 pieceBil(aₙ, ·) = (∑ₗ pieceConv(fracLambdaR3 φₙₗ, wₙₗ)) ∘ pieceComp(restrictR3 b)`. The
convolution operators are defined through `PieceConvSpec`, which asks for a kernel bound
`τ^(-3/4)`; the bound `τ^(-3/(4α))` implies it for `τ ≤ 1`. Over all `n` the identity reads
`fracR3Lambda α A ∘ r3Restrict = seqOp (2 pieceBil(aₙ, ·))`, and so `chainOp` of the shift,
the seed, the source operator and the restriction is `fracR3Op` at the pieces of `A`.

## Main results

* **all** `Breakdown.Periodic.fracR3ChainEq`: for `α > 1` the proposition `FracR3ChainEq α`
  holds: for a scaled framework whose bilinear term is `fracBilinX α`, an approximant `A`
  and a step length in `(0, 1]`, the chain operator equals `fracR3Op` at `A.r3Piece`.
  Hypotheses: `FracR3Factor α`, `FracR3LambdaBound α`, `SeqOpSpec`, `PieceCompSpec`,
  `PieceConvSpec`, `PieceOperatorStatement`, `FracHeatSolenoidalContinuous α`.
* **all** `Breakdown.Periodic.FracChainR3.Internal.piece_eq`,
  `Breakdown.Periodic.FracChainR3.Internal.lambda_restrict`: the identity for one step `n`,
  and the identity `fracR3Lambda α A ∘ r3Restrict = seqOp (2 pieceBil(aₙ, ·))`.
* **general lemma** `Breakdown.Periodic.FracChainR3.Internal.lambda_bound`,
  `Breakdown.Periodic.lambda_cont` (in `NavierStokes.Unforced.Frac.StTorusShell`): the operator norm
  of `fracLambdaR3` is at most `C ‖embedX φ‖ τ^(-3/4)` for `0 < τ ≤ 1`, and `τ ↦ fracLambdaR3 α φ b
  τ ζ` is continuous on `(0, ∞)`.
* and 5 further lemmas on extended pieces, interval integrals and the comparison of the
  exponents `3/(4α)` and `3/4`.

## Relations

The statement and the operators are in `NavierStokes.Unforced.Frac.StTorusInverse`; the
factor and bound statements are in `NavierStokes.Unforced.Frac.StTorusShell` and are proved
in `NavierStokes.Unforced.Frac.TorusShellR3`. The specifications of the sequence operators
come from `NavierStokes.Unforced.Torus.SeqDefs`. `NavierStokes.Unforced.Frac.TorusBlowupExports`
closes the theorem for `Breakdown.Periodic.fracTorusBlowup_of_parts`.

The module uses the shared lemma `Breakdown.Periodic.seqOp_comp` of
`NavierStokes.Unforced.Torus.SeqDefs`.

## What stays open

Nothing inside the module: the identity holds for every approximant, given seven
propositions that other modules prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace FracChainR3.Internal


theorem lambda_bound {α C : ℝ} (hα : 1 < α) (hC0 : 0 ≤ C)
    (hCb : ∀ (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ), 0 < τ → ∀ ζ : ShellData,
      ‖fracLambdaR3 α φ hφ b τ ζ‖ ≤ C * τ ^ (-(3 / (4 * α))) * ‖Freq.embedX φ‖ * ‖ζ‖)
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) :
    ∀ τ, 0 < τ → τ ≤ 1 → ‖fracLambdaR3 α φ hφ b τ‖ ≤ (C * ‖Freq.embedX φ‖) * τ ^ (-(3 / 4 : ℝ)) := by
  intro τ hτ hτ1
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (rpow_nonneg hτ.le _)) fun ζ => ?_
  have hr := rpow_neg_three_div_le_rpow_neg hα hτ hτ1
  calc _ ≤ _ := hCb φ hφ b τ hτ ζ
    _ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX φ‖ * ‖ζ‖ := by gcongr
    _ = _ := by ring

theorem piece_eq {α : ℝ} (hα : 1 < α) (hF : FracR3Factor α) (hLb : FracR3LambdaBound α) (hC : PieceCompSpec) (hV : PieceConvSpec)
    (hP : PieceOperatorStatement)
    (hH : FracHeatSolenoidalContinuous α)
    (H : HeatBilinear Freq.X) (hK : H.K = Freq.fracBilinX α) {L b : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (A : Approximant L b) (n : ℕ) :
    (∑ l, pieceConv L (fun τ => fracLambdaR3 α (A.field n l) (A.isTest n l) b τ) (A.weight n l)).comp
      (pieceComp L (restrictR3 b)) = (2 : ℝ) • H.pieceBil L (A.r3Piece n) := by
  obtain ⟨C, hC0, hCb⟩ := hLb
  have hconv := fun l => (hV _ _ L _ (A.weight n l) _ hL0 hL1
    (mul_nonneg hC0 (norm_nonneg (Freq.embedX (A.field n l))))
    (lambda_bound hα hC0 hCb (A.field n l) (A.isTest n l) b) (lambda_cont hH (A.field n l) (A.isTest n l) b)).1
  have hcomp := (hC _ _ L (restrictR3 b) hL0.le).1
  have hbil := (hP _ H L hL0).1
  have hext : ∀ (g : Piece Freq.X L) σ, extendPiece (pieceComp L (restrictR3 b) g) σ =
      restrictR3 b (extendPiece g σ) := fun g σ => by
    rw [extendPiece_eq hL0.le (pieceComp L (restrictR3 b) g) σ, hcomp, ← extendPiece_eq hL0.le g σ]
  have hr : ∀ σ, extendPiece (A.r3Piece n) σ =
      ∑ l, extendPiece (A.weight n l) σ • Freq.embedX (A.field n l) := fun σ => by
    simp only [extendPiece_eq hL0.le]
    rfl
  refine ContinuousLinearMap.ext fun g => ContinuousMap.ext fun s => ?_
  have hint : ∀ l, IntervalIntegrable (fun σ => H.K ((s : ℝ) - σ)
      (extendPiece (A.weight n l) σ • Freq.embedX (A.field n l)) (extendPiece g σ)) volume 0 s := by
    intro l
    refine (varConstIntegral Freq.X H (fun σ => extendPiece (A.weight n l) σ • Freq.embedX (A.field n l))
      (extendPiece g) 0 L (‖A.weight n l‖ * ‖Freq.embedX (A.field n l)‖) ‖g‖ hL0.le
      (by exact ((continuous_extendPiece hL0.le (A.weight n l)).smul continuous_const).continuousOn)
      (continuous_extendPiece hL0.le g).continuousOn (fun σ _ => ?_)
      (fun σ _ => norm_extendPiece_le g σ)).1 s s.2
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_extendPiece_le _ σ) (norm_nonneg _)
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  simp only [hbil]
  simp_rw [hr, map_sum, _root_.sum_apply]
  have hsum := intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := (s : ℝ)) (s := Finset.univ) (fun l _ => hint l)
  beta_reduce at hsum
  simp only [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (hconv l _ s).trans ?_
  refine (intervalIntegral.integral_congr_Ioo_of_le s.2.1 fun σ hσ => ?_).trans (intervalIntegral.integral_smul (2 : ℝ) (fun x => H.K ((s : ℝ) - x) (extendPiece (A.weight n l) x • Freq.embedX (A.field n l)) (extendPiece g x)))
  simp only [hext, hK, map_smul, _root_.smul_apply]
  exact (congrArg (fun x => extendPiece (A.weight n l) σ • x) (hF (A.field n l) (A.isTest n l) b (A.support n l) ((s : ℝ) - σ) (by linarith [hσ.2]) (extendPiece g σ))).symm.trans (smul_comm _ _ _)

theorem lambda_restrict {α : ℝ} (hα : 1 < α) (hF : FracR3Factor α) (hLb : FracR3LambdaBound α) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hV : PieceConvSpec) (hP : PieceOperatorStatement)
    (hH : FracHeatSolenoidalContinuous α)
    (H : HeatBilinear Freq.X) (hK : H.K = Freq.fracBilinX α) {L b : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (A : Approximant L b) :
    (fracR3Lambda α A).comp (r3Restrict L b) = seqOp fun n => (2 : ℝ) • H.pieceBil L (A.r3Piece n) := by
  obtain ⟨C, hC0, hCb⟩ := hLb
  have hbd := A.bound
  obtain ⟨D0, hD0⟩ := hbd
  have hDn : 0 ≤ max D0 0 := le_max_right _ _
  have hL4 : 0 ≤ L ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hA : ∀ n, ‖∑ l, pieceConv L (fun τ => fracLambdaR3 α (A.field n l) (A.isTest n l) b τ) (A.weight n l)‖ ≤
      ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    refine ((hV _ _ L _ (A.weight n l) _ hL0 hL1 (mul_nonneg hC0 (norm_nonneg (Freq.embedX (A.field n l))))
      (lambda_bound hα hC0 hCb (A.field n l) (A.isTest n l) b)
      (lambda_cont hH (A.field n l) (A.isTest n l) b)).2).trans ?_
    have h1 : ‖Freq.embedX (A.field n l)‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).1
    have h2 : ‖A.weight n l‖ ≤ max D0 0 := le_max_of_le_left (hD0 n l).2
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 hC0) (by norm_num)) hL4) h2 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC0 hDn)) hL4)
  have hB : ∀ _n : ℕ, ‖pieceComp L (restrictR3 b)‖ ≤ ‖restrictR3 b‖ :=
    fun _ => (hC _ _ L (restrictR3 b) hL0.le).2
  have hsum0 : 0 ≤ ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC0 hDn)) hL4) hDn
  refine (seqOp_comp hS _ _ _ _ hsum0 (norm_nonneg _) hA hB).trans ?_
  exact congrArg seqOp (funext fun n => piece_eq hα hF ⟨C, hC0, hCb⟩ hC hV hP hH H hK hL0 hL1 A n)

end FracChainR3.Internal

open FracChainR3.Internal

theorem fracR3ChainEq (α : ℝ) (hα : 1 < α) (hF : FracR3Factor α) (hL : FracR3LambdaBound α)
    (hS : SeqOpSpec) (hC : PieceCompSpec) (hV : PieceConvSpec) (hP : PieceOperatorStatement)
    (hH : FracHeatSolenoidalContinuous α) : FracR3ChainEq α := by
  intro F hK P k θ b E _ _ J A hL0 hL1
  have key := lambda_restrict hα hF hL hS hC hV hP hH F.toHeatBilinear hK hL0 hL1 A
  simp only [chainOp, fracR3Op, key]

end Breakdown.Periodic
