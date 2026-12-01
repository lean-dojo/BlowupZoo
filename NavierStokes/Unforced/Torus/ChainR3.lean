/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.StatementsInverse
public import NavierStokes.Unforced.Transfer.VarConstIntegral
public import PDE.Analysis.Complex.Definitions

/-!
# The linearized operator on the whole space factors through shell data

At an approximant, the linearized operator on `ℝ³` reads only the gradient and the velocity of the
unknown on a ball, so it factors through shell data. The main result is
`Breakdown.Periodic.r3ChainEq`: if `R3Factor`, `R3LambdaBound` and five further hypotheses hold,
then `chainOp` of the shift, the seed, `r3Lambda A` and `r3Restrict` equals `r3Op` at the pieces of
every approximant `A`. `NavierStokes.Unforced.Torus.Main` passes it to
`Breakdown.Periodic.torusBlowup_of_parts`, and `NavierStokes.Unforced.Torus.CompareLambda` uses the
two lemmas on `lambdaR3`.

## Motivation

To compare the linearized problems on `ℝ³` and on the torus, the torus chain
(question `unforced`) writes both through one intermediate space: the gradient and the
velocity of the unknown on a ball. Does the whole-space operator at an approximant have this
form? This module proves it, the proposition `Breakdown.Periodic.R3ChainEq`. It serves the
transfer of the right inverse.

## The idea

An approximant is a sequence of pieces `aₙ(s) = ∑ₗ wₙₗ(s) embedX(φₙₗ)` with test fields
`φₙₗ` supported in the ball of radius `b` and continuous weights `wₙₗ`. For a test field `φ`
the term `2 bilinX τ (embedX φ) v` is `-e^{τΔ} P[(φ·∇)v + (v·∇)φ]`. It needs only `∇v` and
`v` on the support of `φ`: it is `lambdaR3 φ b τ` applied to the shell data `restrictR3 b v`
(`R3Factor`). Integrated in time against the weights this gives
`2 pieceBil(aₙ, ·) = (∑ₗ pieceConv(lambdaR3 φₙₗ, wₙₗ)) ∘ pieceComp(restrictR3 b)`. Over all
`n` it reads `r3Lambda A ∘ r3Restrict = seqOp (2 pieceBil(aₙ, ·))`, and so `chainOp` of the
shift, the seed, `r3Lambda A` and `r3Restrict` is `r3Op` at the pieces of `A`.

## Main results

* **all** `Breakdown.Periodic.r3ChainEq`: for every framework `F` on `Freq.X` with
  `F.K = Freq.bilinX`, every `P`, `k` with step length in `(0, 1]`, every `θ`, `b`, `J` and
  every approximant `A`, `chainOp (r3Shift F P k θ) (r3Seed F P k J) (r3Lambda A) r3Restrict`
  equals `r3Op F P k θ J A.r3Piece`. Hypotheses: `R3Factor`, `R3LambdaBound`, `SeqOpSpec`,
  `PieceCompSpec`, `PieceConvSpec`, `PieceOperatorStatement`, and continuity of
  `τ ↦ Freq.heatDivFree τ A` on `(0, ∞)`.
* **all** `Breakdown.Periodic.ChainR3.Internal.piece_eq`: the identity for one piece.
* **all** `Breakdown.Periodic.ChainR3.Internal.lambda_restrict`:
  `r3Lambda A ∘ r3Restrict L b = seqOp (n ↦ 2 pieceBil L (A.r3Piece n))`.
* **all** `Breakdown.Periodic.ChainR3.Internal.lambda_bound`,
  `Breakdown.Periodic.ChainR3.Internal.lambda_cont`: the bound
  `‖lambdaR3 φ b τ‖ ≤ C ‖embedX φ‖ τ^(-3/4)` for `0 < τ ≤ 1` from the pointwise bound, and
  continuity of `τ ↦ lambdaR3 φ b τ ζ` on `(0, ∞)`.
* and 4 further lemmas.

## Relations

`R3Factor` and `R3LambdaBound` are proved by `Breakdown.Periodic.r3Factor` and
`Breakdown.Periodic.r3LambdaBound` in `NavierStokes.Unforced.Torus.ShellR3`; the sequence
operators are specified by `Breakdown.Periodic.seqOpSpec`, `Breakdown.Periodic.pieceCompSpec`
and `Breakdown.Periodic.pieceConvSpec`. The result is the hypothesis `hR3` of
`Breakdown.Periodic.torusBlowup_of_parts`, supplied in `NavierStokes.Unforced.Torus.Main`.
`NavierStokes.Unforced.Torus.CompareLambda` uses the two lemmas on `lambdaR3`.

The module uses the shared lemma `Breakdown.Periodic.seqOp_comp` of
`NavierStokes.Unforced.Torus.SeqDefs`.

## What stays open

Nothing inside the module: an identity between operators for every approximant, from
propositions proved in other modules.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace ChainR3.Internal


theorem lambda_bound {C : ℝ} (hC0 : 0 ≤ C)
    (hCb : ∀ (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ), 0 < τ → ∀ ζ : ShellData,
      ‖lambdaR3 φ hφ b τ ζ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX φ‖ * ‖ζ‖)
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) :
    ∀ τ, 0 < τ → τ ≤ 1 → ‖lambdaR3 φ hφ b τ‖ ≤ (C * ‖Freq.embedX φ‖) * τ ^ (-(3 / 4 : ℝ)) := by
  intro τ hτ _
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (rpow_nonneg hτ.le _)) fun ζ => ?_
  calc _ ≤ _ := hCb φ hφ b τ hτ ζ
    _ = _ := by ring

theorem lambda_cont (hH : ∀ A : Freq.L2R, ContinuousOn (fun τ => Freq.heatDivFree τ A) (Ioi 0))
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) (ζ : ShellData) :
    ContinuousOn (fun τ => lambdaR3 φ hφ b τ ζ) (Ioi 0) :=
  (hH (advectShell φ hφ b ζ)).neg

/-- If `R3Factor`, `R3LambdaBound` and four further hypotheses hold, the operator of one piece of an
approximant factors through shell data. For `0 < L ≤ 1`, `H.K = Freq.bilinX`, an approximant `A` and
every `n`, `(∑ l, pieceConv L (lambdaR3 (A.field n l) b) (A.weight n l)) ∘ pieceComp L (restrictR3
b) = 2 H.pieceBil L (A.r3Piece n)`. The further hypotheses are `PieceCompSpec`, `PieceConvSpec`,
`PieceOperatorStatement`, and continuity of `Freq.heatDivFree τ` in `τ` on `(0, ∞)` at every element
of `Freq.L2R`. -/
theorem piece_eq (hF : R3Factor) (hLb : R3LambdaBound) (hC : PieceCompSpec) (hV : PieceConvSpec)
    (hP : PieceOperatorStatement)
    (hH : ∀ A : Freq.L2R, ContinuousOn (fun τ => Freq.heatDivFree τ A) (Ioi 0))
    (H : HeatBilinear Freq.X) (hK : H.K = Freq.bilinX) {L b : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (A : Approximant L b) (n : ℕ) :
    (∑ l, pieceConv L (fun τ => lambdaR3 (A.field n l) (A.isTest n l) b τ) (A.weight n l)).comp
      (pieceComp L (restrictR3 b)) = (2 : ℝ) • H.pieceBil L (A.r3Piece n) := by
  obtain ⟨C, hC0, hCb⟩ := hLb
  have hconv := fun l => (hV _ _ L _ (A.weight n l) _ hL0 hL1
    (mul_nonneg hC0 (norm_nonneg (Freq.embedX (A.field n l))))
    (lambda_bound hC0 hCb (A.field n l) (A.isTest n l) b) (lambda_cont hH (A.field n l) (A.isTest n l) b)).1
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

/-- If `R3Factor`, `R3LambdaBound` and five further hypotheses hold, then `r3Lambda A ∘ r3Restrict L
b = seqOp (n ↦ 2 H.pieceBil L (A.r3Piece n))`. This is for every approximant `A`, with `0 < L ≤ 1`
and `H.K = Freq.bilinX`. The further hypotheses are `SeqOpSpec`, `PieceCompSpec`, `PieceConvSpec`,
`PieceOperatorStatement`, and continuity of `Freq.heatDivFree τ` in `τ` on `(0, ∞)` at every element
of `Freq.L2R`. -/
theorem lambda_restrict (hF : R3Factor) (hLb : R3LambdaBound) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hV : PieceConvSpec) (hP : PieceOperatorStatement)
    (hH : ∀ A : Freq.L2R, ContinuousOn (fun τ => Freq.heatDivFree τ A) (Ioi 0))
    (H : HeatBilinear Freq.X) (hK : H.K = Freq.bilinX) {L b : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (A : Approximant L b) :
    (r3Lambda A).comp (r3Restrict L b) = seqOp fun n => (2 : ℝ) • H.pieceBil L (A.r3Piece n) := by
  obtain ⟨C, hC0, hCb⟩ := hLb
  have hbd := A.bound
  obtain ⟨D0, hD0⟩ := hbd
  have hDn : 0 ≤ max D0 0 := le_max_right _ _
  have hL4 : 0 ≤ L ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hA : ∀ n, ‖∑ l, pieceConv L (fun τ => lambdaR3 (A.field n l) (A.isTest n l) b τ) (A.weight n l)‖ ≤
      ∑ _l : Fin A.terms, 4 * (C * max D0 0) * L ^ (1 / 4 : ℝ) * max D0 0 := by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    refine ((hV _ _ L _ (A.weight n l) _ hL0 hL1 (mul_nonneg hC0 (norm_nonneg (Freq.embedX (A.field n l))))
      (lambda_bound hC0 hCb (A.field n l) (A.isTest n l) b)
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
  exact congrArg seqOp (funext fun n => piece_eq hF ⟨C, hC0, hCb⟩ hC hV hP hH H hK hL0 hL1 A n)

end ChainR3.Internal

open ChainR3.Internal

/-- If `R3Factor`, `R3LambdaBound` and five further hypotheses hold, the proposition `R3ChainEq`
holds. It says that for every framework `F` on `Freq.X` with `F.K = Freq.bilinX`, every `P`, `k`
with step length in `(0, 1]`, every `θ`, `b`, `J` and every approximant `A`, `chainOp (r3Shift F P k
θ) (r3Seed F P k J) (r3Lambda A) (r3Restrict _ b)` equals `r3Op F P k θ J A.r3Piece`. The further
hypotheses are `SeqOpSpec`, `PieceCompSpec`, `PieceConvSpec`, `PieceOperatorStatement`, and
continuity of `Freq.heatDivFree τ` in `τ` on `(0, ∞)` at every element of `Freq.L2R`. -/
theorem r3ChainEq (hF : R3Factor) (hL : R3LambdaBound) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hV : PieceConvSpec) (hP : PieceOperatorStatement)
    (hH : ∀ A : Freq.L2R, ContinuousOn (fun τ => Freq.heatDivFree τ A) (Ioi 0)) : R3ChainEq := by
  intro F hK P k θ b E _ _ J A hL0 hL1
  have key := lambda_restrict hF hL hS hC hV hP hH F.toHeatBilinear hK hL0 hL1 A
  simp only [chainOp, r3Op, key]

end Breakdown.Periodic
