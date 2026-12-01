/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusInverse
public import NavierStokes.Unforced.Torus.ChainTorus
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# On the torus the linearized operator at a transplanted approximant factors through shell data

## Motivation

The linearized operator on the torus must be written as the same kind of chain as on `ℝ³`:
shift, seed, and a source operator applied to restricted shell data. Does this hold at the
transplanted pieces of an approximant, with the scales of the fractional equation? This
module proves it, the proposition `FracTorusChainEq`. It serves the analogue with fractional
dissipation of the transfer of the right inverse (question `unforced`).

## The idea

On step `n` the frame has the time scale `μₙ = Tλⁿ`, and a transplanted test field lives at
the space scale `√(simScale α μₙ) = μₙ^(1/(2α))`, inside the cell when
`√(simScale α T) b ≤ 1/8`. The bilinear term of the step frame against a transplanted test
field is `fracLambdaTorus α φ b μₙ τ` applied to the shell data
`restrictTorus (simScale α μₙ) b z` (`FracTorusFactor`). Summed over the terms of an
approximant and integrated in time against the weights this gives
`fracTorusLambda α A ∘ fracTorusRestrict = seqOp (2 pieceBil(torus pieces of A, ·))`. So
`chainOp` of the torus shift, the torus seed, the source operator and the restriction is
`fracTorusOp` at the transplanted approximant.

## Main results

* **all** `Breakdown.Periodic.fracTorusChainEq`: for `α > 1` the proposition
  `FracTorusChainEq α` holds: for `0 < T ≤ 1`, `0 < λ < 1`, `b > 0` with
  `√(simScale α T) b ≤ 1/8` and an approximant `A`, the chain operator equals `fracTorusOp`
  at the pieces `A.torusPiece (simScale α (Tλⁿ)) n`. Hypotheses: `FracTorusFactor α`,
  `FracTorusLambdaBound α`, `SeqOpSpec`, `PieceCompSpec`, `PieceConvSpec`,
  `PieceOperatorStatement`, `FracSourceOpContinuous α`.
* **all** `Breakdown.Periodic.FracTorusChainTorus.Internal.fracChain_apply`: the identity
  `fracTorusLambda α A ∘ fracTorusRestrict = 2 pieceBil(torus piece of A, ·)` at every entry
  `n`, given a bound of `fracLambdaTorus` and a bound of the approximant.
* and 4 further lemmas: positivity, the bound by one and monotonicity of `simScale`, and
  the comparison of the exponents `3/(4α)` and `3/4`.

## Relations

The statement and the operators are in `NavierStokes.Unforced.Frac.StTorusInverse`; the
factor and bound statements are in `NavierStokes.Unforced.Frac.StTorusShell` and are proved
in `NavierStokes.Unforced.Frac.TorusShellTorus` and
`NavierStokes.Unforced.Frac.TorusShellLambda`. The module imports
`NavierStokes.Unforced.Torus.ChainTorus`. `NavierStokes.Unforced.Frac.TorusBlowupExports`
closes the theorem for `Breakdown.Periodic.fracTorusBlowup_of_parts`.

The module uses the shared lemmas `Breakdown.Periodic.isShellScale_sim` and
`Breakdown.Periodic.lambdaTorus_continuousOn` of `NavierStokes.Unforced.Frac.StTorusShell`.

## What stays open

Nothing inside the module: the identity holds for every approximant, given seven
propositions that other modules prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace FracTorusChainTorus.Internal

open ChainTorus.Internal

set_option maxHeartbeats 2000000 in
theorem fracChain_apply (α : ℝ) (hα : 1 < α) (hF : FracTorusFactor α) (hS : SeqOpSpec)
    (hC : PieceCompSpec) (hV : PieceConvSpec) (hP : PieceOperatorStatement)
    (hSC : FracSourceOpContinuous α) {T lam b : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (A : Approximant (1 - lam) b)
    (hlt : lam < 1) (hb : 0 < b) (hTb : Real.sqrt (simScale α T) * b ≤ 1 / 8) (CΛ : ℝ) (hCΛ0 : 0 ≤ CΛ)
    (hCΛ : ∀ (φ : Space → Space) (hφ : IsTestField φ) (b μ τ : ℝ), 0 < μ → μ ≤ 1 →
      IsShellScale (simScale α μ) b → 0 < τ → μ * τ ≤ 1 → ∀ ζ : ShellData,
        ‖fracLambdaTorus α φ hφ b μ τ ζ‖ ≤ CΛ * τ ^ (-(3 / (4 * α))) * ‖Freq.embedX φ‖ * ‖ζ‖)
    (CA : ℝ) (hCA : ∀ n l, ‖Freq.embedX (A.field n l)‖ ≤ CA ∧ ‖A.weight n l‖ ≤ CA) :
    ∀ g n, ((fracTorusLambda α A T lam).comp (fracTorusRestrict α (1 - lam) b T lam)) g n =
      ((2 : ℝ) • (fracStepFrame α hα (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1 n)).pieceBil (1 - lam)
          (A.torusPiece (simScale α (stepScale T lam n)) n)) (g n) := by
  have hCb0 : 0 ≤ max CA 0 := le_max_right _ _
  have hL0 : 0 < 1 - lam := by linarith
  have hL1 : 1 - lam ≤ 1 := by linarith
  have hq : 0 ≤ (1 - lam) ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hsh := isShellScale_sim hα hT hT1 hl hl1 hb hTb
  have hC0 : 0 ≤ CΛ * max CA 0 := mul_nonneg hCΛ0 hCb0
  have hΛb : ∀ n l τ, 0 < τ → τ ≤ 1 →
      ‖fracLambdaTorus α (A.field n l) (A.isTest n l) b (stepScale T lam n) τ‖ ≤
        CΛ * max CA 0 * τ ^ (-(3 / 4 : ℝ)) := by
    intro n l τ hτ hτ1
    have hr : 0 ≤ τ ^ (-(3 / 4 : ℝ)) := rpow_nonneg hτ.le _
    have hr' : 0 ≤ τ ^ (-(3 / (4 * α))) := rpow_nonneg hτ.le _
    have hcmp := rpow_neg_three_div_le_rpow_neg hα hτ hτ1
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hr) fun ζ => ?_
    have h1 := hCΛ _ (A.isTest n l) b _ τ (stepScale_pos hT hl n) (stepScale_le_one hT1 hl hl1 n)
      (hsh n) hτ ((mul_le_of_le_one_left hτ.le (stepScale_le_one hT1 hl hl1 n)).trans hτ1) ζ
    have h2 : ‖Freq.embedX (A.field n l)‖ ≤ max CA 0 := (hCA n l).1.trans (le_max_left _ _)
    calc _ ≤ _ := h1
      _ ≤ CΛ * τ ^ (-(3 / 4 : ℝ)) * max CA 0 * ‖ζ‖ := by
          gcongr
      _ = _ := by ring
  have hPC := fun n l => hV ShellData V (1 - lam)
    (fun τ => fracLambdaTorus α (A.field n l) (A.isTest n l) b (stepScale T lam n) τ) (A.weight n l)
    (CΛ * max CA 0) hL0 hL1 hC0 (hΛb n l)
    (fun ζ => lambdaTorus_continuousOn hSC _ _ _ (stepScale_pos hT hl n) ζ)
  have hBn : ∀ n, ‖∑ l, pieceConv (1 - lam)
      (fun τ => fracLambdaTorus α (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
        (A.weight n l)‖ ≤
        A.terms * (4 * (CΛ * max CA 0) * (1 - lam) ^ (1 / 4 : ℝ) * max CA 0) := by
    intro n
    calc _ ≤ ∑ l, ‖pieceConv (1 - lam)
          (fun τ => fracLambdaTorus α (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
            (A.weight n l)‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin A.terms, 4 * (CΛ * max CA 0) * (1 - lam) ^ (1 / 4 : ℝ) * max CA 0 := by
          refine Finset.sum_le_sum fun l _ => (hPC n l).2.trans ?_
          exact mul_le_mul_of_nonneg_left ((hCA n l).2.trans (le_max_left _ _))
            (mul_nonneg (mul_nonneg (by norm_num) hC0) hq)
      _ = _ := by simp
  have hM0 : 0 ≤ (A.terms : ℝ) * (4 * (CΛ * max CA 0) * (1 - lam) ^ (1 / 4 : ℝ) * max CA 0) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) hq) hCb0)
  have hTL := (hS (Piece ShellData (1 - lam)) (Piece V (1 - lam)) _ _ hBn hM0).1
  have hCr0 : 0 ≤ restrictTorusFun_bound.choose := restrictTorusFun_bound.choose_spec.1
  have hRb : ∀ n, ‖pieceComp (1 - lam) (restrictTorus (simScale α (stepScale T lam n)) b)‖ ≤
      restrictTorusFun_bound.choose := fun n =>
    (hC _ _ _ _ hL0.le).2.trans (LinearMap.mkContinuous_norm_le _ hCr0 _)
  have hTR := (hS (Piece V (1 - lam)) (Piece ShellData (1 - lam)) _ _ hRb hCr0).1
  intro g n
  refine ContinuousMap.ext fun s => ?_
  rw [ContinuousLinearMap.comp_apply]
  unfold fracTorusLambda fracTorusRestrict
  rw [hTL, hTR, torusPiece_eq_sum, map_sum]
  simp only [smul_apply, sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hPC n l).1, (hP V _ (1 - lam) hL0).1, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae ?_
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  filter_upwards [Measure.ae_ne volume (s : ℝ)] with σ hne hmem
  rw [uIoc_of_le hs0] at hmem
  have hτ : 0 < (s : ℝ) - σ := sub_pos.2 (lt_of_le_of_ne hmem.2 hne)
  have hpc : extendPiece (pieceComp (1 - lam) (restrictTorus (simScale α (stepScale T lam n)) b) (g n)) σ =
      restrictTorus (simScale α (stepScale T lam n)) b (extendPiece (g n) σ) := by
    rw [ChainTorus.Internal.extend_eq hL0.le, ChainTorus.Internal.extend_eq hL0.le, (hC _ _ _ _ hL0.le).1]
  rw [hpc, ← hF _ (A.isTest n l) b _ (stepScale_pos hT hl n) (stepScale_le_one hT1 hl hl1 n) (hsh n)
    (A.support n l) _ hτ]
  show _ = (2 : ℝ) • (((stepScale T lam n) ^ (3 / (4 * α))) •
      fracTorusKernel α (stepScale T lam n * ((s : ℝ) - σ)))
    (extendPiece (weightedPiece (A.weight n l)
      ((simScale α (stepScale T lam n) ^ (1 / 4 : ℝ)) •
        toV (transplantField (simScale α (stepScale T lam n)) (A.field n l)))) σ)
    (extendPiece (g n) σ)
  rw [ChainTorus.Internal.extend_eq hL0.le (weightedPiece _ _), ChainTorus.Internal.extend_eq hL0.le (A.weight n l)]
  simp only [weightedPiece, ContinuousMap.coe_mk, map_smul, smul_apply, smul_smul]
  congr 1
  ring

end FracTorusChainTorus.Internal

open ChainTorus.Internal FracTorusChainTorus.Internal in
theorem fracTorusChainEq (α : ℝ) (hα : 1 < α) (hF : FracTorusFactor α) (hL : FracTorusLambdaBound α)
    (hS : SeqOpSpec) (hC : PieceCompSpec) (hV : PieceConvSpec) (hP : PieceOperatorStatement)
    (hSC : FracSourceOpContinuous α) : FracTorusChainEq α hα := by
  intro T lam θ b hT hT1 hl hl1 E _ _ Jt A hlt hb hTb
  have key : (fracTorusLambda α A T lam).comp (fracTorusRestrict α (1 - lam) b T lam) =
      seqOp fun n => (2 : ℝ) • (fracStepFrame α hα (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1 n)).pieceBil (1 - lam)
          (A.torusPiece (simScale α (stepScale T lam n)) n) :=
    (seqOp_eq_of _ _ (fracChain_apply α hα hF hS hC hV hP hSC hT hT1 hl hl1 A hlt hb hTb hL.choose
      hL.choose_spec.1 hL.choose_spec.2 A.bound.choose A.bound.choose_spec)).symm
  simp only [chainOp, fracTorusOp, key]

end Breakdown.Periodic
