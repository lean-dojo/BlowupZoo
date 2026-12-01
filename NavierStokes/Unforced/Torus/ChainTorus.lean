/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsInverse
public import NavierStokes.Unforced.Torus.Forced
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Complex.Definitions

/-!
# The linearized operator on the torus factors through shell data

At a transplanted approximant, the linearized operator on the torus reads only the gradient and the
value of the unknown on a small ball. `Breakdown.Periodic.torusChainEq` shows, from `TorusFactor`,
`TorusLambdaBound` and four further statements, that `chainOp` of the torus shift, the torus seed,
`torusLambda A T λ` and `torusRestrict` is `torusOp` at the transplanted pieces of `A`. It holds for
`0 < T ≤ 1`, `0 < λ < 1` and `b > 0` with `√T b ≤ 1/8`. `NavierStokes.Unforced.Torus.Main` passes it
to `Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The torus chain (question `unforced`) compares the linearized problems on `ℝ³` and on the
torus through one intermediate space, the gradient and the velocity of the unknown on a ball
in self-similar variables. Does the torus operator at a transplanted approximant have this
form? This module proves it, the proposition `Breakdown.Periodic.TorusChainEq`. It serves the
transfer of the right inverse.

## The idea

On step `n` the torus frame has the scale `μₙ = T λⁿ`. A transplanted test field
`μ^(1/4) toV(transplant φ)` at scale `μ` lives in the ball of radius `√μ b` around the centre
of the cell, inside the cell when `√μ b ≤ 1/8`. The bilinear term of the step frame against it
is `lambdaTorus φ b μ τ` applied to the shell data `restrictTorus μ b z`, the gradient and the
value of `z` on that ball in the variable `y = (x - c)/√μ` (`TorusFactor`). Summed over the
terms of an approximant and integrated in time this gives
`torusLambda A ∘ torusRestrict = seqOp (2 pieceBil(torus pieces of A, ·))`. So `chainOp` of
the torus shift, the torus seed, `torusLambda A` and `torusRestrict` is `torusOp` at the
transplanted approximant.

## Main results

* **all** `Breakdown.Periodic.torusChainEq`: for `0 < T ≤ 1`, `0 < λ < 1`, `b > 0` with
  `√T b ≤ 1/8`, every `θ`, every `Jt` and every approximant `A`,
  `chainOp torusShift (torusSeed Jt) (torusLambda A T λ) torusRestrict` equals `torusOp` at
  `Jt` and at the pieces `A.torusPiece (T λⁿ) n`. Hypotheses: `TorusFactor`,
  `TorusLambdaBound`, `SeqOpSpec`, `PieceCompSpec`, `PieceConvSpec`, `PieceOperatorStatement`.
  The kernel bound `KernelSharpBound` is an argument of the statement.
* **all** `Breakdown.Periodic.ChainTorus.Internal.chain_apply`: for every `n` the component
  `n` of `torusLambda A ∘ torusRestrict` applied to a sequence `g` is `2 pieceBil` of the
  frame of scale `T λⁿ` at the piece `A.torusPiece (T λⁿ) n`, applied to `gₙ`. A bound for
  `lambdaTorus` and a bound for the fields and weights of `A` are arguments.
* **all** `Breakdown.Periodic.ChainTorus.Internal.lambdaTorus_eq_heat`: for `μ > 0` and
  `0 < σ ≤ τ`, `lambdaTorus φ b μ τ ζ` is `-μ^(-1/4)` times `heat (μ τ - μ σ)` applied to
  `forceV (μ σ)` of the field `x ↦ (advectShell φ b ζ)(simCoord μ x)`.
* **all** `Breakdown.Periodic.ChainTorus.Internal.lambdaTorus_continuousOn`: for `μ > 0` the
  map `τ ↦ lambdaTorus φ b μ τ ζ` is continuous on `(0, ∞)`.
* **definition** `Breakdown.Periodic.ChainTorus.Internal.weightedPiece`: the piece
  `s ↦ w(s) x` for a continuous weight `w` and `x` in `V`.
* and 3 further lemmas.

## Relations

`TorusFactor` and `TorusLambdaBound` are proved by `Breakdown.Periodic.torusFactor` and
`Breakdown.Periodic.torusLambdaBound` in `NavierStokes.Unforced.Torus.ShellTorus`. The proof
uses `NavierStokes.Unforced.Torus.Forced` for the force term. The result is the hypothesis
`hTor` of `Breakdown.Periodic.torusBlowup_of_parts`, supplied in
`NavierStokes.Unforced.Torus.Main`. The lemmas on `lambdaTorus` are used by
`NavierStokes.Unforced.Torus.CompareEntryTorus`, `NavierStokes.Unforced.Torus.CompareLambda`
and `NavierStokes.Unforced.Torus.CompareWindow`.

The module uses the shared lemma `Breakdown.Periodic.isShellScale_step` of
`NavierStokes.Unforced.Torus.ShellDefs`.

## What stays open

Nothing inside the module: an identity between operators for every approximant, from
propositions proved in other modules.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace ChainTorus.Internal

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem seqOp_eq_of (A : ℕ → E →L[ℝ] X) (T₀ : lp (fun _ : ℕ => E) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞)
    (h : ∀ g n, T₀ g n = A n (g n)) : seqOp A = T₀ := by
  have hex : ∃ T : lp (fun _ : ℕ => E) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞, ∀ g n, T g n = A n (g n) :=
    ⟨T₀, h⟩
  unfold seqOp
  rw [dite_eq_left hex]
  refine ContinuousLinearMap.ext fun g => lp.ext (funext fun n => ?_)
  rw [hex.choose_spec, h]

theorem extend_eq {L : ℝ} (hL : 0 ≤ L) (f : Piece X L) (σ : ℝ) :
    extendPiece f σ = f (projIcc 0 L hL σ) := by
  simp only [extendPiece, dite_eq_left hL]
  rfl

/-- The piece `s ↦ w(s) x` for a continuous weight `w` and `x` in `V`. -/
def weightedPiece {L : ℝ} (w : C(Icc (0 : ℝ) L, ℝ)) (x : V) : Piece V L :=
  ⟨fun s => w s • x, by fun_prop⟩

theorem torusPiece_eq_sum {L b : ℝ} (A : Approximant L b) (μ : ℝ) (n : ℕ) :
    A.torusPiece μ n = ∑ l, weightedPiece (A.weight n l)
      ((μ ^ (1 / 4 : ℝ)) • toV (transplantField μ (A.field n l))) := by
  ext s
  simp [Approximant.torusPiece, weightedPiece]

/-- For `μ > 0` and `0 < σ ≤ τ`, `lambdaTorus φ b μ τ ζ = -μ^(-1/4) heat (μ τ - μ σ) (forceV (μ σ)
g)` for a test field `φ` and shell data `ζ`. Here `g` is the field
`x ↦ (advectShell φ b ζ)(simCoord μ x)`. -/
theorem lambdaTorus_eq_heat (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) {μ σ τ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ) (h : σ ≤ τ) (ζ : ShellData) :
    lambdaTorus φ hφ b μ τ ζ = -((μ ^ (-(1 / 4 : ℝ))) • heat (μ * τ - μ * σ)
      (forceV (μ * σ) (fun x => (advectShell φ hφ b ζ : Space → Space) (simCoord μ x)))) := by
  show -((μ ^ (-(1 / 4 : ℝ))) • sourceFun μ τ (advectShell φ hφ b ζ)) = _
  rw [sourceFun, ite_eq_left hμ,
    Forced.Internal.forceV_eq_heat (mul_pos hμ hσ) (mul_le_mul_of_nonneg_left h hμ.le)]

/-- For `μ > 0` the map `τ ↦ lambdaTorus φ b μ τ ζ` is continuous on `(0, ∞)`. -/
theorem lambdaTorus_continuousOn (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) {μ : ℝ}
    (hμ : 0 < μ) (ζ : ShellData) : ContinuousOn (fun τ => lambdaTorus φ hφ b μ τ ζ) (Ioi 0) := by
  intro τ₀ hτ₀
  have hτ₀' : (0 : ℝ) < τ₀ := hτ₀
  apply ContinuousAt.continuousWithinAt
  set x := forceV (μ * (τ₀ / 2)) (fun x => (advectShell φ hφ b ζ : Space → Space) (simCoord μ x))
  have hev : (fun τ => -((μ ^ (-(1 / 4 : ℝ))) • heat (μ * τ - μ * (τ₀ / 2)) x)) =ᶠ[𝓝 τ₀]
      (fun τ => lambdaTorus φ hφ b μ τ ζ) := by
    filter_upwards [Ici_mem_nhds (half_lt_self hτ₀')] with τ hτ
    rw [lambdaTorus_eq_heat φ hφ b hμ (half_pos hτ₀') hτ]
  refine ContinuousAt.congr ?_ hev
  have hpos : 0 < μ * τ₀ - μ * (τ₀ / 2) := by nlinarith
  have hc : ContinuousAt (fun t => heat t x) (μ * τ₀ - μ * (τ₀ / 2)) :=
    (heat_continuousOn x).continuousAt (Ici_mem_nhds hpos)
  have hl : ContinuousAt (fun τ : ℝ => μ * τ - μ * (τ₀ / 2)) τ₀ := by fun_prop
  exact ((hc.comp_of_eq hl rfl).const_smul (μ ^ (-(1 / 4 : ℝ)))).neg

set_option maxHeartbeats 2000000 in
/-- If six statements on the torus hold, component `n` of `(torusLambda A ∘ torusRestrict) g` is
`2 pieceBil` at the torus piece `n` of `A`, applied to `g n`. Precisely, it is `2 • (stepFrame hK
μₙ).pieceBil (1 - lam) (A.torusPiece μₙ n) (g n)` with `μₙ = stepScale T lam n`, for `0 < T ≤ 1`,
`0 < lam < 1`, `b > 0` and `√T b ≤ 1/8`. The statements are `TorusFactor`, `SeqOpSpec`,
`PieceCompSpec`, `PieceConvSpec`, `PieceOperatorStatement` and `KernelSharpBound`; a bound
`CΛ τ^{-3/4} ‖embedX φ‖ ‖ζ‖` for `lambdaTorus` and a bound `CA` for the fields and weights of `A`
are also assumed. -/
theorem chain_apply (hF : TorusFactor) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hV : PieceConvSpec) (hP : PieceOperatorStatement) (hK : KernelSharpBound) {T lam b : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (A : Approximant (1 - lam) b)
    (hlt : lam < 1) (hb : 0 < b) (hTb : Real.sqrt T * b ≤ 1 / 8) (CΛ : ℝ) (hCΛ0 : 0 ≤ CΛ)
    (hCΛ : ∀ (φ : Space → Space) (hφ : IsTestField φ) (b μ τ : ℝ), IsShellScale μ b →
      0 < τ → μ * τ ≤ 1 → ∀ ζ : ShellData,
        ‖lambdaTorus φ hφ b μ τ ζ‖ ≤ CΛ * τ ^ (-(3 / 4 : ℝ)) * ‖Freq.embedX φ‖ * ‖ζ‖)
    (CA : ℝ) (hCA : ∀ n l, ‖Freq.embedX (A.field n l)‖ ≤ CA ∧ ‖A.weight n l‖ ≤ CA) :
    ∀ g n, ((torusLambda A T lam).comp (torusRestrict (1 - lam) b T lam)) g n =
      ((2 : ℝ) • (stepFrame hK (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1 n)).pieceBil (1 - lam)
          (A.torusPiece (stepScale T lam n) n)) (g n) := by
  have hCb0 : 0 ≤ max CA 0 := le_max_right _ _
  have hL0 : 0 < 1 - lam := by linarith
  have hL1 : 1 - lam ≤ 1 := by linarith
  have hq : 0 ≤ (1 - lam) ^ (1 / 4 : ℝ) := rpow_nonneg hL0.le _
  have hsh := isShellScale_step hT hT1 hl hl1 hb hTb
  have hC0 : 0 ≤ CΛ * max CA 0 := mul_nonneg hCΛ0 hCb0
  have hΛb : ∀ n l τ, 0 < τ → τ ≤ 1 →
      ‖lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ‖ ≤
        CΛ * max CA 0 * τ ^ (-(3 / 4 : ℝ)) := by
    intro n l τ hτ hτ1
    have hr : 0 ≤ τ ^ (-(3 / 4 : ℝ)) := rpow_nonneg hτ.le _
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hr) fun ζ => ?_
    have h1 := hCΛ _ (A.isTest n l) b _ τ (hsh n) hτ
      ((mul_le_of_le_one_left hτ.le (stepScale_le_one hT1 hl hl1 n)).trans hτ1) ζ
    have h2 : ‖Freq.embedX (A.field n l)‖ ≤ max CA 0 := (hCA n l).1.trans (le_max_left _ _)
    calc _ ≤ _ := h1
      _ ≤ CΛ * τ ^ (-(3 / 4 : ℝ)) * max CA 0 * ‖ζ‖ := by
          gcongr
      _ = _ := by ring
  have hPC := fun n l => hV ShellData V (1 - lam)
    (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ) (A.weight n l)
    (CΛ * max CA 0) hL0 hL1 hC0 (hΛb n l)
    (fun ζ => lambdaTorus_continuousOn _ _ _ (stepScale_pos hT hl n) ζ)
  have hBn : ∀ n, ‖∑ l, pieceConv (1 - lam)
      (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ) (A.weight n l)‖ ≤
        A.terms * (4 * (CΛ * max CA 0) * (1 - lam) ^ (1 / 4 : ℝ) * max CA 0) := by
    intro n
    calc _ ≤ ∑ l, ‖pieceConv (1 - lam)
          (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ)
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
  have hRb : ∀ n, ‖pieceComp (1 - lam) (restrictTorus (stepScale T lam n) b)‖ ≤
      restrictTorusFun_bound.choose := fun n =>
    (hC _ _ _ _ hL0.le).2.trans (LinearMap.mkContinuous_norm_le _ hCr0 _)
  have hTR := (hS (Piece V (1 - lam)) (Piece ShellData (1 - lam)) _ _ hRb hCr0).1
  intro g n
  refine ContinuousMap.ext fun s => ?_
  rw [ContinuousLinearMap.comp_apply]
  unfold torusLambda torusRestrict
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
  have hpc : extendPiece (pieceComp (1 - lam) (restrictTorus (stepScale T lam n) b) (g n)) σ =
      restrictTorus (stepScale T lam n) b (extendPiece (g n) σ) := by
    rw [extend_eq hL0.le, extend_eq hL0.le, (hC _ _ _ _ hL0.le).1]
  rw [hpc, ← hF _ (A.isTest n l) b _ (hsh n) (A.support n l) _ hτ]
  show _ = (2 : ℝ) • (((stepScale T lam n) ^ (3 / 4 : ℝ)) • kernel (stepScale T lam n * ((s : ℝ) - σ)))
    (extendPiece (weightedPiece (A.weight n l)
      ((stepScale T lam n ^ (1 / 4 : ℝ)) • toV (transplantField (stepScale T lam n) (A.field n l)))) σ)
    (extendPiece (g n) σ)
  rw [extend_eq hL0.le (weightedPiece _ _), extend_eq hL0.le (A.weight n l)]
  simp only [weightedPiece, ContinuousMap.coe_mk, map_smul, smul_apply, smul_smul]
  congr 1
  ring

end ChainTorus.Internal

open ChainTorus.Internal in
/-- `TorusFactor`, `TorusLambdaBound`, `SeqOpSpec`, `PieceCompSpec`, `PieceConvSpec` and
`PieceOperatorStatement` imply `TorusChainEq`. `TorusChainEq` says that `chainOp torusShift
(torusSeed Jt) (torusLambda A T lam) torusRestrict` equals `torusOp` at `Jt` and at the pieces
`A.torusPiece (stepScale T lam n) n`. It is for `0 < T ≤ 1`, `0 < lam < 1`, `b > 0` with
`√T b ≤ 1/8`, every `θ`, every `Jt` and every approximant `A`, and it takes the kernel bound
`KernelSharpBound` as an argument. -/
theorem torusChainEq (hF : TorusFactor) (hL : TorusLambdaBound) (hS : SeqOpSpec) (hC : PieceCompSpec)
    (hV : PieceConvSpec) (hP : PieceOperatorStatement) : TorusChainEq := by
  intro hK T lam θ b hT hT1 hl hl1 E _ _ Jt A hlt hb hTb
  have key : (torusLambda A T lam).comp (torusRestrict (1 - lam) b T lam) =
      seqOp fun n => (2 : ℝ) • (stepFrame hK (stepScale T lam n) (stepScale_pos hT hl n)
        (stepScale_le_one hT1 hl hl1 n)).pieceBil (1 - lam) (A.torusPiece (stepScale T lam n) n) :=
    (seqOp_eq_of _ _ (chain_apply hF hS hC hV hP hK hT hT1 hl hl1 A hlt hb hTb hL.choose
      hL.choose_spec.1 hL.choose_spec.2 A.bound.choose A.bound.choose_spec)).symm
  simp only [chainOp, torusOp, key]

end Breakdown.Periodic
