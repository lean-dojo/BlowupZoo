/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.DecayPressureParts
public import NavierStokes.Unforced.FracCert.WeakRegular
public import NavierStokes.Unforced.Uniqueness.FundSolEnergyAux
public import NavierStokes.Unforced.Frac.RegPowerPhysCurve
import PDE.Analysis.Complex.Definitions

/-!
# The Poisson equation of the pressure of a rotating profile

## Motivation

The decay of the pressure compares an arbitrary smooth pressure `P` of the profile equation
with a model pressure. For that `P` must solve `ΔP = -div((V·∇)V)`. This module derives the
Poisson equation from the profile equation, and shows that `(-Δ)^α V` is divergence free. It
serves the analogue with fractional dissipation of the step "a weak profile is a profile"
(question `unforced`).

## The idea

Take the divergence of the profile equation
`(1 - 1/(2α)) V + (1/(2α)) (y·∇)V + a ((e₃×y)·∇V - e₃×V) + (-Δ)^α V + (V·∇)V + ∇P = 0`.
Since `div V = 0`, the terms `V` and `(y·∇)V` have zero divergence. The two rotation terms
cancel, because the trace of `L ∘ J` equals the trace of `J ∘ L` for the axial turn `J`. The
field `(-Δ)^α V` is the inverse Fourier transform of `(2π|ξ|)^(2α) c(ξ)` with
`ξ·c(ξ) = 0`, so it is divergence free. What remains is `div((V·∇)V) + ΔP = 0`.

## Main results

* **all** `Breakdown.FracCert.residualDivergence_of`: the proposition
  `ResidualDivergenceStatement`: for `1 < α < 5/4`, a weak rotating profile `U` with all
  moments and `ProfileDecay α U`, every smooth `P` with zero residual
  `rotatingProfileResidual α a 1 (profileField U) P` satisfies `ΔP = -div((V·∇)V)` at every
  point, `V = profileField U`. Hypotheses: `PowerDivergenceFreeStatement`,
  `PowerDecayStatement`, `SymbolL1OfMomentsStatement`, `FieldSmoothOfMomentsStatement`.
* **all** `Breakdown.FracCert.powerDivergenceFree_of`: the proposition
  `PowerDivergenceFreeStatement`: under the same conditions on `U`, the divergence of
  `fractionalPowerAt α (profileField U)` is zero at every point. Hypothesis:
  `SymbolL1OfMomentsStatement`.
* **all** `Breakdown.FracCert.DecayPressureDiv.trace_of_residual`: for smooth `V` and `P`
  with `div V = 0`, with `(-Δ)^α V` differentiable and divergence free and with zero
  residual, `ΔP = -div((V·∇)V)` at every point.

The module also has seven private declarations: the trace and the axial turn as continuous
linear maps, and the identity of the two traces.

## Relations

The two statements are defined in `NavierStokes.Unforced.FracCert.DecayPressureParts`. The
symbol of the fractional power comes from `Breakdown.SmoothFlow.powerPhysPower_of`.
`NavierStokes.Unforced.FracCert.Main` closes the hypotheses
(`Breakdown.SteadyCert.ChainInternal.residualDivergence_holds`) and passes the result to
`Breakdown.FracCert.pressureDecay_of_parts`;
`NavierStokes.Unforced.FracCert.DecayPressureTrace` uses `trace_eq_div_grad`.

The module uses the shared lemmas
`Breakdown.FundSol.scalarSumSecondPartials_eq_divergenceAt_gradientAt` of
`NavierStokes.Unforced.Uniqueness.FundSolDefs`.

## What stays open

Nothing inside the module. The decay of the fractional power, which gives its
differentiability, is a hypothesis here, proved in `NavierStokes.Unforced.FracCert.DecayPower`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert.DecayPressureDiv

open Breakdown.Freq Breakdown.FundSol Breakdown.FundSol.Internal

private def traceL : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Space (unitVector i))

private theorem traceL_apply (L : Space →L[ℝ] Space) :
    traceL L = ∑ i : Fin 3, L (unitVector i) i := by
  simp [traceL]

private theorem div_eq (f : Space → Space) (x : Space) :
    divergenceAt f x = traceL (fderiv ℝ f x) := by
  rw [traceL_apply]; rfl

private def turnL : Space →L[ℝ] Space :=
  (-(EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ)).smulRight (unitVector 0) +
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 1)

private theorem turnL_eq (w : Space) : turnL w = (-(w 1)) • unitVector 0 + (w 0) • unitVector 1 := by
  simp [turnL]

private theorem turnL_apply (y : Space) : turnL y = axialTurn y := by
  rw [turnL_eq]
  ext i
  fin_cases i <;> simp [axialTurn, unitVector]

private theorem trace_comm_turn (L : Space →L[ℝ] Space) :
    traceL (L.comp turnL) = traceL (turnL.comp L) := by
  rw [traceL_apply, traceL_apply]
  simp only [Fin.sum_univ_three, ContinuousLinearMap.comp_apply, turnL_eq]
  simp [unitVector]
  ring

theorem trace_of_residual {α a : ℝ} {V : Space → Space} {P : Space → ℝ} (hV : ContDiff ℝ ∞ V)
    (hP : ContDiff ℝ ∞ P) (hF : Differentiable ℝ (fractionalPowerAt α V))
    (hdivV : ∀ y, divergenceAt V y = 0) (hdivF : ∀ y, divergenceAt (fractionalPowerAt α V) y = 0)
    (hres : ∀ y, rotatingProfileResidual α a 1 V P y = 0) (y : Space) :
    scalarSumSecondPartials P y = -divergenceAt (advectionAt V) y := by
  have hVd : Differentiable ℝ V := hV.differentiable (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ V) := (contDiff_infty_iff_fderiv.1 hV).2
  have hDd : Differentiable ℝ (fderiv ℝ V) := hD.differentiable (by simp)
  have hsymm : ∀ v w : Space, fderiv ℝ (fderiv ℝ V) y v w = fderiv ℝ (fderiv ℝ V) y w v :=
    hV.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  have hdivd : ∀ v, traceL (fderiv ℝ (fderiv ℝ V) y v) = 0 := by
    have hz : (fun x => traceL (fderiv ℝ V x)) = fun _ => (0 : ℝ) :=
      funext fun x => by rw [← div_eq]; exact hdivV x
    have hh : HasFDerivAt (fun x => traceL (fderiv ℝ V x)) (traceL.comp (fderiv ℝ (fderiv ℝ V) y)) y :=
      traceL.hasFDerivAt.comp y (hDd y).hasFDerivAt
    rw [hz] at hh
    have hu := (hasFDerivAt_const (0 : ℝ) y).unique hh
    intro v
    have := congrArg (fun L : Space →L[ℝ] ℝ => L v) hu
    simpa using this.symm
  have hflip : ∀ w : Space, traceL ((fderiv ℝ (fderiv ℝ V) y).flip w) = 0 := by
    intro w
    have e : (fderiv ℝ (fderiv ℝ V) y).flip w = fderiv ℝ (fderiv ℝ V) y w := by
      ext1 v
      simp only [ContinuousLinearMap.flip_apply]
      exact hsymm v w
    rw [e]; exact hdivd w
  have hA1 : HasFDerivAt (fun x => fderiv ℝ V x x)
      ((fderiv ℝ V y).comp (ContinuousLinearMap.id ℝ Space) + (fderiv ℝ (fderiv ℝ V) y).flip y) y :=
    (hDd y).hasFDerivAt.clm_apply (hasFDerivAt_id y)
  have hA2 : HasFDerivAt (fun x => fderiv ℝ V x (turnL x))
      ((fderiv ℝ V y).comp turnL + (fderiv ℝ (fderiv ℝ V) y).flip (turnL y)) y :=
    (hDd y).hasFDerivAt.clm_apply turnL.hasFDerivAt
  have hA3 : HasFDerivAt (fun x => turnL (V x)) (turnL.comp (fderiv ℝ V y)) y :=
    turnL.hasFDerivAt.comp y (hVd y).hasFDerivAt
  have hA5 : HasFDerivAt (fun x => fderiv ℝ V x (V x)) (fderiv ℝ (advectionAt V) y) y :=
    ((hDd y).clm_apply (hVd y)).hasFDerivAt
  have hG := (((((hVd y).hasFDerivAt.const_smul (1 - 1 / (2 * α))).add
    (hA1.const_smul (1 / (2 * α)))).add ((hA2.sub hA3).const_smul a)).add
    ((hF y).hasFDerivAt.const_smul (1 : ℝ))).add hA5
  have hgrad : gradientAt P = fun x => -((1 - 1 / (2 * α)) • V x + (1 / (2 * α)) • fderiv ℝ V x x
      + a • (fderiv ℝ V x (turnL x) - turnL (V x)) + (1 : ℝ) • fractionalPowerAt α V x
      + fderiv ℝ V x (V x)) := by
    funext x
    have h := hres x
    unfold rotatingProfileResidual at h
    simp only [← turnL_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  have hN := hG.neg.congr_of_eventuallyEq (f₁ := gradientAt P)
    (Filter.Eventually.of_forall fun x => by rw [hgrad]; rfl)
  rw [FundSol.scalarSumSecondPartials_eq_divergenceAt_gradientAt hP y, div_eq, hN.fderiv, div_eq (advectionAt V)]
  simp only [map_neg, map_add, map_sub, map_smul, smul_eq_mul, hflip]
  have h1 : traceL (fderiv ℝ V y) = 0 := by rw [← div_eq]; exact hdivV y
  have h2 : traceL (fderiv ℝ (fractionalPowerAt α V) y) = 0 := by rw [← div_eq]; exact hdivF y
  have h3 : traceL ((fderiv ℝ V y).comp (ContinuousLinearMap.id ℝ Space)) = 0 := by
    rw [ContinuousLinearMap.comp_id]; exact h1
  rw [h1, h2, h3, trace_comm_turn]
  ring

end Breakdown.FracCert.DecayPressureDiv

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.FracCert.DecayPressureDiv

theorem residualDivergence_of (hPow : PowerDivergenceFreeStatement) (h2 : PowerDecayStatement)
    (h3 : SymbolL1OfMomentsStatement) (h4 : FieldSmoothOfMomentsStatement) :
    ResidualDivergenceStatement := by
  intro α hα1 hα2 a U hU hM hD P hP hres y
  have hwm := (h3 U hM).1
  have hphys := WeakRegularInternal.physField_clean U
  have hV : ContDiff ℝ ∞ (profileField U) := by
    unfold profileField
    rw [← hphys]
    exact (h4 _ (WeakRegularInternal.moments_clean U hwm) (WeakRegularInternal.cleanSymbol_conjSym _)).1
  have hdivV : ∀ y, divergenceAt (profileField U) y = 0 := by
    intro y
    unfold profileField
    rw [← hphys]
    exact Breakdown.SmoothFlow.divergenceAt_physField (WeakRegularInternal.memLp_clean U hwm 1)
      (WeakRegularInternal.cleanSymbol_div _) y
  have hF : Differentiable ℝ (fractionalPowerAt α (profileField U)) :=
    ((h2 α hα1 hα2 a U hU hM hD).1).differentiable (by simp)
  exact trace_of_residual hV hP hF hdivV (hPow α hα1 hα2 a U hU hM hD) hres y

open Breakdown.SmoothFlow in
theorem powerDivergenceFree_of (h3 : SymbolL1OfMomentsStatement) : PowerDivergenceFreeStatement := by
  intro α hα1 hα2 a U hU hM hD y
  have hwm := (h3 U hM).1
  have hF : fractionalPowerAt α (profileField U) =
      physField (powerSymbol α (WeakRegularInternal.cleanSymbol (symbolX U))) := by
    funext x
    unfold profileField
    rw [← WeakRegularInternal.physField_clean U]
    exact powerPhysPower_of α hα1 (by linarith)
      (Periodic.planeWaveEigen_of α hα1 (by linarith) (symbolScalar normalizer) normalizer) _
      (WeakRegularInternal.memLp_clean U hwm 3) x
  rw [hF]
  refine divergenceAt_physField (PowerInternal.memLp_powerSymbol' (by linarith) (by linarith)
    (WeakRegularInternal.memLp_clean U hwm (1 + 3))) (fun ξ => ?_) y
  have h0 := WeakRegularInternal.cleanSymbol_div (symbolX U) ξ
  have e : ∑ i, ((ξ i : ℝ) : ℂ) * ((((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) : ℂ) •
      WeakRegularInternal.cleanSymbol (symbolX U) ξ) i =
      (((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) : ℂ) *
        ∑ i, ((ξ i : ℝ) : ℂ) * WeakRegularInternal.cleanSymbol (symbolX U) ξ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  unfold powerSymbol
  rw [e, h0, mul_zero]

end Breakdown.FracCert
