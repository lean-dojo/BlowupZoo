/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepCompare
public import NavierStokes.Unforced.Torus.SeqOps
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# The matrix entries of the linearized problem on the whole space, in closed form

## Motivation

After the reduction to shell data, the operator `restrict ∘ (1 - shift)⁻¹ ∘ Lambda` is a
lower triangular matrix. To compare the torus with `ℝ³` one needs each entry as an explicit
integral. This module computes the entries on `ℝ³` for the fractional heat flow, the
proposition `FracR3EntryFormula`. It serves the analogue with fractional dissipation of the
comparison step of the torus chain (question `unforced`).

## The idea

The entry `fracR3Entry` is the source produced on step `m` by the shell data `ζ_m`, carried
through `j` shift steps and restricted to the ball of radius `b`. On step `m` the source at
the time `s` is `∑ₗ ∫ wₗ(σ) fracLambdaR3 α φₗ b (s - σ) ζ_m(σ) dσ` over `[0, s]`, with
`fracLambdaR3 α φ b τ ζ = -fracHeatSolenoidal α τ (advectShell φ b ζ)`. For `j ≥ 1` the closed
form of the shift chain applies a dilation by `λʲ` and a heat operator to the end value of
the source. The heat operator moves inside the integral and adds to the time of
`fracHeatSolenoidal` (`FracHeatSolenoidalShift`). The entry is `θ^(-j)` times the sum over
`l` of the integrals of
`wₗ(σ) restrictR3 b (fracDilX α (λʲ) (-fracHeatSolenoidal α (1 - σ - λʲ (1 - s)) (…)))`, over
`[0, s]` for `j = 0` and over the whole step for `j ≥ 1`.

## Main results

* **all** `Breakdown.Periodic.fracR3EntryFormula`: for `α > 1` the proposition
  `FracR3EntryFormula α` holds, for a scaled framework with the fractional operators,
  `P > 0`, `k > 0`, step length at most `1/2`, `θ > 0`, `b > 0` and every approximant.
  Hypotheses: `FracR3ChainFormula α`, `FracR3LambdaFormula α`, `FracHeatSolenoidalShift α`,
  `FracHeatSolenoidalContinuous α`, `FracR3LambdaBound α`.
* **all** `Breakdown.Periodic.FracCompareEntryR3.Internal.succ_entry`: the formula for
  `j = i + 1 ≥ 1`, for a piece `y` whose end value is the source integral over the whole
  step.
* **general lemma** `Breakdown.Periodic.FracCompareEntryR3.Internal.map_lambda_sum`: a bounded
  linear map commutes with the sum over `l` and the time integral of the source.
* **general lemma** `Breakdown.Periodic.FracCompareEntryR3.Internal.integrand_intervalIntegrable`:
  the integrand `σ ↦ w(σ) fracLambdaR3 α φ b (u - σ) ζ(σ)` is integrable on `[0, u]` for
  `0 ≤ u ≤ 1`.
* **general lemma** `Breakdown.Periodic.FracCompareEntryR3.Internal.lambda_opNorm_le`,
  `Breakdown.Periodic.lambda_cont` (in `NavierStokes.Unforced.Frac.StTorusShell`): the bound `C
  ‖embedX φ‖ τ^(-3/4)` of the operator norm for `0 < τ ≤ 1`, and continuity in `τ`.
* and 4 further lemmas.

## Relations

The entries and the statement are in `NavierStokes.Unforced.Frac.StTorusStepCompare`. The
hypotheses are proved in `NavierStokes.Unforced.Frac.TorusCompareChain`,
`NavierStokes.Unforced.Frac.TorusCompareLambda`,
`NavierStokes.Unforced.Frac.TorusCompareHeatSolenoidal`,
`NavierStokes.Unforced.Frac.TorusHeatSolenoidalCont` and
`NavierStokes.Unforced.Frac.TorusShellR3`. `NavierStokes.Unforced.Frac.TorusCompareWindow`
uses the formula, through `NavierStokes.Unforced.Frac.TorusBlowupExports`.

## What stays open

Nothing inside the module: the formula is an identity, given five propositions that other
modules prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace FracCompareEntryR3.Internal

theorem lambda_apply (α : ℝ) (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ) (ζ : ShellData) :
    fracLambdaR3 α φ hφ b τ ζ = -(Freq.fracHeatSolenoidal α τ (advectShell φ hφ b ζ)) := by
  simp only [fracLambdaR3, neg_apply, ContinuousLinearMap.comp_apply]

theorem lambda_opNorm_le (α : ℝ) (hα : 1 < α) (hB : FracR3LambdaBound α) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ), 0 < τ → τ ≤ 1 →
      ‖fracLambdaR3 α φ hφ b τ‖ ≤ C * ‖Freq.embedX φ‖ * τ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hB
  refine ⟨C, hC, fun φ hφ b τ hτ hτ1 => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (Real.rpow_nonneg hτ.le _)) fun ζ => ?_
  have hr := rpow_neg_three_div_le_rpow_neg hα hτ hτ1
  have hCφ : 0 ≤ C * ‖Freq.embedX φ‖ := mul_nonneg hC (norm_nonneg _)
  calc ‖fracLambdaR3 α φ hφ b τ ζ‖ ≤ C * τ ^ (-(3 / (4 * α))) * ‖Freq.embedX φ‖ * ‖ζ‖ :=
        h φ hφ b τ hτ ζ
    _ = C * ‖Freq.embedX φ‖ * τ ^ (-(3 / (4 * α))) * ‖ζ‖ := by ring
    _ ≤ C * ‖Freq.embedX φ‖ * τ ^ (-(3 / 4 : ℝ)) * ‖ζ‖ := by
        gcongr

theorem integrand_intervalIntegrable (α : ℝ) (hα : 1 < α) (hC : FracHeatSolenoidalContinuous α)
    (hB : FracR3LambdaBound α) {L : ℝ}
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) (w : C(Icc (0 : ℝ) L, ℝ))
    (ζ : Piece ShellData L) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    IntervalIntegrable (fun σ => extendPiece w σ • fracLambdaR3 α φ hφ b (u - σ) (extendPiece ζ σ))
      volume 0 u := by
  obtain ⟨C, hC0, hCb⟩ := lambda_opNorm_le α hα hB
  have h := SeqOps.Internal.convKernel_integrable (fun τ => fracLambdaR3 α φ hφ b τ) w
    (C := C * ‖Freq.embedX φ‖) (mul_nonneg hC0 (norm_nonneg _))
    (fun τ hτ hτ1 => hCb φ hφ b τ hτ hτ1) (lambda_cont hC φ hφ b) ζ u hu hu1
  have h2 := (h.comp_sub_left u).symm
  simp only [sub_self, sub_zero] at h2
  simp only [SeqOps.Internal.convKernel, sub_sub_cancel] at h2
  exact h2

theorem map_lambda_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (α : ℝ) (hα : 1 < α) (hC : FracHeatSolenoidalContinuous α) (hB : FracR3LambdaBound α) {L b : ℝ}
    (A : Approximant L b) (ζ : ShellSeq L) (m : ℕ) (M : Freq.X →L[ℝ] E) {u : ℝ} (hu : 0 ≤ u)
    (hu1 : u ≤ 1) :
    M (∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        fracLambdaR3 α (A.field m l) (A.isTest m l) b (u - σ) (extendPiece (ζ m) σ)) =
      ∑ l, ∫ σ in (0 : ℝ)..u, extendPiece (A.weight m l) σ •
        M (fracLambdaR3 α (A.field m l) (A.isTest m l) b (u - σ) (extendPiece (ζ m) σ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm M
    (integrand_intervalIntegrable α hα hC hB _ _ b _ _ hu hu1)]
  simp only [map_smul]

set_option maxHeartbeats 400000 in
theorem succ_entry (α : ℝ) (hα : 1 < α) (hCh : FracR3ChainFormula α) (hS : FracHeatSolenoidalShift α)
    (hC : FracHeatSolenoidalContinuous α) (hB : FracR3LambdaBound α)
    (F : ScaledMildFramework Freq.X (dilExponent α)) (hG : F.G = Freq.fracHeatX α)
    (hD : F.D = Freq.fracDilX α)
    (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b) (hP : 0 < P)
    (hk : 0 < k) (hL0 : 0 < MildFramework.stepLength P k) (hL1 : MildFramework.stepLength P k ≤ 1)
    (ζ : ShellSeq (MildFramework.stepLength P k)) (m i : ℕ)
    (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) (y : Piece Freq.X (MildFramework.stepLength P k))
    (hy : y ⟨MildFramework.stepLength P k, hL0.le, le_rfl⟩ =
        ∑ l, ∫ σ in (0 : ℝ)..MildFramework.stepLength P k, extendPiece (A.weight m l) σ •
          fracLambdaR3 α (A.field m l) (A.isTest m l) b (MildFramework.stepLength P k - σ)
            (extendPiece (ζ m) σ)) :
    restrictR3 b (shiftChain (fracR3Step F P k θ) m (m + i + 1) y s) = (θ⁻¹) ^ (i + 1) • ∑ l,
        ∫ σ in (0 : ℝ)..MildFramework.stepLength P k,
          extendPiece (A.weight m l) σ • restrictR3 b (Freq.fracDilX α (Real.exp (-(P / k)) ^ (i + 1))
            (-(Freq.fracHeatSolenoidal α (1 - σ - Real.exp (-(P / k)) ^ (i + 1) * (1 - s))
              (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ))))) := by
  have hlam0 : 0 < Real.exp (-(P / k)) := Real.exp_pos _
  have hlam1 : Real.exp (-(P / k)) ≤ 1 := by
    have : 0 < MildFramework.stepLength P k := hL0
    simp only [MildFramework.stepLength] at this
    linarith
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have ht0 : 0 ≤ Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
      Real.exp (-(P / k)) ^ (i + 1) := by
    have h1 : Real.exp (-(P / k)) ^ (i + 1) ≤ Real.exp (-(P / k)) :=
      pow_le_of_le_one hlam0.le hlam1 (Nat.succ_ne_zero i)
    have h2 : 0 ≤ Real.exp (-(P / k)) ^ (i + 1) * s := mul_nonneg (pow_nonneg hlam0.le _) hs0
    linarith
  have heq : ∀ σ : ℝ, Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
      Real.exp (-(P / k)) ^ (i + 1) + (MildFramework.stepLength P k - σ) =
        1 - σ - Real.exp (-(P / k)) ^ (i + 1) * (1 - s) := by
    intro σ
    simp only [MildFramework.stepLength]
    ring
  rw [hCh F hG hD P k θ hP hk y m i s, (restrictR3 b).map_smul, pieceEnd_eq hL0.le, hy]
  refine congrArg (fun v => (θ⁻¹) ^ (i + 1) • v) ?_
  rw [show ∀ x, restrictR3 b (Freq.fracDilX α (Real.exp (-(P / k)) ^ (i + 1))
      (Freq.fracHeatX α (Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
        Real.exp (-(P / k)) ^ (i + 1)) x)) =
      ((restrictR3 b).comp ((Freq.fracDilX α (Real.exp (-(P / k)) ^ (i + 1))).comp
        (Freq.fracHeatX α (Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
          Real.exp (-(P / k)) ^ (i + 1))))) x from fun _ => rfl,
    map_lambda_sum α hα hC hB A ζ m _ hL0.le hL1]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hne : ∀ᵐ σ ∂(volume : Measure ℝ), σ ≠ MildFramework.stepLength P k := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton, measure_singleton]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with σ hσL hσ
  rw [Set.uIoc_of_le hL0.le] at hσ
  have hσ2 : σ < MildFramework.stepLength P k := lt_of_le_of_ne hσ.2 hσL
  have e1 : Freq.fracHeatX α (Real.exp (-(P / k)) ^ (i + 1) * s + Real.exp (-(P / k)) -
      Real.exp (-(P / k)) ^ (i + 1)) (fracLambdaR3 α (A.field m l) (A.isTest m l) b
        (MildFramework.stepLength P k - σ) (extendPiece (ζ m) σ)) =
      -(Freq.fracHeatSolenoidal α (1 - σ - Real.exp (-(P / k)) ^ (i + 1) * (1 - s))
        (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ))) := by
    rw [lambda_apply, ContinuousLinearMap.map_neg, hS _ _ ht0 (sub_pos.2 hσ2), heq]
  exact congrArg (fun v => extendPiece (A.weight m l) σ • restrictR3 b
    (Freq.fracDilX α (Real.exp (-(P / k)) ^ (i + 1)) v)) e1

end FracCompareEntryR3.Internal

set_option maxHeartbeats 400000 in
open FracCompareEntryR3.Internal in
theorem fracR3EntryFormula (α : ℝ) (hα : 1 < α) (hCh : FracR3ChainFormula α)
    (hL : FracR3LambdaFormula α) (hS : FracHeatSolenoidalShift α) (hC : FracHeatSolenoidalContinuous α)
    (hB : FracR3LambdaBound α) : FracR3EntryFormula α := by
  intro F _hK hG hD P k θ b A hP hk hL2 _hθ _hb ζ m j s
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hlam1 : Real.exp (-(P / k)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos hP hk'))
  have hL0 : 0 < MildFramework.stepLength P k := by
    show 0 < 1 - Real.exp (-(P / k))
    linarith
  have hL1 : MildFramework.stepLength P k ≤ 1 := by linarith
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2.trans hL1
  rcases j with _ | i
  · have hD1 : Freq.fracDilX α 1 = ContinuousLinearMap.id ℝ Freq.X := hD ▸ F.D_one
    rw [Nat.add_zero, fracR3Entry, shiftChain_self]
    simp only [pow_zero, one_smul, one_mul, ↓reduceIte]
    rw [ContinuousLinearMap.id_apply, hL _ b A hL0 hL1 ζ m s,
      map_lambda_sum α hα hC hB A ζ m (restrictR3 b) hs0 hs1]
    refine Finset.sum_congr rfl fun l _ => intervalIntegral.integral_congr fun σ _ => ?_
    simp only [hD1, ContinuousLinearMap.id_apply, lambda_apply]
    rw [show (1 : ℝ) - σ - (1 - s) = s - σ by ring]
  · show restrictR3 b (shiftChain (fracR3Step F P k θ) m (m + i + 1) (fracR3Lambda α A ζ m) s) = _
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact succ_entry α hα hCh hS hC hB F hG hD P k θ b A hP hk hL0 hL1 ζ m i s _
      (hL _ b A hL0 hL1 ζ m _)

end Breakdown.Periodic
