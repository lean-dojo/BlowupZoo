/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityDefs
import PDE.Analysis.Scalar.AbsMul
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Scalar.Sums

/-!
# The right side of the energy identity is integrable in time

The energy identity integrates over one period, so the space integral of
`|∇ω|² + ¼ |ω|² + stretchForm`, with `ω = curl v`, has to be an integrable function of the time.
`Breakdown.Coercive.SmoothEnergyIdentityInternal.rest_integrable` proves this on `[0, 1]` for a
smooth perturbation `v` and a profile `W` of class `C²` with `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for
`j ≤ 2`. The integrand is bounded by a combination of `‖∇²v‖²`, `‖∇v‖²` and `|v|²/(1 + |y|)²`.
`Breakdown.Coercive.energyIdentitySmoothHolds_proof` uses the result.

## Motivation

After the identity at a fixed time, the energy identity integrates over one period. For
this the space integral of `|∇ω|² + ¼ |ω|² + stretchForm` must be an integrable function of
the time. This module proves it for a smooth perturbation. It serves the coercive estimate
of a certificate (question `unforced`). The chains coercive and cell reach it.

## The idea

With `ω = curl v`, the functions `|∇ω|²` and `|ω|²` are bounded by multiples of `‖∇²v‖²` and
`‖∇v‖²`. The stretch form is bounded by a multiple of `‖∇v‖² ‖∇W‖ + ‖∇²W‖ |v| ‖∇v‖`. The decay of
the profile gives `‖∇W‖ ≤ D` and `‖∇²W‖ ≤ D/(1 + |y|)`. So the integrand is bounded by a
combination of `‖∇²v‖²`, `‖∇v‖²` and `|v|²/(1 + |y|)²`. These are continuous with finite integral
over one period, so they are integrable on `[0, 1] × ℝ³`, and the theorem of Fubini gives the
integrability in time of the space integral.

## Main results

* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.rest_integrable`: for a profile `W`
  of class `C²` with `‖∇ʲW‖ ≤ D/(1 + |y|)^(j+1)` for `j ≤ 2` and a smooth perturbation `v`, the
  function `σ ↦ ∫ (|∇ω|² + ¼ |ω|² + stretchForm W v ∇v) dy` is integrable on `[0, 1]`.
* **general lemma** `Breakdown.Coercive.SmoothEnergyIdentityInternal.Rest.stretch_le`: a bound of
  the absolute value of the stretch form at a point by the norms of `∇v`, `∇W`, `∇²W` and `v`.
* **general lemma** `Breakdown.Coercive.SmoothEnergyIdentityInternal.Rest.joint_integrable`: a
  continuous nonnegative `f(σ, y)` with finite integral over one period is integrable on
  `[0, 1] × ℝ³`.

There are 10 further lemmas on entries of linear maps and on real inequalities.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityDefs`. The main
result is used by `Breakdown.Coercive.energyIdentitySmoothHolds_proof`. The pointwise bound
and the integrability lemma are used in
`NavierStokes.Unforced.Cert.CoerciveSmoothDensityIntegrable`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityEnergy` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityEnergy`.

The module uses the shared lemmas `Breakdown.Coercive.EnergyIdentityInternal.curl_norm_le` of
`NavierStokes.Unforced.Cert.CoerciveEnergyIdentityTools`, `Breakdown.matNorm_le` and
`Breakdown.matSq_nonneg` of `NavierStokes.Unforced.Cert.StatementLemmas`, and
`Breakdown.norm_iter_two` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

Nothing: the statements hold for every smooth perturbation and every profile with the stated
decay.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEnergyIdentityInternal

open EnergyIdentityInternal

namespace Rest

theorem vortGrad_le (H : Space →L[ℝ] Space →L[ℝ] Space) (j m : Fin 3) :
    |vortGrad H j m| ≤ 3 * (3 * (1 * ‖H‖)) := by
  unfold vortGrad
  exact abs_sum_fin_three_le _ _ (fun a => abs_sum_fin_three_le _ _ (fun b => PDE.Analysis.abs_mul_le_of_le (abs_alternatingSymbol_le _ _ _) (apply2_le _ _ _ _)))

theorem curl_coord_le (G : Space →L[ℝ] Space) (i : Fin 3) :
    |curlVec G i| ≤ ‖curlCLM‖ * ‖G‖ := by
  refine (Breakdown.coord_abs_le _ i).trans ?_
  rw [← curlCLM_apply]
  exact curlCLM.le_opNorm G

/-- A bound of the absolute value of the stretch form at a point by the norms of `∇v`, `∇W`, `∇²W`
and `v`. With `G`, `dW`, `hW` and `u` in their places, it is at most
`9 c² ‖G‖² ‖dW‖ + (81 c + 729/2) ‖u‖ ‖hW‖ ‖G‖`, where `c = ‖curlCLM‖`. -/
theorem stretch_le (G dW : Space →L[ℝ] Space) (hW : Space →L[ℝ] Space →L[ℝ] Space) (u : Space) :
    |-(∑ i : Fin 3, ∑ j : Fin 3, curlVec G i
      * ((dW (unitVector j) i + dW (unitVector i) j) / 2) * curlVec G j)
    + ∑ j : Fin 3, (∑ m : Fin 3, u m * vortGrad hW j m) * curlVec G j
    + (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
        alternatingSymbol i m l * vortGrad hW j m * G (unitVector j) i * u l|
      ≤ 3 * (3 * (‖curlCLM‖ * ‖G‖ * ‖dW‖ * (‖curlCLM‖ * ‖G‖)))
        + 3 * (3 * (‖u‖ * (3 * (3 * (1 * ‖hW‖)))) * (‖curlCLM‖ * ‖G‖))
        + (1 / 2 : ℝ) * (3 * (3 * (3 * (3 * (1 * (3 * (3 * (1 * ‖hW‖))) * ‖G‖ * ‖u‖))))) := by
  have hS : ∀ i j : Fin 3, |(dW (unitVector j) i + dW (unitVector i) j) / 2| ≤ ‖dW‖ := by
    intro i j
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_le (dW (unitVector j) i) (dW (unitVector i) j)
    linarith [entry_abs_le dW j i, entry_abs_le dW i j]
  have t1 : |∑ i : Fin 3, ∑ j : Fin 3, curlVec G i
      * ((dW (unitVector j) i + dW (unitVector i) j) / 2) * curlVec G j|
      ≤ 3 * (3 * (‖curlCLM‖ * ‖G‖ * ‖dW‖ * (‖curlCLM‖ * ‖G‖))) :=
    abs_sum_fin_three_le _ _ (fun i => abs_sum_fin_three_le _ _ (fun j =>
      PDE.Analysis.abs_mul_le_of_le (PDE.Analysis.abs_mul_le_of_le (curl_coord_le G i) (hS i j)) (curl_coord_le G j)))
  have t2 : |∑ j : Fin 3, (∑ m : Fin 3, u m * vortGrad hW j m) * curlVec G j|
      ≤ 3 * (3 * (‖u‖ * (3 * (3 * (1 * ‖hW‖)))) * (‖curlCLM‖ * ‖G‖)) :=
    abs_sum_fin_three_le _ _ (fun j => PDE.Analysis.abs_mul_le_of_le (abs_sum_fin_three_le _ _ (fun m => PDE.Analysis.abs_mul_le_of_le (Breakdown.coord_abs_le u m) (vortGrad_le hW j m)))
      (curl_coord_le G j))
  have t3 : |(1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
        alternatingSymbol i m l * vortGrad hW j m * G (unitVector j) i * u l|
      ≤ (1 / 2 : ℝ) * (3 * (3 * (3 * (3 * (1 * (3 * (3 * (1 * ‖hW‖))) * ‖G‖ * ‖u‖))))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact abs_sum_fin_three_le _ _ (fun i => abs_sum_fin_three_le _ _ (fun m => abs_sum_fin_three_le _ _ (fun l => abs_sum_fin_three_le _ _ (fun j =>
      PDE.Analysis.abs_mul_le_of_le (PDE.Analysis.abs_mul_le_of_le (PDE.Analysis.abs_mul_le_of_le (abs_alternatingSymbol_le i m l) (vortGrad_le hW j m)) (entry_abs_le G j i)) (Breakdown.coord_abs_le u l)))))
  have := abs_add_le (-(∑ i : Fin 3, ∑ j : Fin 3, curlVec G i
      * ((dW (unitVector j) i + dW (unitVector i) j) / 2) * curlVec G j)
    + ∑ j : Fin 3, (∑ m : Fin 3, u m * vortGrad hW j m) * curlVec G j)
    ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
        alternatingSymbol i m l * vortGrad hW j m * G (unitVector j) i * u l)
  have := abs_add_le (-(∑ i : Fin 3, ∑ j : Fin 3, curlVec G i
      * ((dW (unitVector j) i + dW (unitVector i) j) / 2) * curlVec G j))
    (∑ j : Fin 3, (∑ m : Fin 3, u m * vortGrad hW j m) * curlVec G j)
  rw [abs_neg] at this
  linarith

/-- A continuous nonnegative `f(σ, y)` with finite integral over one period is integrable on
`[0, 1] × ℝ³`. -/
theorem joint_integrable (f : ℝ → Space → ℝ) (hc : Continuous (fun z : ℝ × Space => f z.1 z.2))
    (h0 : ∀ σ y, 0 ≤ f σ y) (hf : periodLIntegral f < ⊤) :
    Integrable (fun z : ℝ × Space => f z.1 z.2) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine (lintegral_prod (fun a : ℝ × Space => ‖f a.1 a.2‖ₑ)
    (continuous_eNorm.comp hc).measurable.aemeasurable).trans_lt ?_
  have e : ∀ σ y, ‖f σ y‖ₑ = ENNReal.ofReal (f σ y) := fun σ y => by
    rw [← ofReal_norm, Real.norm_of_nonneg (h0 σ y)]
  dsimp only
  simp only [e]
  exact hf

end Rest

open Rest in
theorem rest_integrable (P : ℝ) (W v : ℝ → Space → Space)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdec : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hv : IsSmoothPerturbation P v) :
    IntegrableOn (fun σ => ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
        + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchForm W v (gradField v) σ y))
      (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨D, hD⟩ := hWdec
  have hD0 : 0 ≤ D := by
    have := hD 0 0 0 (by norm_num)
    simp at this
    exact (norm_nonneg _).trans this
  have h0 := hv.smooth
  have j1 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
    joint_partial v h0 (by simp) (by simp)
  have j2 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (fun x => fderiv ℝ (v z.1) x) z.2) :=
    joint_partial (fun σ x => fderiv ℝ (v σ) x) j1 (by simp) (by simp)
  have j3 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (fun x => curlCLM (fderiv ℝ (v z.1) x)) z.2) :=
    joint_partial (fun σ x => curlCLM (fderiv ℝ (v σ) x)) (curlCLM.contDiff.comp j1) (by simp) (by simp)
  have c0 : Continuous (fun z : ℝ × Space => v z.1 z.2) := h0.continuous
  have c1 := j1.continuous
  have c2 := j2.continuous
  have c3 := j3.continuous
  obtain ⟨w0, w1, w2⟩ := joint_continuous_weight hW
  have i0 := joint_integrable (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2)
    (by
      refine Continuous.div ((continuous_norm.comp c0).pow 2)
        ((continuous_const.add (continuous_norm.comp continuous_snd)).pow 2) (fun z => by positivity))
    (fun σ y => by positivity) hv.weighted_finite
  have e1 : (fun σ y => ‖iteratedFDeriv ℝ 1 (v σ) y‖ ^ 2) = fun σ y => ‖fderiv ℝ (v σ) y‖ ^ 2 := by
    funext σ y
    rw [norm_iteratedFDeriv_one]
  have e2 : (fun σ y => ‖iteratedFDeriv ℝ 2 (v σ) y‖ ^ 2) =
      fun σ y => ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2 := by
    funext σ y
    rw [norm_iter_two]
  have p1 := hv.derivatives_finite 1 le_rfl
  have p2 := hv.derivatives_finite 2 (by norm_num)
  rw [e1] at p1
  rw [e2] at p2
  have i1 := joint_integrable (fun σ y => ‖fderiv ℝ (v σ) y‖ ^ 2) ((continuous_norm.comp c1).pow 2)
    (fun σ y => by positivity) p1
  have i2 := joint_integrable (fun σ y => ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2)
    ((continuous_norm.comp c2).pow 2) (fun σ y => by positivity) p2
  have hM0 : 0 ≤ 81 * ‖curlCLM‖ + 729 / 2 := by positivity
  have hdv : ∀ σ y, fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y =
      curlCLM.comp (fderiv ℝ (fun x => fderiv ℝ (v σ) x) y) := by
    intro σ y
    have hd : DifferentiableAt ℝ (fun x => fderiv ℝ (v σ) x) y := by
      have hs : ContDiff ℝ ∞ (v σ) := h0.comp (contDiff_const.prodMk contDiff_id)
      exact ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
    exact fderiv_clm_left curlCLM hd
  refine Integrable.integral_prod_left (f := fun z : ℝ × Space =>
    matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v z.1) x)) z.2)
      + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v z.1) z.2)‖ ^ 2 + stretchForm W v (gradField v) z.1 z.2) ?_
  refine Integrable.mono' (((i2.const_mul (3 * ‖curlCLM‖ ^ 2)).add
    (i1.const_mul (‖curlCLM‖ ^ 2 / 4 + 9 * ‖curlCLM‖ ^ 2 * D + (81 * ‖curlCLM‖ + 729 / 2) * D / 2))).add
    (i0.const_mul ((81 * ‖curlCLM‖ + 729 / 2) * D / 2))) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    simp only [matSq, stretchForm, vortGrad, gradField, ← curlCLM_apply]
    fun_prop
  · refine Eventually.of_forall (fun z => ?_)
    obtain ⟨σ, y⟩ := z
    simp only
    have hWσ1 := hD σ y 1 (by norm_num)
    have hWσ2 := hD σ y 2 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hWσ1
    rw [norm_iter_two] at hWσ2
    have hy1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have dWle : ‖fderiv ℝ (W σ) y‖ ≤ D := by
      refine hWσ1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (1 + ‖y‖) ^ (1 + 1) := one_le_pow₀ hy1
      nlinarith
    have hWle : ‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ * ‖v σ y‖ ≤ D * (‖v σ y‖ / (1 + ‖y‖)) := by
      have h3 : ‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ ≤ D / (1 + ‖y‖) := by
        refine hWσ2.trans ?_
        apply div_le_div_of_nonneg_left hD0 (by positivity)
        calc 1 + ‖y‖ = (1 + ‖y‖) ^ 1 := (pow_one _).symm
          _ ≤ (1 + ‖y‖) ^ (2 + 1) := pow_le_pow_right₀ hy1 (by norm_num)
      calc ‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ * ‖v σ y‖
          ≤ D / (1 + ‖y‖) * ‖v σ y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ = D * (‖v σ y‖ / (1 + ‖y‖)) := by ring
    have hst : |stretchForm W v (gradField v) σ y| ≤
        3 * (3 * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖ * ‖fderiv ℝ (W σ) y‖ * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖)))
          + (81 * ‖curlCLM‖ + 729 / 2) * (‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ * ‖v σ y‖)
            * ‖fderiv ℝ (v σ) y‖ :=
      (stretch_le (fderiv ℝ (v σ) y) (fderiv ℝ (W σ) y) (fderiv ℝ (fun x => fderiv ℝ (W σ) x) y)
        (v σ y)).trans (le_of_eq (by ring))
    have hfr : matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y) ≤
        3 * ‖curlCLM‖ ^ 2 * ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2 := by
      rw [hdv]
      refine (matNorm_le _).trans ?_
      have h1 := ContinuousLinearMap.opNorm_comp_le curlCLM (fderiv ℝ (fun x => fderiv ℝ (v σ) x) y)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      linarith
    have hcu : ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 ≤ ‖curlCLM‖ ^ 2 * ‖fderiv ℝ (v σ) y‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (EnergyIdentityInternal.curl_norm_le (fderiv ℝ (v σ) y)) 2
      rwa [mul_pow] at h2
    rw [Real.norm_eq_abs]
    refine (abs_add_quarter_mul_add_le hD0 hM0 (norm_nonneg _)
      (Breakdown.matSq_nonneg _) hfr (by positivity) hcu hst dWle hWle).trans (le_of_eq ?_)
    rw [div_pow]
    rfl

end SmoothEnergyIdentityInternal

end Coercive

end Breakdown
