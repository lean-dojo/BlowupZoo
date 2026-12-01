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
import PDE.Analysis.Scalar.ElementaryBounds
import PDE.Analysis.Calculus.Prod.ParameterDerivative
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# The time derivative term of the energy identity vanishes over a period

The identity at a fixed time contains the term `(1/P) ∫ ∇∂_σ v : ∇v`, and its integral over a period
is zero, because `∇∂_σ v : ∇v = ½ ∂_σ |∇v|²` and `∇v` has period one in time.
`Breakdown.Coercive.SmoothEnergyIdentityInternal.time_term_zero` states it for a smooth perturbation
`v`: `∫₀¹ ∫ timePair v σ y dy dσ = 0`, where `timePair v` is `∇∂_σ v : ∇v`. The companion
`time_integrable` gives the integrability in time of the space integral.
`Breakdown.Coercive.energyIdentitySmoothHolds_proof` uses both.

## Motivation

The identity at a fixed time contains the term `(1/P) ∫ ∇∂_σ v : ∇v`. The energy identity over
one period has no such term. This module proves that its integral over a period is zero. It
serves the coercive estimate of a certificate (question `unforced`). The chains coercive and
cell reach it.

## The idea

At each point, `∇∂_σ v : ∇v = ½ ∂_σ |∇v|²`. For a function `g` of class `C¹` on `ℝ` with
`g(1) = g(0)`, `∫₀¹ g' g = 0`. Applied to each entry of `∇v(·, y)`, which has period one in
time, this gives `∫₀¹ timePair v σ y dσ = 0` at every `y`. The function `timePair` is bounded
by `3 (‖∇∂_σ v‖² + ‖∇v‖²)`, which is integrable over one period for a smooth perturbation. So
the theorem of Fubini exchanges the two integrals.

## Main results

* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.time_term_zero`: for a smooth
  perturbation `v`, `∫₀¹ ∫ timePair v σ y dy dσ = 0`.
* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.time_integrable`: the function
  `σ ↦ ∫ timePair v σ y dy` is integrable on `[0, 1]`.
* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.Time.slice_time_zero`: for a smooth
  perturbation and every `y`, `∫₀¹ timePair v σ y dσ = 0`.
* **all** `Breakdown.Coercive.SmoothEnergyIdentityInternal.Time.joint_integrable`: `timePair v`
  is integrable on `[0, 1] × ℝ³`.
* **general lemma** `Breakdown.Coercive.SmoothEnergyIdentityInternal.Time.pair_bound`: for linear
  maps `A`, `B` of `ℝ³`, `|Σ_j ⟨A e_j, B e_j⟩| ≤ 3 (‖A‖² + ‖B‖²)`.

There are 5 further lemmas on the smoothness and continuity of the time derivative.

## Relations

`Breakdown.Coercive.SmoothEnergyIdentityInternal.timePair` is defined in
`NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityDefs`. The two main results are used
by `Breakdown.Coercive.energyIdentitySmoothHolds_proof` and in
`NavierStokes.Unforced.Cert.ExtendedCoerciveEnergyIdentity`.

The module uses the shared lemmas `PDE.Analysis.integral_Icc_deriv_mul_self_eq_zero` of
`PDE.Analysis.MeasureTheory.IntervalIntegral`.

## What stays open

Nothing: the statements hold for every smooth perturbation.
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

namespace Time

theorem sq_integrable (f : ℝ → Space → (Space →L[ℝ] Space))
    (hc : Continuous (fun z : ℝ × Space => f z.1 z.2))
    (hf : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖f σ y‖ ^ 2)) < ⊤) :
    Integrable (fun z : ℝ × Space => ‖f z.1 z.2‖ ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  have hm : Continuous (fun z : ℝ × Space => ‖f z.1 z.2‖ ^ 2) := hc.norm.pow 2
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => by positivity))]
  rw [lintegral_prod _ hm.measurable.ennreal_ofReal.aemeasurable]
  exact hf

theorem time_field_smooth (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (fun z : ℝ × Space => v z.1 z.2) (z.1, z.2) (1, 0)) :=
  (hv.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem time_field_eq (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (σ : ℝ) :
    (fun x => deriv (fun s => v s x) σ) =
      fun x => fderiv ℝ (fun z : ℝ × Space => v z.1 z.2) (σ, x) (1, 0) := by
  funext x
  exact PDE.Analysis.deriv_parameter_eq ((hv.smooth.differentiable (by simp)) (σ, x))

theorem time_grad_continuous (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    Continuous (fun z : ℝ × Space => fderiv ℝ (fun x => deriv (fun s => v s x) z.1) z.2) := by
  have e : (fun z : ℝ × Space => fderiv ℝ (fun x => deriv (fun s => v s x) z.1) z.2) =
      fun z : ℝ × Space => fderiv ℝ
        ((fun s x => fderiv ℝ (fun z : ℝ × Space => v z.1 z.2) (s, x) (1, 0)) z.1) z.2 := by
    funext z
    rw [time_field_eq P v hv z.1]
  rw [e]
  exact (joint_partial (fun s x => fderiv ℝ (fun z : ℝ × Space => v z.1 z.2) (s, x) (1, 0))
    (time_field_smooth P v hv) (m := ∞) (n := ∞) (by simp) (by simp)).continuous

/-- For linear maps `A`, `B` of `ℝ³`, `|Σ_j ⟨A e_j, B e_j⟩| ≤ 3 (‖A‖² + ‖B‖²)`. -/
theorem pair_bound (A B : Space →L[ℝ] Space) :
    |∑ j : Fin 3, inner ℝ (A (unitVector j)) (B (unitVector j))| ≤ 3 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  have hj : ∀ j : Fin 3, ‖unitVector j‖ = 1 := fun j => by simp [unitVector]
  calc |∑ j : Fin 3, inner ℝ (A (unitVector j)) (B (unitVector j))|
      ≤ ∑ j : Fin 3, |inner ℝ (A (unitVector j)) (B (unitVector j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have h1 := A.le_opNorm (unitVector j)
        have h2 := B.le_opNorm (unitVector j)
        rw [hj, mul_one] at h1 h2
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
    _ = 3 * (‖A‖ * ‖B‖) := by simp
    _ ≤ 3 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
        have ha := norm_nonneg A
        have hb := norm_nonneg B
        nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

/-- For a smooth perturbation `v`, `timePair v` is integrable on `[0, 1] × ℝ³`. -/
theorem joint_integrable (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    Integrable (fun z : ℝ × Space => timePair v z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  have cA := time_grad_continuous P v hv
  have cB := gradSlice_continuous P v hv
  have iA : Integrable (fun z : ℝ × Space => ‖fderiv ℝ (fun x => deriv (fun s => v s x) z.1) z.2‖ ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    refine sq_integrable (fun σ y => fderiv ℝ (fun x => deriv (fun s => v s x) σ) y) cA ?_
    have h := hv.time_derivatives_finite 1 le_rfl
    simp only [periodLIntegral, norm_iteratedFDeriv_one] at h
    exact h
  have iB : Integrable (fun z : ℝ × Space => ‖fderiv ℝ (v z.1) z.2‖ ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    refine sq_integrable (fun σ y => fderiv ℝ (v σ) y) cB ?_
    have h := hv.derivatives_finite 1 le_rfl
    simp only [periodLIntegral, norm_iteratedFDeriv_one] at h
    exact h
  have hm : Continuous (fun z : ℝ × Space => timePair v z.1 z.2) := by
    unfold timePair
    exact continuous_finsetSum _ (fun j _ =>
      (cA.clm_apply continuous_const).inner (cB.clm_apply continuous_const))
  refine ((iA.add iB).const_mul 3).mono' hm.aestronglyMeasurable (ae_of_all _ (fun z => ?_))
  rw [Real.norm_eq_abs]
  exact pair_bound _ _

/-- For a smooth perturbation `v` and every `y`, `∫₀¹ timePair v σ y dσ = 0`. -/
theorem slice_time_zero (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) (y : Space) :
    ∫ σ in Set.Icc (0 : ℝ) 1, timePair v σ y = 0 := by
  have hd : Differentiable ℝ (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.differentiable (by simp)
  have hVi : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : ℝ × Space => v z.1 z.2 i) := fun i => by
    have h := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hv.smooth
    exact h
  have hg : ∀ i j : Fin 3, ContDiff ℝ 1 (fun s => fderiv ℝ (fun x => v s x i) y (unitVector j)) := by
    intro i j
    have h := ((joint_partial (fun s x => v s x i) (hVi i) (m := ∞) (n := ∞) (by simp) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := y)))).clm_apply (contDiff_const (c := unitVector j))
    exact h.of_le (by simp)
  have hτ : ∀ σ, Differentiable ℝ (fun x => deriv (fun s => v s x) σ) := by
    intro σ
    rw [time_field_eq P v hv σ]
    exact ((time_field_smooth P v hv).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hdv : ∀ σ, Differentiable ℝ (v σ) := fun σ =>
    (hv.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have dcomp : ∀ σ x (i : Fin 3), deriv (fun s => v s x) σ i = deriv (fun s => v s x i) σ := by
    intro σ x i
    have h := time_hasDeriv v hd σ x
    have h' := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt σ h
    simp only [Function.comp_def] at h'
    rw [h.deriv]
    exact h'.deriv.symm
  have hpt : ∀ σ, timePair v σ y = ∑ j : Fin 3, ∑ i : Fin 3,
      deriv (fun s => fderiv ℝ (fun x => v s x i) y (unitVector j)) σ *
        fderiv ℝ (fun x => v σ x i) y (unitVector j) := by
    intro σ
    unfold timePair
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    · rw [← PDE.Analysis.fderiv_coordinate (hτ σ y) i]
      rw [show (fun x => deriv (fun s => v s x) σ i) = fun x => deriv (fun s => v s x i) σ from
        funext fun x => dcomp σ x i]
      exact mixed_partial (fun s x => v s x i) (hVi i) σ y j
    · exact (PDE.Analysis.fderiv_coordinate (hdv σ y) i (unitVector j)).symm
  have hI : ∀ i j : Fin 3, IntegrableOn (fun σ => deriv (fun s => fderiv ℝ (fun x => v s x i) y
      (unitVector j)) σ * fderiv ℝ (fun x => v σ x i) y (unitVector j)) (Set.Icc (0 : ℝ) 1) := by
    intro i j
    exact (((hg i j).continuous_deriv (by norm_num)).mul (hg i j).continuous).integrableOn_Icc
  have hp : ∀ i j : Fin 3, fderiv ℝ (fun x => v 1 x i) y (unitVector j) =
      fderiv ℝ (fun x => v 0 x i) y (unitVector j) := by
    intro i j
    have e : (fun x => v 1 x i) = fun x => v 0 x i := funext fun x => by
      have := hv.periodic 0 x
      rw [zero_add] at this
      rw [this]
    rw [e]
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hI i j))]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [integral_finsetSum _ (fun i _ => hI i j)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact integral_Icc_deriv_mul_self_eq_zero (fun s => fderiv ℝ (fun x => v s x i) y (unitVector j)) (hg i j) (hp i j)

end Time

/-- For a smooth perturbation `v`, `∫₀¹ ∫ timePair v σ y dy dσ = 0`. -/
theorem time_term_zero (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, timePair v σ y = 0 := by
  rw [integral_integral_swap (f := fun σ y => timePair v σ y) (Time.joint_integrable P v hv)]
  simp [Time.slice_time_zero P v hv]

/-- For a smooth perturbation `v`, the function `σ ↦ ∫ timePair v σ y dy` is integrable on `[0, 1]`.
-/
theorem time_integrable (P : ℝ) (v : ℝ → Space → Space) (hv : IsSmoothPerturbation P v) :
    IntegrableOn (fun σ => ∫ y, timePair v σ y) (Set.Icc (0 : ℝ) 1) :=
  (Time.joint_integrable P v hv).integral_prod_left

end SmoothEnergyIdentityInternal

end Coercive

end Breakdown
