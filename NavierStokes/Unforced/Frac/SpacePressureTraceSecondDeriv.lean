/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace

/-!
# The Poisson equation of the pressure of a forced solution

## Motivation

The identification of the pressure starts from the equation that the pressure of a smooth
solution satisfies pointwise. With a force in the momentum equation this equation is
unchanged if the force is divergence free. This module proves it. It serves the uniqueness
of smooth solutions in the analogue with fractional dissipation on `ℝ³`
(question `unforced`).

## The idea

Take the divergence of `∂ₜv + (v·∇)v + F = -∇q`. The divergence of `∂ₜv` is the time
derivative of `div v = 0`, by the symmetry of mixed derivatives of a smooth function of
`(t, x)`. The force is divergence free by the definition of a forced solution. Since `v` is
divergence free, `(v·∇)vᵢ = ∑ⱼ ∂ⱼ(vᵢ vⱼ)`, so the divergence of the advection term is
`∑ᵢⱼ ∂ᵢ∂ⱼ(vᵢ vⱼ)`. The divergence of `∇q` is the sum of the second partial derivatives of `q`.

## Main results

* **all** `Breakdown.forcedScalarTraceSecondDeriv`: `ForcedScalarTraceSecondDerivStatement`:
  for a forced solution `(v, q, F)` on `[0, T]`, `0 < t < T` and every `x`,
  `FundSol.scalarSumSecondPartials (q t) x = -∑ᵢⱼ FundSol.secondPartial (vᵢ vⱼ) i j x`.

The other 16 public declarations are rules for `dirPartial` (smoothness, sums, products,
iteration) and for derivatives of components, slices and compositions with linear maps.

## Relations

`Breakdown.ForcedScalarTraceSecondDerivStatement` is defined in
`NavierStokes.Unforced.Frac.StSpace`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.forcedPressureMollify_of`.

The module uses the shared lemmas `Breakdown.dirDeriv` of `NavierStokes.Unforced.Space.Calculus`.

The module uses the shared lemmas `Breakdown.FundSol.sum_dirDeriv_advectionAt` and
`Breakdown.FundSol.scalarSumSecondPartials_eq_sum_dirDeriv` of
`NavierStokes.Unforced.Uniqueness.FundSolDefs`, and `Breakdown.sum_dirDeriv_timeDeriv_eq_zero` of
`NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing: the equation is proved for every forced solution.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracInternal.SpacePressureTraceSecondDeriv

lemma dirPartial_neg_sub_sub {f g h : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (a : Space) :
    dirDeriv a (fun y => -f y - g y - h y) x =
      -dirDeriv a f x - dirDeriv a g x - dirDeriv a h x := by
  unfold dirDeriv
  have hd : HasFDerivAt (fun y => -f y - g y - h y)
      (-fderiv ℝ f x - fderiv ℝ g x - fderiv ℝ h x) x :=
    (hf.hasFDerivAt.neg.sub hg.hasFDerivAt).sub hh.hasFDerivAt
  rw [hd.fderiv]
  rfl

end FracInternal.SpacePressureTraceSecondDeriv

open FracInternal.SpacePressureTraceSecondDeriv in
theorem forcedScalarTraceSecondDeriv : ForcedScalarTraceSecondDerivStatement := by
  intro T v q F hv t ht x
  have hopen : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hsub : Ioo 0 T ×ˢ (univ : Set Space) ⊆ Icc 0 T ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  have hFat : ∀ τ ∈ Ioo 0 T, ∀ y, ContDiffAt ℝ ∞ (fun z : ℝ × Space => v z.1 z.2) (τ, y) :=
    fun τ hτ y => (hv.smooth_velocity.mono hsub).contDiffAt (hopen.mem_nhds ⟨hτ, mem_univ y⟩)
  have hQat : ∀ τ ∈ Ioo 0 T, ∀ y, ContDiffAt ℝ ∞ (fun z : ℝ × Space => q z.1 z.2) (τ, y) :=
    fun τ hτ y => (hv.smooth_pressure.mono hsub).contDiffAt (hopen.mem_nhds ⟨hτ, mem_univ y⟩)
  have hw : ContDiff ℝ ∞ (v t) := contDiff_iff_contDiffAt.2 fun y =>
    (hFat t ht y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hp : ContDiff ℝ ∞ (q t) := contDiff_iff_contDiffAt.2 fun y =>
    (hQat t ht y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hf : ContDiff ℝ ∞ (F t) := hv.force_smooth t ht
  have hdiv : ∀ y, divergenceAt (v t) y = 0 := hv.incompressible t (Ioo_subset_Icc_self ht)
  obtain ⟨hDd, hDz⟩ := sum_dirDeriv_timeDeriv_eq_zero (F := fun z : ℝ × Space => v z.1 z.2) hFat
    (fun τ hτ y => hv.incompressible τ (Ioo_subset_Icc_self hτ) y) ht x
  have hmom : ∀ i, (fun y => gradientAt (q t) y i) =
      fun y => -F t y i - advectionAt (v t) y i - deriv (fun τ => v τ y) t i := by
    intro i
    funext y
    have h := hv.momentum t ht y
    have h' : gradientAt (q t) y =
        -F t y - advectionAt (v t) y - deriv (fun τ => v τ y) t := by
      have h2 := congrArg Neg.neg h
      rw [neg_neg] at h2
      rw [← h2]
      abel
    rw [h']
    rfl
  have hFd : ∀ i, DifferentiableAt ℝ (fun y => F t y i) x := fun i =>
    (coord_smooth hf i).differentiable (by simp) x
  have hAd : ∀ i, DifferentiableAt ℝ (fun y => advectionAt (v t) y i) x := by
    intro i
    rw [advectionAt_component_of_divergence_free hw hdiv i]
    exact (ContDiff.sum fun j _ => contDiff_dirDeriv
      ((coord_smooth hw i).mul (coord_smooth hw j)) _).differentiable (by simp) x
  have hFz : ∑ i, dirDeriv (unitVector i) (fun y => F t y i) x = 0 := by
    rw [← divergenceAt_eq_sum_dirDeriv hf]
    exact hv.force_div t ht x
  rw [FundSol.scalarSumSecondPartials_eq_sum_dirDeriv hp]
  simp only [hmom]
  rw [Finset.sum_congr rfl fun i _ => dirPartial_neg_sub_sub (hFd i) (hAd i) (hDd i) (unitVector i)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hFz,
    FundSol.sum_dirDeriv_advectionAt hw hdiv, hDz]
  ring

end Breakdown
