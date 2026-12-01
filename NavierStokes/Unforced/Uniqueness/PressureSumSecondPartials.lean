/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.EnergyDefs
import PDE.Analysis.Calculus.FDeriv

/-!
# The Laplacian of the pressure of a smooth solution

Taking the divergence of the momentum equation `∂ₜv + (v·∇)v = Δv - ∇q` of a divergence-free
velocity gives the equation that the pressure satisfies. The main result is
`Breakdown.scalarSumSecondPartials_pressure`: for a solution `(v, q)` on `[0, T]`, every `0 < t < T`
and every `x`, `Δq(t)(x) = -∑ᵢⱼ ∂ᵢ∂ⱼ (vᵢ(t) vⱼ(t))(x)`.
`NavierStokes.Unforced.Uniqueness.PressureMollify` uses the equation to integrate by parts against
the pressure.

## Motivation

To express the pressure through the velocity one needs the equation that the pressure
satisfies (question `unforced`). This module derives it from the momentum equation, for the
uniqueness step of the chain `space`.

## The idea

Take the divergence of `∂ₜv + (v·∇)v = Δv - ∇q`. The velocity is divergence free at all
times, so the divergence of `∂ₜv` and of `Δv` vanish; derivatives in space and time of the
smooth velocity commute. The divergence of the advection term is `∑ᵢⱼ ∂ᵢ∂ⱼ (vᵢ vⱼ)`, again
because `div v = 0`. What remains is `Δq = -∑ᵢⱼ ∂ᵢ∂ⱼ (vᵢ vⱼ)`.

## Main results

* **all** `Breakdown.scalarSumSecondPartials_pressure`: for a solution `(v, q)` on `[0, T]`,
  every `0 < t < T` and every `x`, `Δq(t)(x) = -∑ᵢⱼ ∂ᵢ∂ⱼ (vᵢ(t) vⱼ(t))(x)`.

The module has no other public declaration; twenty-five private lemmas set up partial
derivatives along coordinate directions and differentiate each term of the equation.

## Relations

The module uses `Breakdown.IsSolutionOn` of `NavierStokes.Unforced.Uniqueness.Basic` and the
second partial derivatives of `NavierStokes.Unforced.Uniqueness.FundSolDefs`, through
`NavierStokes.Unforced.Uniqueness.EnergyDefs`. `Breakdown.pressureDefect_mollify` of
`NavierStokes.Unforced.Uniqueness.PressureMollify` uses the equation.

## What stays open

Nothing: the equation holds for every solution in the sense of `Breakdown.IsSolutionOn`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma partialAlong_const (c : ℝ) (a : Space) : dirDeriv a (fun _ => c) = fun _ => 0 := by
  funext z
  simp [dirDeriv]


private lemma partialAlong_partialAlong_component {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (i : Fin 3) (a b y : Space) :
    dirDeriv a (dirDeriv b (fun z => w z i)) y = fderiv ℝ (fderiv ℝ w) y a b i := by
  have hfun : dirDeriv b (fun z => w z i) =
      fun z => ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space b)) (fderiv ℝ w z) := by
    funext z
    rw [dirDeriv_component hw]
    rfl
  rw [hfun]
  have hd : DifferentiableAt ℝ (fderiv ℝ w) y :=
    (hw.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).differentiable (by simp) y
  exact fderiv_clm_comp_apply _ hd a

private lemma sumSecondPartials_component {w : Space → Space} (hw : ContDiff ℝ ∞ w) (i : Fin 3) :
    (fun y => sumSecondPartialsAt w y i) =
      fun y => ∑ k, dirDeriv (unitVector k) (dirDeriv (unitVector k) (fun z => w z i)) y := by
  funext y
  simp only [partialAlong_partialAlong_component hw, sumSecondPartialsAt, iteratedFDeriv_two_apply]
  simp

private lemma sumSecondPartials_term {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ y, divergenceAt w y = 0) (x : Space) :
    ∑ i, dirDeriv (unitVector i) (fun y => sumSecondPartialsAt w y i) x = 0 := by
  have hdivf : (fun y => ∑ i, dirDeriv (unitVector i) (fun z => w z i) y) = fun _ => 0 := by
    funext y
    rw [← divergenceAt_eq_sum_dirDeriv hw, hdiv]
  have hsm : ∀ i, ContDiff ℝ ∞ (dirDeriv (unitVector i) (fun z => w z i)) :=
    fun i => contDiff_dirDeriv (coord_smooth hw i) _
  have hk : ∀ k, dirDeriv (unitVector k) (dirDeriv (unitVector k)
      (fun y => ∑ i, dirDeriv (unitVector i) (fun z => w z i) y)) x = 0 := by
    intro k
    rw [hdivf, partialAlong_const, partialAlong_const]
  have hk' : ∀ k, dirDeriv (unitVector k) (dirDeriv (unitVector k)
      (fun y => ∑ i, dirDeriv (unitVector i) (fun z => w z i) y)) x =
      ∑ i, dirDeriv (unitVector i) (dirDeriv (unitVector k)
        (dirDeriv (unitVector k) (fun z => w z i))) x := by
    intro k
    rw [dirDeriv_sum hsm, dirDeriv_sum (fun i => contDiff_dirDeriv (hsm i) _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dirDeriv_dirDeriv_comm (coord_smooth hw i) (unitVector k) (unitVector i),
      dirDeriv_dirDeriv_comm (contDiff_dirDeriv (coord_smooth hw i) _) (unitVector k) (unitVector i)]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [sumSecondPartials_component hw i,
      dirDeriv_sum (fun k => contDiff_dirDeriv (contDiff_dirDeriv (coord_smooth hw i) _) _)]]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← hk' k, hk k]


private lemma partialAlong_sub_sub {f g h : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (a : Space) :
    dirDeriv a (fun y => f y - g y - h y) x =
      dirDeriv a f x - dirDeriv a g x - dirDeriv a h x := by
  unfold dirDeriv
  rw [fderiv_fun_sub (hf.fun_sub hg) hh, fderiv_fun_sub hf hg]
  rfl

/-- The pressure of a smooth solution satisfies `Δq = -∑ᵢⱼ ∂ᵢ∂ⱼ (vᵢ vⱼ)` at every interior time.
That is, for a solution `(v, q)` on `[0, T]`, `0 < t < T` and every `x`,
`FundSol.scalarSumSecondPartials (q t) x = -∑ i, ∑ j, FundSol.secondPartial (fun y => v t y i * v t
y j) i j x`. The proof takes the divergence of the momentum equation: the divergences of `Δv` and of
`∂ₜv` vanish because `div v = 0` at all times, and the divergence of the advection term is
`∑ᵢⱼ ∂ᵢ∂ⱼ (vᵢ vⱼ)`. -/
theorem scalarSumSecondPartials_pressure {T : ℝ} {v : ℝ → Space → Space} {q : ℝ → Space → ℝ}
    (hv : IsSolutionOn T v q) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    FundSol.scalarSumSecondPartials (q t) x =
      -∑ i, ∑ j, FundSol.secondPartial (fun y => v t y i * v t y j) i j x := by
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
  have hdiv : ∀ y, divergenceAt (v t) y = 0 := hv.incompressible t (Ioo_subset_Icc_self ht)
  obtain ⟨hDd, hDz⟩ := sum_dirDeriv_timeDeriv_eq_zero (F := fun z : ℝ × Space => v z.1 z.2) hFat
    (fun τ hτ y => hv.incompressible τ (Ioo_subset_Icc_self hτ) y) ht x
  have hmom : ∀ i, (fun y => gradientAt (q t) y i) =
      fun y => sumSecondPartialsAt (v t) y i - advectionAt (v t) y i - deriv (fun τ => v τ y) t i := by
    intro i
    funext y
    have h := hv.momentum t ht y
    have h' : gradientAt (q t) y =
        sumSecondPartialsAt (v t) y - advectionAt (v t) y - deriv (fun τ => v τ y) t := by
      rw [← sub_eq_zero, ← sub_eq_zero.2 h]
      abel
    rw [h']
    rfl
  have hLd : ∀ i, DifferentiableAt ℝ (fun y => sumSecondPartialsAt (v t) y i) x := by
    intro i
    rw [sumSecondPartials_component hw i]
    exact (ContDiff.sum fun k _ => contDiff_dirDeriv
      (contDiff_dirDeriv (coord_smooth hw i) _) _).differentiable (by simp) x
  have hAd : ∀ i, DifferentiableAt ℝ (fun y => advectionAt (v t) y i) x := by
    intro i
    rw [advectionAt_component_of_divergence_free hw hdiv i]
    exact (ContDiff.sum fun j _ => contDiff_dirDeriv
      ((coord_smooth hw i).mul (coord_smooth hw j)) _).differentiable (by simp) x
  rw [FundSol.scalarSumSecondPartials_eq_sum_dirDeriv hp]
  simp only [hmom]
  rw [Finset.sum_congr rfl fun i _ => partialAlong_sub_sub (hLd i) (hAd i) (hDd i) (unitVector i)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sumSecondPartials_term hw hdiv, FundSol.sum_dirDeriv_advectionAt hw hdiv,
    hDz]
  ring

end Breakdown
