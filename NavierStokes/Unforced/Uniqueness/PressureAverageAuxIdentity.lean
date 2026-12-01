/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.PressureMollifyAux
public import NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# The momentum equation tested against a compactly supported field

## Motivation

The time average of the pressure defect is controlled through the momentum equation. What
does the equation say after it is paired with a compactly supported field and the pressure
is replaced by the defect? (question `unforced`) The module proves the identity, for the
uniqueness step of the chain `space`.

## The idea

Pair `∂ₜv + (v·∇)v = Δv - ∇q` with a smooth compactly supported field `Φ` and integrate over
`ℝ³`. Two integrations by parts move the Laplacian to `Φ`. One integration by parts, with
`div v = 0`, turns the advection term into `-∫ vᵢ vⱼ ∂ᵢΦⱼ`. The pressure term `∫ ∇q·Φ` is the
pressure defect plus the stress pairing of `v` with itself for the potential of `div Φ`, by
the definition of the defect.

## Main results

* **all** `Breakdown.Internal.integral_time_derivative_add_pressureDefect`: for a solution
  `(v, q)` on `[0, T]`, `0 < t < T` and `Φ` smooth with compact support,
  `∫ ∂ₜv·Φ + pressureDefect v q t Φ`
  `= ∫ v·ΔΦ + ∫ ∑ᵢⱼ vᵢ vⱼ ∂ᵢΦⱼ - stressPairing v v (potential (div Φ))`.

The module has no other public declaration; eleven private lemmas give the integrations by
parts.

## Relations

The module uses `NavierStokes.Unforced.Uniqueness.PressureMollifyAux` and
`NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime`; the defect
`Breakdown.pressureDefect` is defined in `NavierStokes.Unforced.Uniqueness.EnergyDefs`.
`NavierStokes.Unforced.Uniqueness.PressureAverage` integrates the identity in time.

## What stays open

Nothing: the identity holds for every solution in the sense of `Breakdown.IsSolutionOn`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real Metric Filter Topology

noncomputable section

namespace Breakdown.Internal

private theorem idt_sumSecondPartials_identity {w Φ : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    ∫ x, inner ℝ (sumSecondPartialsAt w x) (Φ x) = ∫ x, inner ℝ (w x) (sumSecondPartialsAt Φ x) := by
  set k : Fin 3 → Space → ℝ := fun i y =>
    inner ℝ (fderiv ℝ w y (unitVector i)) (Φ y) - inner ℝ (w y) (fderiv ℝ Φ y (unitVector i))
    with hk
  have hks : ∀ i, ContDiff ℝ ∞ (k i) := fun i =>
    ((contDiff_partial hw _).inner ℝ hΦ).sub (hw.inner ℝ (contDiff_partial hΦ _))
  have hkc : ∀ i, HasCompactSupport (k i) := fun i => HasCompactSupport.intro hc fun x hx => by
    obtain ⟨h1, h2, -⟩ := idt_vanish hx
    simp [hk, h1, h2]
  have hpt : ∀ x, inner ℝ (sumSecondPartialsAt w x) (Φ x) - inner ℝ (w x) (sumSecondPartialsAt Φ x) =
      ∑ i, fderiv ℝ (k i) x (unitVector i) := by
    intro x
    rw [ssp_eq hw, ssp_eq hΦ, sum_inner, inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : k i = fun y => inner ℝ (fderiv ℝ w y (unitVector i)) (Φ y) -
        inner ℝ (w y) (fderiv ℝ Φ y (unitVector i)) := rfl
    rw [e, fderiv_fun_sub, sub_apply, fderiv_inner_apply, fderiv_inner_apply]
    · ring
    all_goals first
      | exact (differentiable_of (contDiff_partial hw _)) x
      | exact (differentiable_of (contDiff_partial hΦ _)) x
      | exact (differentiable_of hw) x
      | exact (differentiable_of hΦ) x
      | exact ((differentiable_of (contDiff_partial hw _)) x).inner ℝ ((differentiable_of hΦ) x)
      | exact ((differentiable_of hw) x).inner ℝ ((differentiable_of (contDiff_partial hΦ _)) x)
  have hsspc : ∀ {u : Space → Space}, ContDiff ℝ ∞ u → Continuous (sumSecondPartialsAt u) := by
    intro u hu
    have e : sumSecondPartialsAt u = fun x =>
        ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (unitVector i)) x (unitVector i) :=
      funext (ssp_eq hu)
    rw [e]
    exact continuous_finsetSum _ fun i _ =>
      (contDiff_partial (contDiff_partial hu _) _).continuous
  have hI1 : Integrable (fun x => inner ℝ (sumSecondPartialsAt w x) (Φ x)) :=
    idt_integrable ((hsspc hw).inner hΦ.continuous) hc fun x hx => by
      simp [(idt_vanish hx).1]
  have hI2 : Integrable (fun x => inner ℝ (w x) (sumSecondPartialsAt Φ x)) :=
    idt_integrable (hw.continuous.inner (hsspc hΦ)) hc fun x hx => by
      simp [sumSecondPartialsAt, (idt_vanish hx).2.2]
  have h0 := integral_sum_fderiv_eq_zero hks hkc
  have h1 : ∫ x, (inner ℝ (sumSecondPartialsAt w x) (Φ x) - inner ℝ (w x) (sumSecondPartialsAt Φ x)) = 0 := by
    rw [show (fun x => inner ℝ (sumSecondPartialsAt w x) (Φ x) - inner ℝ (w x) (sumSecondPartialsAt Φ x)) =
      fun x => ∑ i, fderiv ℝ (k i) x (unitVector i) from funext hpt]
    exact h0
  rw [integral_sub hI1 hI2] at h1
  linarith

/-- The momentum equation tested against a smooth field `Φ` with compact support, with the pressure
term written with the pressure defect. For a solution `(v, q)` on `[0, T]` and `0 < t < T`, `∫ ∂ₜv·Φ
+ pressureDefect v q t Φ = ∫ v·ΔΦ + ∫ ∑ᵢⱼ vᵢ vⱼ ∂ᵢΦⱼ - stressPairing (v t) (v t) (potential (div
Φ))`, with `v` and `∂ₜv` taken at the time `t`. -/
theorem integral_time_derivative_add_pressureDefect {T : ℝ} {v : ℝ → Space → Space}
    {q : ℝ → Space → ℝ} (hv : IsSolutionOn T v q) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {Φ : Space → Space} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    (∫ x, inner ℝ (deriv (fun τ => v τ x) t) (Φ x)) + pressureDefect v q t Φ =
      (∫ x, inner ℝ (v t x) (sumSecondPartialsAt Φ x)) +
        (∫ x, ∑ i, ∑ j, v t x i * v t x j * fderiv ℝ Φ x (unitVector i) j) -
        stressPairing (v t) (v t) (FundSol.potential (divergenceAt Φ)) := by
  have hvt : ContDiff ℝ ∞ (v t) :=
    ContDiffOn.contDiff_prodMk_right hv.smooth_velocity (Ioo_subset_Icc_self ht)
  have hqt : ContDiff ℝ ∞ (q t) :=
    ContDiffOn.contDiff_prodMk_right hv.smooth_pressure (Ioo_subset_Icc_self ht)
  have hmom : ∀ x, deriv (fun τ => v τ x) t =
      sumSecondPartialsAt (v t) x - gradientAt (q t) x - advectionAt (v t) x :=
    fun x => eq_sub_of_add_eq (hv.momentum t ht x)
  have hdiv : ∀ x, divergenceAt (v t) x = 0 := hv.incompressible t (Ioo_subset_Icc_self ht)
  have hL := idt_sumSecondPartials_identity hvt hΦ hc
  have hA := advection_identity hvt hdiv hΦ hc
  have hsspc : Continuous (sumSecondPartialsAt (v t)) := by
    have e : sumSecondPartialsAt (v t) = fun x =>
        ∑ i, fderiv ℝ (fun y => fderiv ℝ (v t) y (unitVector i)) x (unitVector i) :=
      funext (ssp_eq hvt)
    rw [e]
    exact continuous_finsetSum _ fun i _ =>
      (contDiff_partial (contDiff_partial hvt _) _).continuous
  have hgc : Continuous (gradientAt (q t)) := by
    show Continuous (fun x => ∑ i : Fin 3, fderiv ℝ (q t) x (unitVector i) • unitVector i)
    exact continuous_finsetSum _ fun i _ =>
      (contDiff_partial hqt _).continuous.smul continuous_const
  have hadvc : Continuous (advectionAt (v t)) :=
    ((contDiff_infty_iff_fderiv.1 hvt).2.continuous).clm_apply hvt.continuous
  have hI1 : Integrable (fun x => inner ℝ (sumSecondPartialsAt (v t) x) (Φ x)) :=
    idt_integrable (hsspc.inner hΦ.continuous) hc fun x hx => by simp [(idt_vanish hx).1]
  have hI2 : Integrable (fun x => inner ℝ (gradientAt (q t) x) (Φ x)) :=
    idt_integrable (hgc.inner hΦ.continuous) hc fun x hx => by simp [(idt_vanish hx).1]
  have hI3 : Integrable (fun x => inner ℝ (advectionAt (v t) x) (Φ x)) :=
    idt_integrable (hadvc.inner hΦ.continuous) hc fun x hx => by simp [(idt_vanish hx).1]
  have hD : (∫ x, inner ℝ (deriv (fun τ => v τ x) t) (Φ x)) =
      (∫ x, inner ℝ (sumSecondPartialsAt (v t) x) (Φ x)) - (∫ x, inner ℝ (gradientAt (q t) x) (Φ x)) -
        ∫ x, inner ℝ (advectionAt (v t) x) (Φ x) := by
    simp only [hmom, inner_sub_left]
    have hI12 : Integrable (fun x => inner ℝ (sumSecondPartialsAt (v t) x) (Φ x) -
        inner ℝ (gradientAt (q t) x) (Φ x)) := hI1.sub hI2
    rw [integral_sub hI12 hI3, integral_sub hI1 hI2]
  unfold pressureDefect
  rw [hD, hL, hA]
  ring

end Breakdown.Internal
