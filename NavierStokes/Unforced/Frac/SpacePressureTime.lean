/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Uniqueness.PressureMollifyAux
public import NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# The momentum equation tested with a field: an identity for the pressure defect

## Motivation

To show that the pressure defect vanishes, one needs a formula for it in which the pressure
does not appear. This module obtains it by testing the momentum equation of a forced
solution with a smooth field of compact support. It serves the uniqueness of smooth
solutions in the analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

Pair `∂ₜv + (v·∇)v + F = -∇q` with a test field `Φ` and integrate. Since `v` is divergence
free, the advection term integrates by parts to `-∫ ∑ᵢⱼ vᵢ vⱼ ∂ᵢΦⱼ`. Replace `∫ ∇q · Φ` by the
pressure defect plus the stress pairing of `v ⊗ v` with the potential of `div Φ`, which is
the definition of the defect.

## Main results

* **all** `Breakdown.forcedTimeIdentity`: `ForcedTimeIdentityStatement`: for a forced
  solution `(v, q, F)` on `[0, T]`, `0 < t < T` and a test field `Φ`, the sum
  `∫ ⟨∂ₜv, Φ⟩ + pressureDefect v q t Φ` equals `-∫ ⟨F t, Φ⟩ + ∫ ∑ᵢⱼ vᵢ vⱼ ∂ᵢΦⱼ` minus
  `stressPairing (v t) (v t) (FundSol.potential (div Φ))`.
* **all** `Breakdown.FracInternal.TimeIdentity.time_identity`: the same identity for one
  forced solution, time and test field.

The 8 private declarations are differentiability facts, the integral of a derivative of a
function with compact support, and the integration by parts of the advection term.

## Relations

`Breakdown.ForcedTimeIdentityStatement` is defined in `NavierStokes.Unforced.Frac.StSpace`.
The module uses `NavierStokes.Unforced.Uniqueness.PressureMollifyAux` and
`NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.forcedPressureAverage_of`.

## What stays open

Nothing: the identity is proved for every forced solution.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracInternal

namespace TimeIdentity

open Breakdown.Internal

private theorem vanish_off {Φ : Space → Space} {x : Space} (hx : x ∉ tsupport Φ) :
    Φ x = 0 ∧ fderiv ℝ Φ x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩

theorem time_identity {T : ℝ} {v : ℝ → Space → Space} {q : ℝ → Space → ℝ}
    {F : ℝ → Space → Space} (hv : IsForcedSolutionOn T v q F) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {Φ : Space → Space} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    (∫ x, inner ℝ (deriv (fun τ => v τ x) t) (Φ x)) + pressureDefect v q t Φ =
      -(∫ x, inner ℝ (F t x) (Φ x)) +
        (∫ x, ∑ i, ∑ j, v t x i * v t x j * fderiv ℝ Φ x (unitVector i) j) -
        stressPairing (v t) (v t) (FundSol.potential (divergenceAt Φ)) := by
  have hvt : ContDiff ℝ ∞ (v t) :=
    ContDiffOn.contDiff_prodMk_right hv.smooth_velocity (Ioo_subset_Icc_self ht)
  have hqt : ContDiff ℝ ∞ (q t) :=
    ContDiffOn.contDiff_prodMk_right hv.smooth_pressure (Ioo_subset_Icc_self ht)
  have hFt : ContDiff ℝ ∞ (F t) := hv.force_smooth t ht
  have hmom : ∀ x, deriv (fun τ => v τ x) t =
      -gradientAt (q t) x - advectionAt (v t) x - F t x := by
    intro x
    have h := hv.momentum t ht x
    rw [← h]
    abel
  have hdiv : ∀ x, divergenceAt (v t) x = 0 := hv.incompressible t (Ioo_subset_Icc_self ht)
  have hA := advection_identity hvt hdiv hΦ hc
  have hgc : Continuous (gradientAt (q t)) := by
    show Continuous (fun x => ∑ i : Fin 3, fderiv ℝ (q t) x (unitVector i) • unitVector i)
    exact continuous_finsetSum _ fun i _ =>
      (contDiff_partial hqt _).continuous.smul continuous_const
  have hadvc : Continuous (advectionAt (v t)) :=
    ((contDiff_infty_iff_fderiv.1 hvt).2.continuous).clm_apply hvt.continuous
  have hI1 : Integrable (fun x => inner ℝ (gradientAt (q t) x) (Φ x)) :=
    idt_integrable (hgc.inner hΦ.continuous) hc fun x hx => by simp [(vanish_off hx).1]
  have hI2 : Integrable (fun x => inner ℝ (advectionAt (v t) x) (Φ x)) :=
    idt_integrable (hadvc.inner hΦ.continuous) hc fun x hx => by simp [(vanish_off hx).1]
  have hI3 : Integrable (fun x => inner ℝ (F t x) (Φ x)) :=
    idt_integrable (hFt.continuous.inner hΦ.continuous) hc fun x hx => by
      simp [(vanish_off hx).1]
  have hD : (∫ x, inner ℝ (deriv (fun τ => v τ x) t) (Φ x)) =
      -(∫ x, inner ℝ (gradientAt (q t) x) (Φ x)) - (∫ x, inner ℝ (advectionAt (v t) x) (Φ x)) -
        ∫ x, inner ℝ (F t x) (Φ x) := by
    simp only [hmom, inner_sub_left, inner_neg_left]
    have hI1n : Integrable (fun x => -inner ℝ (gradientAt (q t) x) (Φ x)) := hI1.neg
    have hI12 : Integrable (fun x => -inner ℝ (gradientAt (q t) x) (Φ x) -
        inner ℝ (advectionAt (v t) x) (Φ x)) := hI1n.sub hI2
    rw [integral_sub hI12 hI3, integral_sub hI1n hI2, integral_neg]
  unfold pressureDefect
  rw [hD, hA]
  ring

end TimeIdentity

end FracInternal

theorem forcedTimeIdentity : ForcedTimeIdentityStatement := by
  intro T v q F hv t ht Φ hΦ hc
  exact FracInternal.TimeIdentity.time_identity hv ht hΦ hc

end Breakdown
