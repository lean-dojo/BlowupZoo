/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsApproxSteps
public import NavierStokes.Unforced.Torus.FreqTrSeries
public import NavierStokes.Unforced.Torus.CoefCalculus
public import NavierStokes.Unforced.Torus.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# The map from smooth periodic fields to `V` is additive and homogeneous

The map `toV` is defined by a case distinction, so its linearity has to be proved: on smooth,
periodic, divergence-free fields the coefficients of `toV f` are the Fourier coefficients of `f`,
which are additive and homogeneous. The main result is `Breakdown.Periodic.toVAdd`:
`toV (f + g) = toV f + toV g` for all smooth, periodic, divergence-free `f` and `g`.
`Breakdown.Periodic.toV_smul` gives `toV (c • f) = c • toV f` for such `f`.
`NavierStokes.Unforced.Torus.Main` passes `toVAdd` to `Breakdown.Periodic.torusBlowup_of_parts`, and
`NavierStokes.Unforced.Torus.ApproxClose` uses both.

## Motivation

The map `toV` is defined by a case distinction, so its linearity is not visible from the
definition. The construction on the torus adds and scales fields before it applies `toV`
(question `unforced`). This module proves the linearity that the chain `torus` uses.

## The idea

For a smooth, periodic, divergence-free field the coefficients of `toV f` are the Fourier
coefficients of `f`. Sums and multiples of such fields are again smooth, periodic and
divergence free, the Fourier coefficients are additive and homogeneous, and an element of `V`
is determined by its coefficients.

## Main results

* **all** `Breakdown.Periodic.toVAdd`: the proposition `ToVAdd`: `toV (f + g) = toV f + toV g`
  for all smooth, periodic, divergence-free `f` and `g`.
* **all** `Breakdown.Periodic.toV_smul`: `toV (c • f) = c • toV f` for every real `c` and
  every smooth, periodic, divergence-free `f`.
* **general lemma** `Breakdown.Periodic.ToVLinear.Internal.freqTrCoef_add`: the Fourier coefficients
  of a sum of two continuous fields are the sums of the coefficients.
* **general lemma** `Breakdown.Periodic.ToVLinear.Internal.divergenceAt_add`,
  `Breakdown.Periodic.ToVLinear.Internal.divergenceAt_smul`: the divergence of a sum and of
  a multiple.

And seven further lemmas of the same kind.

## Relations

The module uses `Breakdown.Periodic.freqTrSeriesSpec` of
`NavierStokes.Unforced.Torus.FreqTrSeries`, `Breakdown.Periodic.coefDeriv` of
`NavierStokes.Unforced.Torus.CoefCalculus` and `Breakdown.Periodic.coeff_injective` of
`NavierStokes.Unforced.Torus.Basic`. `ToVAdd` is defined in
`NavierStokes.Unforced.Torus.StatementsApproxSteps`. `NavierStokes.Unforced.Torus.Main` passes
`toVAdd` to the assembly, and `NavierStokes.Unforced.Torus.ApproxClose` uses both theorems.

## What stays open

Nothing: both statements are proved for all fields of the class named.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace ToVLinear.Internal

/-- The Fourier coefficients of a sum of two continuous fields are the sums of the coefficients. -/
theorem freqTrCoef_add {f g : Space → Space} (hf : Continuous f) (hg : Continuous g) (k : Lattice) :
    freqTrCoef (f + g) k = freqTrCoef f k + freqTrCoef g k := by
  unfold freqTrCoef
  rw [← integral_add (integrableOn_coef hf k)
    (integrableOn_coef hg k)]
  congr 1
  funext x
  rw [Pi.add_apply, Breakdown.Periodic.ShellDefs.Internal.complexify_add', smul_add]

theorem isPeriodic_add {f g : Space → Space} (hf : IsPeriodic f) (hg : IsPeriodic g) :
    IsPeriodic (f + g) := by
  intro i x
  simp only [Pi.add_apply, hf i x, hg i x]

theorem isPeriodic_smul (c : ℝ) {f : Space → Space} (hf : IsPeriodic f) : IsPeriodic (c • f) := by
  intro i x
  simp only [Pi.smul_apply, hf i x]

theorem divergenceAt_add {f g : Space → Space} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : divergenceAt (f + g) x = divergenceAt f x + divergenceAt g x := by
  simp only [divergenceAt, fderiv_add hf hg, add_apply, PiLp.add_apply,
    Finset.sum_add_distrib]

theorem divergenceAt_smul (c : ℝ) (f : Space → Space) (x : Space) :
    divergenceAt (c • f) x = c * divergenceAt f x := by
  simp [divergenceAt, fderiv_const_smul_field, Finset.mul_sum]

end ToVLinear.Internal

open ToVLinear.Internal

/-- `toV (c • f) = c • toV f` for every real `c` and every smooth, periodic, divergence-free `f`. -/
theorem toV_smul (c : ℝ) {f : Space → Space} (hf : ContDiff ℝ ∞ f) (hp : IsPeriodic f)
    (hdiv : ∀ x, divergenceAt f x = 0) : toV (c • f) = c • toV f := by
  have hdc : ∀ x, divergenceAt (c • f) x = 0 := fun x => by rw [divergenceAt_smul, hdiv x, mul_zero]
  apply coeff_injective
  intro k
  rw [(freqTrSeriesSpec coefDeriv (c • f) (hf.const_smul c) (isPeriodic_smul c hp) hdc).1 k, Breakdown.Periodic.Internal.coeff_smul,
    (freqTrSeriesSpec coefDeriv _ hf hp hdiv).1 k, freqTrCoef_smul]

/-- The proposition `ToVAdd`: `toV (f + g) = toV f + toV g` for all smooth, periodic,
divergence-free `f` and `g`. -/
theorem toVAdd : ToVAdd := by
  intro f g hf hg hpf hpg hdf hdg
  have hd : ∀ x, divergenceAt (f + g) x = 0 := fun x => by
    rw [divergenceAt_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x), hdf x,
      hdg x, add_zero]
  apply coeff_injective
  intro k
  rw [(freqTrSeriesSpec coefDeriv (f + g) (hf.add hg) (isPeriodic_add hpf hpg) hd).1 k, Breakdown.Periodic.Internal.coeff_add,
    (freqTrSeriesSpec coefDeriv _ hf hpf hdf).1 k, (freqTrSeriesSpec coefDeriv _ hg hpg hdg).1 k,
    freqTrCoef_add hf.continuous hg.continuous]

end Breakdown.Periodic
