/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.Cert.StatementLemmas
public import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# At almost every time a perturbation is a field with weak derivatives and finite norms

A perturbation `(v, G, H, g)` has `matSq G` and `|tr H|²` integrable over a period only, while the
estimates of the bridges are for one field on `ℝ³`. `Breakdown.CertReduction.perturbationSliceHolds`
shows that at almost every time `σ` the slice has the weak gradient `G(σ)` and the weak second
derivative `H(σ)`, and `∫ |v(σ)|⁶`, `∫ matSq G(σ)` and `∫ |tr H(σ)|²` are finite. A function with a
finite integral over `[0, 1]` is finite almost everywhere there, and the period one in time does the
rest. `NavierStokes.Unforced.CellReduction.ReductionClosed` and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` use it.

## Motivation

The bridges of the cell layer apply estimates for one field on `ℝ³` to the time slices of a
perturbation. A perturbation is given with integrability over a period only. Do almost all
slices satisfy the hypotheses of those estimates? This module proves it. It serves the
bridges from the numbers of a cell system to the clauses `gap_transfer`, `form_shift`,
`frozen_form` and `adjoint_quadratic` of the extended certificate (question `unforced`).

## The idea

`IsPerturbation` gives, at almost every time, the weak gradient `G`, the weak second
derivative `H` and the finiteness of `∫ |v|⁶`. It gives the finiteness of `∫ matSq G` and of
`∫ |tr H|²` only after integration over a period. By the theorem of Tonelli the integral over
`ℝ³` is then finite for almost every time in `[0, 1]`. The fields have period one in time, so
the same holds for almost every real time.

## Main results

* **all** `Breakdown.CertReduction.perturbationSliceHolds`: the proposition
  `PerturbationSliceHolds`: for every perturbation `(v, G, H, g)`, at almost every time `σ`
  the field `G(σ)` is the weak gradient of `v(σ)`, the columns of `H(σ)` are the weak
  gradients of the columns of `G(σ)`, and `∫ |v(σ)|⁶`, `∫ matSq G(σ)` and `∫ |tr H(σ)|²` are
  finite.
* **general lemma** `Breakdown.CertReduction.Internal.slice_lintegral_ae_lt_top`: if `F(σ, y)` is
  measurable and of period one in `σ`, `φ` is continuous, and the integral of `φ(F)` over a
  period is finite, then `∫ φ(F(σ, ·))` is finite for almost every `σ`.

There are 2 further lemmas (`matSq` and the trace of a second derivative are continuous).

## Relations

The proposition is stated in `NavierStokes.Unforced.CellReduction.ReductionStatements`, and
`Breakdown.IsPerturbation` is defined in `NavierStokes.Unforced.Cert.Statement`. The result is
used in `NavierStokes.Unforced.CellReduction.ReductionClosed`, and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes it to
`Breakdown.CertReduction.adjointQuadTerm_of`.

The module uses the shared lemmas `PDE.Analysis.ae_of_ae_mem_Icc_of_fract` of
`PDE.Analysis.MeasureTheory.AlmostEverywhere`.

## What stays open

Nothing: the statement is proved for every perturbation.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

namespace Internal

/-- If the integral of `φ(F)` over a period is finite, then `∫ φ(F(σ, ·))` is finite for almost
every `σ`. Here `F(σ, y)` is measurable up to a null set and of period one in `σ`, and `φ` is a
continuous real function. -/
theorem slice_lintegral_ae_lt_top {E : Type*} [TopologicalSpace E] (F : ℝ → Space → E)
    (φ : E → ℝ) (hφ : Continuous φ)
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hper : ∀ σ y, F (σ + 1) y = F σ y)
    (hfin : periodLIntegral (fun σ y => φ (F σ y)) < ⊤) :
    ∀ᵐ σ, (∫⁻ y, ENNReal.ofReal (φ (F σ y))) < ⊤ := by
  have hjoint : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (φ (F z.1 z.2))) volume :=
    (hφ.comp_aestronglyMeasurable hF).aemeasurable.ennreal_ofReal
  have hslice : AEMeasurable (fun σ => ∫⁻ y, ENNReal.ofReal (φ (F σ y))) volume :=
    hjoint.lintegral_prod_right'
  have hIcc : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ y, ENNReal.ofReal (φ (F σ y))) < ⊤ :=
    ae_lt_top' hslice.restrict hfin.ne
  have hper' : Function.Periodic (fun σ => ∫⁻ y, ENNReal.ofReal (φ (F σ y))) 1 := by
    intro σ
    simp only [hper]
  apply ae_of_ae_mem_Icc_of_fract
  · intro σ hσ
    have h1 := hper'.sub_int_mul_eq (x := σ) ⌊σ⌋
    rw [mul_one, Int.self_sub_floor] at h1
    rw [← h1]
    exact hσ
  · exact (ae_restrict_iff' measurableSet_Icc).1 hIcc

end Internal

/-- For every perturbation `(v, G, H, g)`, at almost every time `σ` the field `G(σ)` is the weak
gradient of `v(σ)`. At these times the columns of `H(σ)` are the weak gradients of the columns of
`G(σ)`, and `∫ |v(σ)|⁶`, `∫ matSq G(σ)` and `∫ |tr H(σ)|²` are finite. This is the proposition
`PerturbationSliceHolds`. -/
theorem perturbationSliceHolds : PerturbationSliceHolds := by
  intro Γ P v G H g hp
  have hG := Internal.slice_lintegral_ae_lt_top G matSq continuous_entrySq
    hp.measurable_gradient hp.periodic_gradient hp.gradient_finite
  have hH := Internal.slice_lintegral_ae_lt_top H (fun h => ‖secondDerivTrace h‖ ^ 2)
    (continuous_secondDerivTrace.norm.pow 2)
    hp.measurable_secondDeriv hp.periodic_secondDeriv hp.sumSecondPartials_finite
  filter_upwards [hp.weak_gradient, hp.weak_secondDeriv, hp.sixth_power, hG, hH] with σ h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end CertReduction

end Breakdown
