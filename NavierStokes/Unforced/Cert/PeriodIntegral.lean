/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Statement
public import PDE.Analysis.MeasureTheory.Measurability

/-!
# Integrals over one period and functions on the circle of times

A certificate states its conditions with integrals over `σ ∈ [0, 1]` of functions of period one,
while `HH` and `XX` are `L²` spaces on the circle `ℝ/ℤ`, and these lemmas identify the two. The one
used most is `Breakdown.Cert.ae_coe_iff`: a property holds for almost every `t` of the circle if and
only if it holds at the class of almost every real `σ`. It is used in 28 other modules, among them
`NavierStokes.Unforced.Cert.Convection` and `NavierStokes.Unforced.Cert.ReadingEnergy`.

## Motivation

A certificate states its conditions with integrals over `σ ∈ [0, 1]` of functions of period
one, while the spaces `HH` and `XX` of the fixed point are `L²` spaces on the circle `ℝ/ℤ`.
This module identifies the two. It is a tool of the fixed point of a certificate
(question `unforced`), used in the chains certificate, coercive, cell and fractional.

## The idea

The quotient map `ℝ → ℝ/ℤ`, restricted to an interval of length one, preserves the measure.
So the integral over `[0, 1]` of `g(σ mod 1)` is the integral of `g` over the circle, and a
property holds almost everywhere on the circle exactly when it holds at the class of almost
every real number. A function of period one on `ℝ × ℝ³` is the lift of a function on the
circle times `ℝ³`, and the two are measurable together.

## Main results

* **general lemma** `Breakdown.Cert.ae_coe_iff`: a property holds for almost every `t` of the circle
  if and only if it holds at the class of almost every real `σ`.
* **general lemma** `Breakdown.Cert.exists_lift_of_periodic`: a function `f(σ, y)` of period one in
  `σ` is `F(σ mod 1, y)` for some `F` on the circle times `ℝ³`.
* **general lemma** `Breakdown.Cert.aestronglyMeasurable_lift_iff`,
  `Breakdown.Cert.aestronglyMeasurable_lift_of_periodic`: such an `F` is almost everywhere
  strongly measurable if and only if `f` is; so a measurable `f` of period one has a
  measurable lift.
* **general lemma** `PDE.Analysis.measurePreserving_equivIoc_val` (in
  `PDE.Analysis.MeasureTheory.Measurability`),
  `Breakdown.Cert.PeriodIntegralInternal.coe_equivIoc_val`, `UnitAddCircle.measurePreserving_mk` (in
  `Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic`): the representative of a point of the
  circle in `(0, 1]` preserves the measure and is a section of the quotient map; the quotient map
  preserves the measure on `(n, n + 1]` for every integer `n`.

These are all the declarations of the module.

## Relations

The module imports only `NavierStokes.Unforced.Cert.Statement`, for `Breakdown.IsTimePeriodic`.
It is imported by 22 modules of the folder, among them `NavierStokes.Unforced.Cert.Convection`,
`NavierStokes.Unforced.Cert.Data`, `NavierStokes.Unforced.Cert.FreeInv`,
`NavierStokes.Unforced.Cert.ReadingEnergy`, `NavierStokes.Unforced.Cert.TestPairing`,
`NavierStokes.Unforced.Cert.TestDense` and `NavierStokes.Unforced.Cert.TimeModulusTransport`.

The module uses the shared lemmas `PDE.Analysis.lintegral_Icc_coe_addCircle` of
`PDE.Analysis.MeasureTheory.Lintegral`, and `PDE.Analysis.integral_Icc_coe_addCircle` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

Nothing: the lemmas are measure theory on the circle and are proved in full generality as
stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.Cert

open Breakdown

namespace PeriodIntegralInternal

theorem coe_equivIoc_val (t : AddCircle (1 : ℝ)) :
    (((AddCircle.equivIoc 1 0 t : Ioc (0 : ℝ) (0 + 1)) : ℝ) : AddCircle (1 : ℝ)) = t :=
  AddCircle.coe_equivIoc

end PeriodIntegralInternal

open PeriodIntegralInternal

/-- A property holds for almost every `t` of the circle if and only if it holds at the class of
almost every real `σ`. -/
theorem ae_coe_iff (p : AddCircle (1 : ℝ) → Prop) :
    (∀ᵐ t : AddCircle (1 : ℝ), p t) ↔ ∀ᵐ σ : ℝ, p (σ : AddCircle (1 : ℝ)) := by
  constructor
  · intro h
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← iUnion_Ioc_intCast,
      ae_restrict_iUnion_iff]
    intro n
    exact (UnitAddCircle.measurePreserving_mk ↑n).quasiMeasurePreserving.ae h
  · intro h
    have h1 := measurePreserving_equivIoc_val.quasiMeasurePreserving.ae (ae_restrict_of_ae h)
    filter_upwards [h1] with t ht
    rwa [coe_equivIoc_val] at ht

/-- A function `f(σ, y)` of period one in `σ` is `F(σ mod 1, y)` for some `F` on the circle times
`ℝ³`. -/
theorem exists_lift_of_periodic {β : Type*} (f : ℝ → Space → β) (hf : IsTimePeriodic f) :
    ∃ F : AddCircle (1 : ℝ) → Space → β, ∀ (σ : ℝ) y, F (σ : AddCircle (1 : ℝ)) y = f σ y :=
  ⟨fun t y => Function.Periodic.lift (f := fun σ : ℝ => f σ y) (c := (1 : ℝ)) (fun σ : ℝ => hf σ y) t,
    fun σ y => Function.Periodic.lift_coe (f := fun σ : ℝ => f σ y) (c := (1 : ℝ)) (fun σ : ℝ => hf σ y) σ⟩

theorem aestronglyMeasurable_lift_iff {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    (f : ℝ → Space → E) (F : AddCircle (1 : ℝ) → Space → E)
    (hF : ∀ (σ : ℝ) y, F (σ : AddCircle (1 : ℝ)) y = f σ y) :
    AEStronglyMeasurable (fun z : AddCircle (1 : ℝ) × Space => F z.1 z.2) volume ↔
      AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  constructor
  · intro h
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ).prod (volume : Measure Space)),
      ← univ_prod_univ, ← iUnion_Ioc_intCast, iUnion_prod_const, aestronglyMeasurable_iUnion_iff]
    intro n
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hmp := (UnitAddCircle.measurePreserving_mk ↑n).prod (MeasurePreserving.id (volume : Measure Space))
    have := h.comp_measurePreserving hmp
    refine this.congr (ae_of_all _ fun z => ?_)
    simp [hF]
  · intro h
    have hmp := measurePreserving_equivIoc_val.prod (MeasurePreserving.id (volume : Measure Space))
    have h' : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2)
        ((volume.restrict (Ioc (0 : ℝ) (0 + 1))).prod (volume : Measure Space)) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure Space)), Measure.prod_restrict]
      exact h.restrict
    refine (h'.comp_measurePreserving hmp).congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [← hF, coe_equivIoc_val]

theorem aestronglyMeasurable_lift_of_periodic {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] (f : ℝ → Space → E) (hf : IsTimePeriodic f)
    (hmeas : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume) :
    ∃ F : AddCircle (1 : ℝ) → Space → E, (∀ (σ : ℝ) y, F (σ : AddCircle (1 : ℝ)) y = f σ y) ∧
      AEStronglyMeasurable (fun z : AddCircle (1 : ℝ) × Space => F z.1 z.2) volume := by
  obtain ⟨F, hF⟩ := exists_lift_of_periodic f hf
  exact ⟨F, hF, (aestronglyMeasurable_lift_iff f F hF).2 hmeas⟩

end Breakdown.Cert
