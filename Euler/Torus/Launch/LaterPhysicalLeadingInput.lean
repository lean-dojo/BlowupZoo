/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LaterPhysicalLeadingInput.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalApproximation
public import Euler.Torus.Launch.LaterWaveHierarchyInput

/-!
# A wave after the first as the leading input of the expansion

A wave after the first enters the expansion through four profiles: the switched leading wave `V₁`,
its pressure `p₁`, and the terms `χ̃' A₁` and `χ̃' C[A₁]` left by the derivative of the switch.
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofLaterWave` assembles them, with their
equation and parities, for an even seed on the envelope over a smooth, periodic, odd parent.
`TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofLaterWave_inactive` shows that they
vanish before the activation time `t₀` and at labels outside any closed set that contains the
support of the periodized envelope. `Euler.Torus.Induction.LaterWaveSelection` uses both.

## Motivation

How does a wave after the first enter the expansion of Section 5 of the paper? The expansion
takes the switched leading wave `V₁ = χ̃ A₁` with its pressure `p₁ = χ̃ p[A₁]`, see (3.7), and the
two terms that the derivative of the switch leaves: `χ̃' A₁` in the equation of the leading wave
and `χ̃' C[A₁]` from its divergence correction. Their sum is the switching error `R_χ̃` of (3.8),
which Proposition 5.4 carries into the residual. This module assembles these four profiles, for
a seed on the envelope over a smooth, periodic, odd parent, into the input of the expansion,
and shows that they vanish before the activation time and outside the envelope. The induction
of Theorem 7.1 uses this input at every step after the first.

## The idea

The four profiles are built from the seed in `Euler.Torus.Launch.LaterWaveHierarchyInput`. Each
is a product of a function of time (the switch or its derivative), the envelope, a function of
the phase and the seed or its pressure coefficient, extended from the label cell to all labels
with the shift of the phase. The input of the expansion asks for five facts. The first is the
equation `(∂ₜ + M) V₁ + κ ∂ₛp₁ = χ̃' A₁`. The next two are the zero phase average of `V₁` and its
perpendicularity to the wave vector. The last two are parities: under `(a, s) ↦ (-a, -s)` the
velocity `V₁` and the term `χ̃' C[A₁]` change sign and the pressure `p₁` does not. The first three
hold for the operators built from any coefficient profiles that have the values of the parent
on the time slab, and the record `ParentGeometry` supplies such profiles. The parities need the
seed, the gradient `M` and the wave vector `κ` to be even in the label, which holds over an odd
parent.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofLaterWave`: the
  input of the expansion for a seed `w` on the envelope (`SeedOn`) with its regularity record,
  over a record `ParentGeometry` of a velocity `U` with flow `X` on `[0, T]`, where `U` is
  smooth, periodic and odd and the seed is even in the label on `[t₀, T]`. It consists of
  `V₁`, `p₁`, `χ̃' A₁` and `χ̃' C[A₁]`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput.ofLaterWave_inactive`: for every
  closed set `S` of labels that contains the support of the periodized envelope, the four
  profiles vanish at all points of the time slab with `t < t₀` or with a label outside `S`.

## Relations

The profiles and their properties are `SeedOn.twistedLeadingOutput`,
`SeedOn.twistedLeadingSwitch`, `SeedOn.twistedCompletionSwitch`,
`SeedOn.twistedLeadingOutput_momentum`, the three reflection statements and
`SeedOn.twistedLeading_inactive` (`Euler.Torus.Launch.LaterWaveHierarchyInput`). The parity of
the coefficient profiles of the parent is `ParentGeometry.reflection`
(`Euler.Torus.Hierarchy.ParentGeometry`). The record of the input is `PhysicalLeadingInput`
(`Euler.Torus.Hierarchy.PhysicalApproximation`). The input for the first wave, without
switching terms, is `ParentGeometry.firstPhysicalLeadingInput`
(`Euler.Torus.Launch.FirstPhysicalLeadingInput`).

`InductiveEulerTip.SelectedLaterInput.leading` and
`InductiveEulerTip.SelectedLaterInput.leading_inactive`
(`Euler.Torus.Induction.LaterWaveSelection`) are the two declarations of this module for the
later wave that the induction selects. `Euler.Torus.Hierarchy.PhysicalVelocityBounds` uses the
definition to identify the switching term of the residual, and the folder `Paper` uses it for
Proposition 5.4 and Theorem 5.6.

## What stays open

The module contains no estimate. That the seed exists, that it is smooth and even, and that the
parent has a record `ParentGeometry` are inputs: `LocalizedAmplitude.exists_seedOn_of_parent_bounds`
and `SeedOn.hierarchyRegularity_of_parent` supply the first two, and the induction supplies the
third. The switch is the fixed function `waveSwitch` of Subsection 6.2 with a rate `r ≥ 0`; the
size of its derivative is treated in `Euler.Torus.Launch.ActivationProfiles`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput

noncomputable section

open LocalizedAmplitude

variable {T t₀ ell D C r h : ℝ} {hT : 0 < T}
  {U : Velocity} {X : ℝ → Velocity} {k : Vec3} {center : ℝ → Vec3}

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod I (univ : Set Vec3)
local notation "M" => (fun t a => fderiv ℝ (U t) (X 0 t a))
local notation "K" => (fun t a => labelWaveVector X 0 a k t)

/-- The actual selected seed produces the two leading profiles and both
activation sources using the same parent coframe as the hierarchy. Let `g` be a record
`ParentGeometry` of a velocity `U` with flow `X` on `[0, T]`, where `U` is smooth, periodic and
odd, and let `w` be a seed on the envelope with its regularity record whose amplitude is even
in the label on `[t₀, T]`. The input consists of the switched leading wave `V₁ = χ̃ g 𝐚 F_h`, its
pressure `p₁`, and the two terms `χ̃' A₁` and `χ̃' C[A₁]` that the switch leaves, with the equation
`(∂ₜ + M) V₁ + κ ∂ₛp₁ = χ̃' A₁` and the parities of the three vector profiles and of the pressure.
The expansion over `g` takes this as its level one at every step after the first. The equation
and the parities are those of `Euler.Torus.Launch.LaterWaveHierarchyInput`, read with the
coefficient profiles of `g`. -/
def ofLaterWave (g : ParentGeometry hT U X k) (w : SeedOn M K center t₀ T ell D C)
    (reg : w.HierarchyRegularity r h) (hX : IsLabelFlowOn U X I)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t)) : PhysicalLeadingInput g :=
  have hpar := g.reflection hX hU hper hodd
  have hsub : Icc t₀ T ⊆ I := Icc_subset_Icc_left reg.nonneg_start
  { output := w.twistedLeadingOutput reg g.inverse g.strain g.covector g.covector_value
    leadingSwitch := w.twistedLeadingSwitch reg k
    completionSwitch := w.twistedCompletionSwitch reg g.inverse g.covector
      g.oscillation.covector_independent g.oscillation.covector_ne_zero
    momentum := w.twistedLeadingOutput_momentum reg g.inverse g.strain g.covector
      g.strain_value g.covector_value
    velocity_odd := w.twistedLeading_reflectionOdd reg k hAmp
    pressure_even := w.twistedPressure_reflectionEven reg k hAmp
      (fun _ ht => label_even_of_profile_even (f := M) g.strain_value hpar.2.1 (hsub ht))
      (fun _ ht => label_even_of_profile_even (f := K) g.covector_value hpar.2.2.1 (hsub ht))
    completionSwitch_odd := w.twistedCompletionSwitch_reflectionOdd reg g.inverse g.covector
      g.oscillation.covector_independent g.oscillation.covector_ne_zero hpar.1 hpar.2.2.1 hAmp }

/-- The physical leading input inherits the inactive region of the
periodized radial envelope, including the completed switch. Under the hypotheses of
`ofLaterWave`, let `S` be a closed set of labels that contains the support of the periodized
envelope of radius `ell`. Then the leading velocity, the leading pressure and the two switching
terms vanish at every point of the time slab with `t < t₀` or with a label outside `S`. The
expansion propagates this to all its oscillatory profiles, which gives the support of the
oscillation in Theorem 7.1. The proof is `SeedOn.twistedLeading_inactive`. -/
theorem ofLaterWave_inactive (g : ParentGeometry hT U X k) (w : SeedOn M K center t₀ T ell D C)
    (reg : w.HierarchyRegularity r h) (hX : IsLabelFlowOn U X I)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hper : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I, Function.Odd (U t))
    (hAmp : ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t))
    {S : Set Vec3} (hS : IsClosed S) (henv : Function.support (periodizeCentered (radialEnvelope ell)) ⊆ S) :
    (ofLaterWave g w reg hX hU hper hodd hAmp).Inactive t₀ S := by
  obtain ⟨hV, hp, hF, hCF⟩ := w.twistedLeading_inactive reg g.inverse g.covector
    g.oscillation.covector_independent g.oscillation.covector_ne_zero hS henv
  exact ⟨hV, hp, hF, hCF⟩

end
end TorusEuler.HierarchyTwistedProfile.PhysicalLeadingInput
