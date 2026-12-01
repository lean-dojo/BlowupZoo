/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsEmbed

/-!
# An embedded profile is an orbit: continuity, periodicity and the flow identity

An orbit is a continuous curve that is not identically zero, is periodic up to an isometry and
satisfies the Duhamel formula of the self-similar flow. `Breakdown.embeddedOrbitOfParts_holds`
checks these four clauses for the curve `s ↦ Rlz.embed (W s)` of a profile, given `DecayFieldSub`,
`SliceDecay`, `SliceGradientContinuous`, `PhysicalMild` and `FlowOfMild`.
`Breakdown.orbitOfParts_holds` derives `ProfileOrbitHolds` from the same five, and
`NavierStokes.Unforced.Profile.Orbit` supplies them and obtains
`Breakdown.embeddedProfileOrbit_holds` and `Breakdown.profileOrbit_holds`.

## Motivation

An orbit of the self-similar flow is a continuous curve in the space of a realization that is
not identically zero, is periodic up to an isometry, and satisfies the Duhamel formula of the
flow (`Breakdown.MildFramework.IsOrbit`). The module checks these four clauses for the curve
`s ↦ embed (W(s))` of a profile, from the properties proved in the other modules of the
folder. It serves step 1 of the chain, from a profile to an orbit (question `unforced`). The
chains space, torus, weak and cell reach the module.

## The idea

Continuity: `‖embed (W(s)) - embed (W(s₀))‖² = ∫ |∇(W(s) - W(s₀))|²` by the rules of the
embedding for decay fields, and this integral tends to zero as `s → s₀`. Not zero: the
embedding of a nonzero decay field is not zero. Periodicity: `W(s + P) = R_* W(s)` and the
embedding exchanges `R_*` with the action of `R` on the space. Flow identity between `s'` and
`s`: the embedded profile in physical variables is a mild solution on
`[0, 1 - e^{-(s - s')}]`, and it equals `D_{1/(1-r)} embed (W(s' - log(1 - r)))` by the rule of
the embedding for rescaled fields; the passage from mild solutions to the self-similar flow
then gives the Duhamel formula.

## Main results

* **all** `Breakdown.embeddedOrbitOfParts_holds`: if `DecayFieldSub`, `SliceDecay`,
  `SliceGradientContinuous`, `PhysicalMild` and `FlowOfMild` hold, then for every realization
  `Rlz`, every similarity profile `(W, q)` with `W(s + P, y) = R W(s, R⁻¹y)`, `P > 0`, that is
  not identically zero, the curve `s ↦ Rlz.embed (W s)` is an orbit for `Rlz.rot R` with
  period `P` (`EmbeddedOrbitOfParts`).
* **all** `Breakdown.orbitOfParts_holds`: under the same five hypotheses, a profile gives an
  orbit in every realization, that is, `ProfileOrbitHolds` (`OrbitOfParts`).

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsEmbed` and
`NavierStokes.Unforced.Profile.StatementsOrbit`. The module uses the fields `embed_sub`,
`embed_norm`, `embed_ne_zero`, `embed_rot` and `embed_dilate` of `Breakdown.Realization`.
`NavierStokes.Unforced.Profile.Orbit` supplies the five hypotheses and obtains
`Breakdown.embeddedProfileOrbit_holds` and `Breakdown.profileOrbit_holds`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Profile.Orbit` supplies the hypotheses. The
theorems are about a given profile; that one exists is the hypothesis of the headline
theorems.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- If `DecayFieldSub`, `SliceDecay`, `SliceGradientContinuous`, `PhysicalMild` and `FlowOfMild`
hold, then `EmbeddedProfileOrbit` holds (`EmbeddedOrbitOfParts`). That is, for every realization
`Rlz` and every similarity profile `(W, q)` that is not identically zero, with
`W (s + P) y = R (W s (R.symm y))` and `P > 0`, the curve `s ↦ Rlz.embed (W s)` is an orbit for
`Rlz.rot R` with period `P`. -/
theorem embeddedOrbitOfParts_holds : EmbeddedOrbitOfParts := by
  intro hsub hslice hcont hmild hflow X _ _ _ Rlz W q P R C hP h hper hne
  have hD : ∀ s, IsDecayField (W s) := hslice W q C h
  have hc : Continuous (fun s => Rlz.embed (W s)) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have h2 : Filter.Tendsto (fun s => ‖Rlz.embed (W s) - Rlz.embed (W s₀)‖ ^ 2)
        (nhds s₀) (nhds 0) := by
      have e : (fun s => ‖Rlz.embed (W s) - Rlz.embed (W s₀)‖ ^ 2) = fun s =>
          ∫ y, ∑ i : Fin 3, ‖fderiv ℝ (W s - W s₀) y (unitVector i)‖ ^ 2 := by
        funext s
        rw [← Rlz.embed_sub _ _ (hD s) (hD s₀), Rlz.embed_norm _ (hsub _ _ (hD s) (hD s₀))]
      rw [e]
      exact hcont W q C h s₀
    have h3 := h2.sqrt
    rw [Real.sqrt_zero] at h3
    simp only [Real.sqrt_sq (norm_nonneg _)] at h3
    exact tendsto_iff_norm_sub_tendsto_zero.mpr h3
  refine ⟨hc, ?_, hP, ?_, ?_⟩
  · obtain ⟨s, y, hy⟩ := hne
    exact ⟨s, Rlz.embed_ne_zero (W s) (hD s) ⟨y, hy⟩⟩
  · intro s
    have hWP : W (s + P) = pushForward R (W s) := by
      funext y
      exact hper s y
    rw [hWP, Rlz.embed_rot R (W s) (hD s)]
  · intro s' s hss
    rcases eq_or_lt_of_le hss with heq | hlt
    · subst heq
      refine ⟨IntervalIntegrable.refl, ?_⟩
      simp [MildFramework.S, Rlz.F.D_one, Rlz.F.G_zero]
    · have hT0 : 0 < 1 - exp (-(s - s')) := by
        rw [sub_pos]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have hT1 : 1 - exp (-(s - s')) < 1 := by
        have := Real.exp_pos (-(s - s'))
        linarith
      have hm := hmild X Rlz W q C h hc s' _ hT0 hT1
      refine hflow X Rlz.F (fun s => Rlz.embed (W s))
        (fun t => Rlz.embed (physicalField W s' t)) s' s hlt hm ?_
      intro r hr
      have hr1 : 0 < (1 - r)⁻¹ := by
        apply inv_pos.mpr
        linarith [hr.2]
      simp only [physicalField, physicalTime]
      rw [Rlz.embed_dilate _ _ hr1 (hD _)]

/-- If `DecayFieldSub`, `SliceDecay`, `SliceGradientContinuous`, `PhysicalMild` and `FlowOfMild`
hold, then `ProfileOrbitHolds` holds (`OrbitOfParts`). That is, in every realization `Rlz`, if a
periodic similarity profile exists (`PeriodicSimilarityProfileExists`), there are `w`, `P` and `R`
such that `w` is an orbit for `Rlz.rot R` with period `P`. -/
theorem orbitOfParts_holds : OrbitOfParts := by
  intro hsub hslice hcont hmild hflow X _ _ _ Rlz hex
  obtain ⟨W, q, P, R, C, hP, hW, hq, hres, hdiv, hper, hne, hdec, hqdec⟩ := hex
  exact ⟨fun s => Rlz.embed (W s), P, R,
    embeddedOrbitOfParts_holds hsub hslice hcont hmild hflow X Rlz W q P R C hP
      ⟨hW, hq, hres, hdiv, hdec, hqdec⟩ hper hne⟩

end Breakdown
