/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsPhysical
public import NavierStokes.Unforced.Profile.StatementsFlow

/-!
# A profile in physical variables is a mild solution in every realization

In every realization of the equations, the embedding of a profile in physical variables is a mild
solution on `[0, T]` for `0 < T < 1`, if the embedded profile is continuous in `s`. This is
`PhysicalMild`, and `Breakdown.physicalMild_holds` proves it from `DecayFieldDilate`, `SliceDecay`,
`PhysicalL2`, `PhysicalWeak` and `DilateJointContinuous`, through the field `mild_of_weak` of a
realization. `Breakdown.physicalMild_unconditional` in `NavierStokes.Unforced.Profile.Orbit`
supplies the five hypotheses.

## Motivation

The transfer theorem works with mild solutions in an abstract Hilbert space. A profile is a
classical object. This module makes the link: for every realization of the equations, the
embedding of the profile in physical variables is a mild solution on `[0, T]` for every
`T < 1`. It serves step 1 of the chain, from a profile to an orbit (question `unforced`). The
chains space, torus, weak and cell reach the module.

## The idea

The theorem checks the hypotheses of the field `mild_of_weak` of `Breakdown.Realization` for
the curve `u(t) = physicalField W s₀ t`. Each `u(t)` is a decay field, as a rescaling of a
time slice of the profile. The curve `t ↦ embed (u(t))` is continuous, because
`embed (u(t)) = D_{1/(1-t)} (embed (W(s₀ - log(1 - t))))`, the embedded profile is continuous
in `s` by hypothesis, and the dilation is jointly continuous. Differences are square
integrable and continuous in `L²`. And `u` satisfies the equations against test fields, with
the pairing differentiable in time.

## Main results

* **all** `Breakdown.physicalMild_holds`: for every realization `Rlz` on a Hilbert space, every
  similarity profile `(W, q)` with `s ↦ Rlz.embed (W s)` continuous, every `s₀` and every
  `0 < T < 1`, the curve `t ↦ Rlz.embed (physicalField W s₀ t)` is a mild solution on `[0, T]`
  (`PhysicalMild`). Hypotheses: `DecayFieldDilate`, `SliceDecay`, `PhysicalL2`, `PhysicalWeak`
  and `DilateJointContinuous`.

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsPhysical` and
`NavierStokes.Unforced.Profile.StatementsFlow`. The hypotheses are proved in
`NavierStokes.Unforced.Profile.DilateDecay`, `NavierStokes.Unforced.Profile.Slice`,
`NavierStokes.Unforced.Profile.L2`, `NavierStokes.Unforced.Profile.Weak` and
`NavierStokes.Unforced.Profile.FrameAlgebra`. `NavierStokes.Unforced.Profile.Orbit` closes the
theorem as `Breakdown.physicalMild_unconditional`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Profile.Orbit` supplies the hypotheses. The
theorem is about a given similarity profile and stops before the time `t = 1`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The embedded profile in physical variables is a mild solution on `[0, T]`, for `0 < T < 1`, in
every realization. The hypotheses are `DecayFieldDilate`, `SliceDecay`, `PhysicalL2`, `PhysicalWeak`
and `DilateJointContinuous`, and that `s ↦ Rlz.embed (W s)` is continuous. The proof applies the
field `mild_of_weak` of the realization to `u(t) = physicalField W s₀ t`: each `u(t)` is a decay
field, `t ↦ Rlz.embed (u(t))` is continuous by the joint continuity of the dilation, and the `L²`
bounds and the weak equation are two of the hypotheses. -/
theorem physicalMild_holds (hdil : DecayFieldDilate) (hslice : SliceDecay) (hl2 : PhysicalL2)
    (hweak : PhysicalWeak) (hjoint : DilateJointContinuous) : PhysicalMild := by
  intro X _ _ _ Rlz W q C h hw s₀ T hT hT1
  have hlt : ∀ t ∈ Icc (0 : ℝ) T, t < 1 := fun t ht => lt_of_le_of_lt ht.2 hT1
  have hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < (1 - t)⁻¹ := fun t ht =>
    inv_pos.mpr (sub_pos.mpr (hlt t ht))
  have hne : ∀ t ∈ Icc (0 : ℝ) T, (1 - t) ≠ 0 := fun t ht =>
    (sub_pos.mpr (hlt t ht)).ne'
  have hdec : ∀ t ∈ Icc (0 : ℝ) T, IsDecayField (physicalField W s₀ t) := fun t ht =>
    hdil _ _ (hpos t ht) (hslice W q C h _)
  have hsub : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 T) :=
    continuousOn_const.sub continuousOn_id
  have hg : ContinuousOn (fun t : ℝ => ((1 - t)⁻¹, Rlz.embed (W (physicalTime s₀ t))))
      (Icc 0 T) := by
    refine ContinuousOn.prodMk (hsub.inv₀ hne) ?_
    refine hw.comp_continuousOn ?_
    exact continuousOn_const.sub (hsub.log hne)
  have hmaps : MapsTo (fun t : ℝ => ((1 - t)⁻¹, Rlz.embed (W (physicalTime s₀ t))))
      (Icc 0 T) (Ioi 0 ×ˢ univ) := fun t ht => ⟨hpos t ht, mem_univ _⟩
  have hcont : ContinuousOn (fun t => Rlz.embed (physicalField W s₀ t)) (Icc 0 T) := by
    refine ((hjoint X Rlz.F).comp hg hmaps).congr ?_
    intro t ht
    exact (Rlz.embed_dilate _ _ (hpos t ht) (hslice W q C h _)).symm
  obtain ⟨hint, htend⟩ := hl2 W q C h s₀ T hT1
  refine Rlz.mild_of_weak (physicalField W s₀) 0 T hT hdec hcont hint htend ?_ ?_
  · intro φ hφ t ht
    exact hweak W q C h s₀ t (lt_trans ht.2 hT1) φ hφ
  · intro φ hφ t ht
    exact (hweak W q C h s₀ t (hlt t ht) φ hφ).continuousAt.continuousWithinAt

end Breakdown
