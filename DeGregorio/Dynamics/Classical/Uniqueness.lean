/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.Uniqueness.Classical
public import DeGregorio.Dynamics.Physical.InitialTrace

/-!
# The reconstructed physical solution is a classical solution on `[0, T)`

The physical fields reconstructed from a global continuation of the constructed datum belong
to the class `IsClassicalSolutionFrom` on `[0, T)`, `T` the physical lifetime. Joint `C¹`
regularity up to `t = 0` is `LocalInitialization.physical_initial_regularity`; the equation at
positive times is
`GlobalNormalizedH2Trajectory.isClassicalSolutionOn_physicallyReconstructedFields`. At `t = 0`
the velocity is the normalized principal-value primitive of the datum. On `[0, T']` the inverse
clock stays in a compact rescaled interval, where the spatial scale is bounded, so the fixed
normalized support `[-10, 10]` gives one physical support interval.

## Main results

* `LocalInitialization.physical_isClassicalSolutionFrom`: the physical fields are a classical
  solution from the datum on `[0, T)`; by `IsClassicalSolutionFrom.eq`, the only one.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.Dynamics

open DynamicRescalingData PDE.Analysis
open Stability.EvolvedSpatial

/-- The physical fields reconstructed from a global continuation of the constructed datum are
a classical solution from that datum on `[0, T)`, `T` the physical lifetime: jointly `C¹`
vorticity up to `t = 0`, the equation at positive times, the Biot–Savart relation with
`u(0, t) = 0` at every time, and one bounded support interval on every `[0, T']`. -/
theorem LocalInitialization.physical_isClassicalSolutionFrom
    {ε : ℝ} (p : LocalInitialization ε) (g : GlobalNormalizedH2Trajectory p.datum)
    {γ : ℝ} (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -γ) :
    IsClassicalSolutionFrom p.datum (ofRates g.forwardRate g.forwardRate).lifetime
      (physicallyReconstructedFields (ofRates g.forwardRate g.forwardRate)
        (actualFields g.fields.vorticity)) := by
  have hphys := g.isClassicalSolutionOn_physicallyReconstructedFields hγ hrate
  set ρ := g.forwardRate with hρdef
  have hρ : Continuous ρ := g.continuous_forwardRate
  set data := ofRates ρ ρ with hdata
  set physical := physicallyReconstructedFields data (actualFields g.fields.vorticity)
    with hphysical
  set T := data.lifetime with hT
  set G := g.fields.vorticity with hG
  have hlaws := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ satisfiesDynamicScaleODEsAt_ofRates hρ hρ s
  have hpositive := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos ρ ρ s
  have himage : data.physicalTime '' Ici 0 = Ico 0 T :=
    physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero ρ ρ)
  have hpre : ∀ t ∈ Ico 0 T, ∃ s, 0 ≤ s ∧ data.physicalTime s = t := by
    intro t ht
    rw [← himage] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, hs, rfl⟩
  have hτ : ∀ t ∈ Ico 0 T, 0 ≤ data.rescaledTime t := fun t ht ↦
    rescaledTime_ofRates_nonneg hρ hγ hrate ht
  have hτc : ContinuousOn data.rescaledTime (Ico 0 T) := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := hpre t ht
    exact (rescaledTime_ofRates_hasStrictDerivAt ρ hρ s).hasDerivAt.continuousAt
      |>.continuousWithinAt
  have hL : Continuous data.spatialScale := continuous_iff_continuousAt.mpr fun s ↦
    (satisfiesDynamicScaleODEsAt_ofRates hρ hρ s).spatialScale_hasDerivAt.continuousAt
  have hLpos : ∀ s, 0 < data.spatialScale s := fun s ↦ spatialScale_ofRates_pos ρ ρ s
  have hw0 : ∀ x, physical.vorticity x 0 = p.datum x := fun x ↦ by
    rw [hphysical, hdata, physicallyReconstructedFields_vorticity_zero ρ hρ]
    exact g.initial x
  have hu0 : (fun x ↦ physical.velocity x 0) = hilbertPVVelocity p.datum := by
    funext x
    rw [hphysical, hdata, physicallyReconstructedFields_velocity_zero ρ hρ]
    change hilbertPVVelocity (fun y ↦ G y 0) x = _
    rw [show (fun y ↦ G y 0) = p.datum from funext g.initial]
  have hdatum1 : ContDiff ℝ 1 p.datum := p.smooth.of_le (by simp)
  obtain ⟨hC1, -⟩ := p.physical_initial_regularity g hγ hrate
  refine ⟨hC1, ?_, ?_, ?_, ?_, ?_, hw0⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst h0
      rw [hu0]
      exact (contDiff_one_hilbertPVVelocity_of_lipschitzWith_compactSupport
        (ContDiff.lipschitzWith_of_hasCompactSupport p.compact hdatum1 one_ne_zero).choose_spec
        p.compact).differentiable one_ne_zero
    · exact fun x ↦ hphys.regularity.velocity_differentiableAt ⟨hpos, ht.2⟩
  · exact hphys.transport
  · intro t ht
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst h0
      have hw : (fun x ↦ physical.vorticity x 0) = p.datum := funext hw0
      change IsHilbertPair (fun x ↦ physical.vorticity x 0)
        (deriv (fun x ↦ physical.velocity x 0))
      rw [hw, hu0]
      exact isHilbertPair_deriv_hilbertPVVelocity hdatum1 p.compact
    · exact hphys.biotSavart ⟨hpos, ht.2⟩
  · intro t ht
    change data.spatialScale (data.rescaledTime t) / data.vorticityScale (data.rescaledTime t) *
      hilbertPVVelocity (fun y ↦ G y (data.rescaledTime t))
        (0 / data.spatialScale (data.rescaledTime t)) = 0
    rw [zero_div, hilbertPVVelocity_zero, mul_zero]
  · intro T' hT'
    by_cases hT'0 : T' < 0
    · exact ⟨0, fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hT'0)⟩
    have hT'0 : 0 ≤ T' := not_lt.mp hT'0
    have hsub : Icc 0 T' ⊆ Ico 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hT'⟩
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hL.comp_continuousOn (hτc.mono hsub)) : ContinuousOn
        (fun t ↦ data.spatialScale (data.rescaledTime t)) (Icc 0 T'))
    set M := max D 1 with hM
    have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨10 * M + 1, fun t ht x hx ↦ ?_⟩
    have hs := hτ t (hsub ht)
    set s := data.rescaledTime t with hsdef
    have hLs : data.spatialScale s ≤ M := by
      have := hD t ht
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hlarge : 10 < |x / data.spatialScale s| := by
      rw [abs_div, abs_of_pos (hLpos s), lt_div_iff₀ (hLpos s)]
      nlinarith [hLpos s]
    have hzero : G (x / data.spatialScale s) s = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := fun y ↦ G y s)
      intro hmem
      have hI := (g.trajectory (s + 1) (by linarith)).support s ⟨hs, by linarith⟩ hmem
      exact (not_lt.mpr (abs_le.mpr hI)) hlarge
    change (data.vorticityScale s)⁻¹ * G (x / data.spatialScale s) s = 0
    rw [hzero, mul_zero]

end DeGregorio.Dynamics
