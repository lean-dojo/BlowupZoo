/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Approximation.L2TimeDerivative
import NavierStokes.R3.H3.Approximation.CompactCurve
import NavierStokes.R3.H3.Solutions.StrongSolution

/-!
# The candidate is a strong H³ solution

A smooth solution on a closed slab whose slices are supported in a fixed compact set lies in
the strong `H³` class: its slices form an `H3Curve`, its time derivative is the `L²` time
derivative, and the weak advection agrees with the classical one. Applied on every slab
`[0, T]`, `T < 1`, this makes the whole-space candidate a `StrongH3Solution` on `[0, 1)`.

## Main results

* `strongSolutionOfCompactSlab`: a smooth solution with compactly supported slices is a
  strong `H³` solution on the slab.
* `candidateStrongH3Solution`: the candidate is a strong `H³` solution on `[0, 1)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Theorem 1.1 in Section 10.4, first paragraph: `u ∈ C([0, T]; H³)`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.H3Comparison

open ProblemStatement
open NavierStokes.ProblemStatement
  (temporalDerivative advection spatialDerivative spatialDivergence)
open NavierStokes.PeriodicUniqueness (slab time_differentiable_at_interior)

/-- A field smooth on a slab has its partial time derivative at interior times. -/
private theorem time_derivative {a b t : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Ioo a b) (x : ℝ^3) :
    HasDerivAt (fun r ↦ u (r, x)) (temporalDerivative u t x) t :=
  (time_differentiable_at_interior hu ht x).hasDerivAt

/-- The time derivative of a field smooth on a slab is continuous on the open slab. -/
private theorem time_derivative_continuous {a b : ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) :
    ContinuousOn (fun z ↦ temporalDerivative u z.1 z.2) (Ioo a b ×ˢ univ) :=
  CompactTimeIntegral.continuousOn_timeDeriv_of_contDiffOn (hu.of_le (by simp))

/-- The time derivative vanishes off the common spatial support. -/
private theorem time_derivative_zero {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K)
    (ht : t ∈ Ioo a b) {x : ℝ^3} (hx : x ∉ K) : temporalDerivative u t x = 0 :=
  (time_derivative hu ht x).unique ((hasDerivAt_const t (0 : ℝ^3)).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦
      CompactEnergy.zero_outside (hsupp r (Ioo_subset_Icc_self hr)) hx))

/-- The time derivative of a compactly supported smooth field is square integrable. -/
theorem temporalDerivative_memLp_of_compact {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K)
    (ht : t ∈ Ioo a b) : MemLp (fun x ↦ temporalDerivative u t x) 2 volume := by
  have hc := Core.ParameterIntegral.continuous_slice (time_derivative_continuous hu) ht
  have hs : tsupport (fun x ↦ temporalDerivative u t x) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (time_derivative_zero hu hsupp ht hn)
  exact hc.memLp_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hs)

/-- The exact ordinary time derivative of a compact smooth velocity is also
the derivative of its L²-valued time curve. -/
private theorem hasDerivAt_velocityLp_of_compact {a b t : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K)
    (ht : t ∈ Ioo a b) (hc : H3Curve u (Icc a b)) :
    HasDerivAt hc.velocityLp
      ((temporalDerivative_memLp_of_compact hK hu hsupp ht).toLp
        (fun x ↦ temporalDerivative u t x)) t := by
  let a' : ℝ := (a + t) / 2
  let b' : ℝ := (t + b) / 2
  have hsmall : Icc a' b' ⊆ Ioo a b := by grind
  have ht' : t ∈ Ioo a' b' := by grind
  apply hasDerivAt_L2_of_compact_support hK
    (hu.continuousOn.mono (Set.prod_mono (hsmall.trans Ioo_subset_Icc_self) (Subset.refl _)))
    ((time_derivative_continuous hu).mono (Set.prod_mono hsmall (Subset.refl _)))
    (fun r hr x hx ↦ CompactEnergy.zero_outside
      (hsupp r (Ioo_subset_Icc_self (hsmall hr))) hx)
    (fun r hr x hx ↦ time_derivative_zero hu hsupp (hsmall hr) hx)
    (fun r hr x ↦ time_derivative hu (hsmall hr) x) ht'
  · intro r hr
    rw [hc.velocityLp_eq (Ioo_subset_Icc_self (hsmall hr))]
    exact MemLp.coeFn_toLp _
  · exact MemLp.coeFn_toLp _

/-- The weak advection built from classical derivatives is the classical advection. -/
private theorem weakAdvection_eq_advection (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    weakAdvection (fun x ↦ u (t, x))
      (fun i x ↦ H3Compact.partialField i u (t, x)) x = advection u t x := by
  unfold advection
  conv_rhs => rw [← NavierStokes.PeriodicUniqueness.sum_coordinates (u (t, x))]
  simp only [map_sum, map_smul]
  rfl

/-- A smooth solution on a slab with compactly supported slices is a strong `H³` solution there. -/
def strongSolutionOfCompactSlab {ν a b : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hab : a < b) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hsupp : ∀ r ∈ Icc a b, tsupport (fun x ↦ u (r, x)) ⊆ K)
    (hdiv : ∀ t ∈ Ioo a b, ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ t ∈ Ioo a b, ∀ x, navierStokesResidual ν u p t x = f (t, x)) :
    StrongSolutionOnIcc ν f a b u p where
  time_lt := hab
  curve := h3CurveOfCompactSlab hab hK hu hsupp
  timeDerivative := fun z ↦ temporalDerivative u z.1 z.2
  timeDerivative_memLp := fun _ ht ↦ temporalDerivative_memLp_of_compact hK hu hsupp ht
  hasDerivAt_velocity := fun _ ht ↦ hasDerivAt_velocityLp_of_compact hK hu hsupp ht _
  pressure_C1 := fun _ ht ↦ (hp.contDiff_prodMk_right (Ioo_subset_Icc_self ht)).of_le (by simp)
  divergence_free := fun t ht ↦ Filter.Eventually.of_forall (hdiv t ht)
  navier_stokes := fun t ht ↦ Filter.Eventually.of_forall (fun x ↦ by
    change temporalDerivative u t x + weakAdvection (fun x ↦ u (t, x))
      (fun i x ↦ H3Compact.partialField i u (t, x)) x -
      ν • NavierStokes.ProblemStatement.spatialLaplacian u t x +
      NavierStokes.ProblemStatement.pressureGradient p t x = _
    rw [weakAdvection_eq_advection]
    exact hNS t ht x)

/-- The candidate is a strong `H³` solution on `[0, 1)` from rest. -/
def candidateStrongH3Solution {ν : ℝ} {u : VelocityField} {p : PressureField}
    {f : VelocityField} {K : Set ℝ^3} (h : CandidateProperties ν u p f K) :
    StrongH3Solution ν f (fun _ ↦ 0) 1 u p where
  lifespan_pos := zero_lt_one
  initial_velocity := h.zero_initial_velocity
  onShorterInterval := fun _S hS ↦ strongSolutionOfCompactSlab hS.1 h.support_compact
    (h.velocity_smooth.mono (fun _ hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hS.2⟩, hz.2⟩))
    (h.pressure_smooth.mono (fun _ hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hS.2⟩, hz.2⟩))
    (fun t ht ↦ h.velocity_support t ⟨ht.1, ht.2.trans_lt hS.2⟩)
    (fun t ht ↦ h.divergence_free t ⟨ht.1.le, ht.2.trans hS.2⟩)
    (fun t ht ↦ h.navier_stokes t ⟨ht.1, ht.2.trans hS.2⟩)

end NavierStokesR3.H3Comparison
