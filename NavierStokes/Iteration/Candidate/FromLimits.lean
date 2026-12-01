/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Endpoint.PastExtension
import NavierStokes.Iteration.Endpoint.SpacetimeGluing
import NavierStokes.Iteration.Candidate.ForceDecay
import PDE.Common.Euclidean

/-!
# Candidate force from residual derivative limits

The force extension of Lemma 10.3 takes the derivative limits of Lemma 10.2 as hypotheses. The
inputs are velocity and pressure fields on the pre-singular domain and locally uniform limits `L` of
every full derivative of their Navier–Stokes residual as `t ↑ 1`. The force is the Taylor-Borel
extension of the traced residual of the activated, zero-extended fields, so it is smooth, spatially
periodic, supported in `0 < t < 2`, and equal to the residual on `[0, 1)`.

## Main definitions

* `tracedResidual`: the past residual with its endpoint trace.
* `force`: the force of Lemma 10.3.

## Main results

* `tracedResidual_smooth`: the traced residual is smooth on the closed past.
* `force_smooth`, `force_periodic`, `force_time_support`: regularity and support of the force.
* `force_eq_activated_residual`: on `[0, 1)` the force is the residual.
* `candidate_properties`: the candidate specification.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.3: the extension (10.11) of the force from the limits (10.6) of Lemma 10.2.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.CandidateFromLimits

open ProblemStatement TimeLocalization

/-- Fill in the endpoint trace after extending the activated residual to
negative times by the construction in `PastExtension`. -/
def tracedResidual (u : VelocityField) (p : PressureField)
    (L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime ℝ^3) : VelocityField :=
  SpacetimeEndpoint.extendTrace 1 (PastExtension.pastResidual u p)
    (fun x ↦ (L x 0).curry0)

section Construction

variable (u : VelocityField) (p : PressureField)
variable (hu : ContDiffOn ℝ ∞ u preSingularDomain)
variable (hp : ContDiffOn ℝ ∞ p preSingularDomain)
variable (L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime ℝ^3)
variable (hlim : ∀ n : ℕ, TendstoLocallyUniformly
  (fun t x ↦ iteratedFDeriv ℝ n (fun z ↦ navierStokesResidual u p z.1 z.2) (t, x))
  (fun x ↦ L x n) (𝓝[<] (1 : ℝ)))

include hu hp hlim

/-- The traced residual is smooth on the closed past `t ≤ 1`. -/
theorem tracedResidual_smooth :
    ContDiffOn ℝ ∞ (tracedResidual u p L) (SpacetimeEndpoint.closedPast 1) := by
  apply SpacetimeEndpoint.contDiffOn_joint_extension
    (J := ftaylorSeries ℝ (PastExtension.pastResidual u p))
  · intro z _
    rfl
  · exact PastExtension.pastResidual_derivative_recurrence u p hu hp
  · intro n
    exact PastExtension.pastResidual_locallyUniform_limit u p n (fun x ↦ L x n) (hlim n)

/-- The jets of the traced residual at `t = 1` are the limits `L x n`. -/
private theorem tracedResidual_boundary_jets (n : ℕ) (x : ℝ^3) :
    iteratedFDerivWithin ℝ n (tracedResidual u p L)
      (SpacetimeEndpoint.closedPast 1) (1, x) = L x n := by
  apply SpacetimeEndpoint.boundary_jets_eq_limits
    (J := ftaylorSeries ℝ (PastExtension.pastResidual u p))
  · intro z _
    rfl
  · exact PastExtension.pastResidual_derivative_recurrence u p hu hp
  · intro k
    exact PastExtension.pastResidual_locallyUniform_limit u p k (fun y ↦ L y k) (hlim k)

omit hu hp in
/-- The traced residual inherits unit spatial periods from the velocity and pressure. -/
private theorem tracedResidual_periodic
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn univ (tracedResidual u p L) := by
  apply SpacetimeEndpoint.unit_periods_joint_extension
    (J := ftaylorSeries ℝ (PastExtension.pastResidual u p))
  · intro z _
    rfl
  · exact PastExtension.pastResidual_locallyUniform_limit u p 0 (fun x ↦ L x 0) (hlim 0)
  · exact PastExtension.pastResidual_periodic u p huper hpper

/-- The force of Lemma 10.3: the traced past residual glued to the Taylor-Borel series of its
normal jets. -/
def force : VelocityField :=
  SpacetimeGluing.smoothExtension 1 (tracedResidual u p L)
    (tracedResidual_smooth u p hu hp L hlim)

/-- The force is smooth on all of space-time. -/
theorem force_smooth : ContDiff ℝ ∞ (force u p hu hp L hlim) :=
  SpacetimeGluing.smoothExtension_contDiff (tracedResidual_smooth u p hu hp L hlim)

/-- The force inherits unit spatial periods from the velocity and pressure. -/
theorem force_periodic
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn univ (force u p hu hp L hlim) := by
  apply SpacetimeGluing.smoothExtension_unit_periods (tracedResidual_smooth u p hu hp L hlim)
  intro t _ x i
  exact tracedResidual_periodic u p L hlim huper hpper t (mem_univ t) x i

/-- For every `t < 1` the force equals the past residual. -/
private theorem force_eq_pastResidual {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    force u p hu hp L hlim (t, x) = PastExtension.pastResidual u p (t, x) := by
  calc
    _ = tracedResidual u p L (t, x) :=
      SpacetimeGluing.smoothExtension_eqOn_past
        (tracedResidual_smooth u p hu hp L hlim)
        (show (t, x) ∈ SpacetimeGluing.past 1 from ⟨ht.le, mem_univ x⟩)
    _ = _ := SpacetimeEndpoint.extendTrace_of_lt (z := (t, x)) ht

/-- On `[0, 1)` the force is the residual of the activated fields. -/
theorem force_eq_activated_residual {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ℝ^3) :
    force u p hu hp L hlim (t, x) =
      navierStokesResidual (activatedVelocity u) (activatedPressure p) t x := by
  rw [force_eq_pastResidual u p hu hp L hlim ht1 x]
  exact PastExtension.pastResidual_eq_activated u p ht0 x

/-- The force vanishes for `t ≥ 2`. -/
theorem force_zero_from {t : ℝ} (ht : 2 ≤ t) (x : ℝ^3) :
    force u p hu hp L hlim (t, x) = 0 :=
  SpacetimeGluing.smoothExtension_zero_from
    (tracedResidual_smooth u p hu hp L hlim) (by linarith) x

/-- The force has compact support in future time. -/
theorem force_time_support : CompactFutureTimeSupport (force u p hu hp L hlim) :=
  ⟨2, by norm_num, fun t ht x ↦ force_zero_from u p hu hp L hlim ht x⟩

/-- Every spacetime derivative of the force at `t = 1` is the limit `L x n`. -/
theorem force_boundary_jets (n : ℕ) (x : ℝ^3) :
    iteratedFDeriv ℝ n (force u p hu hp L hlim) (1, x) = L x n := by
  calc
    _ = iteratedFDerivWithin ℝ n (tracedResidual u p L)
        (SpacetimeEndpoint.closedPast 1) (1, x) :=
      SpacetimeGluing.smoothExtension_iteratedFDeriv
        (tracedResidual_smooth u p hu hp L hlim) n
        ⟨mem_Iic.mpr (le_refl (1 : ℝ)), mem_univ x⟩
    _ = L x n := tracedResidual_boundary_jets u p hu hp L hlim n x

/-- For periodic, divergence-free fields with unbounded speed at `t = 1`, the force and the
activated fields satisfy `CandidateProperties`. -/
theorem candidate_properties
    (huper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hpper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, spatialDivergence u t x = 0)
    (hunbounded : SpeedUnboundedAtOne u) :
    CandidateProperties (activatedVelocity u) (activatedPressure p) (force u p hu hp L hlim) := by
  refine ⟨activatedVelocity_smooth u hu, activatedPressure_smooth p hp,
    (force_smooth u p hu hp L hlim).contDiffOn,
    activatedVelocity_periodic u _ huper, activatedPressure_periodic p _ hpper,
    ?_, activatedVelocity_zero_initial u, force_time_support u p hu hp L hlim,
    activatedVelocity_divergence_free u hu hdiv, ?_,
    activatedVelocity_speed_unbounded u hunbounded⟩
  · intro t _ x i
    exact force_periodic u p hu hp L hlim huper hpper t (mem_univ t) x i
  · intro t ht x
    exact (force_eq_activated_residual u p hu hp L hlim ht.1.le ht.2 x).symm

end Construction

end NavierStokes.CandidateFromLimits
