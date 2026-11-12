/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The periodic forced Navier–Stokes breakdown statement

The property bundle `CandidateProperties`, built on the spatial and space-time types and the
differential operators, describes a periodic flow that is smooth on `[0, 1)`, starts from rest and
has unbounded speed as `t ↑ 1`. The existence of such a flow is the periodic form of Corollary 10.6
of the paper; it is part of `NavierStokes.SelectedCandidateAssembly.selected_witness`.

The unit torus is represented by periodic functions on Euclidean three-space.
Time is the first coordinate in `SpaceTime`. Smoothness at time zero is relative
to the indicated closed half-domain. The PDE uses ordinary Frechet derivatives
and is imposed only at interior times `0 < t < 1`; the initial value is imposed
separately at `t = 0`. No arbitrary extension to negative time is differentiated
at the time-zero boundary.

The `ContDiff` scope's `∞` means all finite differentiability orders. In this
Mathlib version `⊤` would instead impose the stronger analytic order.

## Main definitions

* `navierStokesResidual`: the viscosity-one Navier–Stokes residual.
* `SpeedUnboundedAtOne`: unbounded speed as `t ↑ 1`.
* `CandidateProperties`: the regularity, periodicity, equation and blow-up conditions.

## Main results

* `SpeedUnboundedAtOne.not_agree_of_compact`: unbounded speed rules out agreement with a
  field smooth up to time one.
* `unbounded_speed_excludes_uniform_bound`: unbounded speed excludes every uniform bound.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Corollary 10.6, at viscosity one.
-/

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace NavierStokes.ProblemStatement

/-- Three-dimensional real Euclidean space with its Euclidean norm. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The first coordinate is time; the second is the lifted spatial coordinate. -/
abbrev SpaceTime := ℝ × Space

/-- A velocity field on space-time. -/
abbrev VelocityField := SpaceTime → Space
/-- A pressure field on space-time. -/
abbrev PressureField := SpaceTime → ℝ

/-- The standard unit coordinate vectors, fixing both the metric and periods. -/
def coordinateVector (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- Physical spacetime before the proposed singular time, including initial time. -/
def preSingularDomain : Set SpaceTime := Ico 0 1 ×ˢ univ

/-- The physical domain on which the prescribed force must be smooth. -/
def futureDomain : Set SpaceTime := Ici 0 ×ˢ univ

/-- Invariance under each of the three unit coordinate shifts. Quantifying over
every spatial point also gives the corresponding negative shifts. -/
def UnitSpatialPeriodsOn {V : Type*} (times : Set ℝ) (g : SpaceTime → V) : Prop :=
  ∀ t ∈ times, ∀ x : Space, ∀ i : Fin 3,
    g (t, x + coordinateVector i) = g (t, x)

/-- Ordinary time derivative, evaluated on the positive unit time direction.
It is used in the PDE only for `0 < t < 1`. -/
def temporalDerivative (u : VelocityField) (t : ℝ) (x : Space) : Space :=
  fderiv ℝ (fun s : ℝ ↦ u (s, x)) t 1

/-- Spatial Frechet derivative with time held fixed. -/
def spatialDerivative (u : VelocityField) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  fderiv ℝ (fun y : Space ↦ u (t, y)) x

/-- `(u · ∇)u`, the spatial derivative applied to the velocity vector. -/
def advection (u : VelocityField) (t : ℝ) (x : Space) : Space :=
  spatialDerivative u t x (u (t, x))

/-- Euclidean divergence `∑ᵢ ∂ᵢuᵢ`. -/
def spatialDivergence (u : VelocityField) (t : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, (spatialDerivative u t x (coordinateVector i)) i

/-- Euclidean gradient `∑ᵢ (∂ᵢp)eᵢ`. -/
def pressureGradient (p : PressureField) (t : ℝ) (x : Space) : Space :=
  ∑ i : Fin 3,
    (fderiv ℝ (fun y : Space ↦ p (t, y)) x (coordinateVector i)) • coordinateVector i

/-- Componentwise Euclidean Laplacian `∑ᵢ ∂ᵢ∂ᵢu`. -/
def spatialLaplacian (u : VelocityField) (t : ℝ) (x : Space) : Space :=
  ∑ i : Fin 3,
    fderiv ℝ (fun y : Space ↦ spatialDerivative u t y (coordinateVector i))
      x (coordinateVector i)

/-- The physical Navier–Stokes residual at viscosity exactly one. -/
def navierStokesResidual (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) : Space :=
  temporalDerivative u t x + advection u t x - spatialLaplacian u t x +
    pressureGradient p t x

/-- A common finite upper endpoint for the force's future time support,
uniformly over space. Spatial support is not required to be compact in the lift. -/
def CompactFutureTimeSupport (f : VelocityField) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x : Space, f (t, x) = 0

/-- Pointwise expression of unbounded speed arbitrarily near time one from
below. Both the threshold and the time-neighborhood radius are arbitrary. -/
def SpeedUnboundedAtOne (u : VelocityField) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ δ : ℝ, 0 < δ →
    ∃ t : ℝ, ∃ x : Space, t ∈ Ioo 0 1 ∧ 1 - δ < t ∧ M < ‖u (t, x)‖

/-- A velocity with unbounded speed as `t ↑ 1` and support in a fixed compact set
`K` before time one agrees with no field smooth on the closed future half-space:
such a field is bounded on `[0, 1] × K`. -/
theorem SpeedUnboundedAtOne.not_agree_of_compact {u v : VelocityField} {K : Set Space}
    (hu : SpeedUnboundedAtOne u) (hK : IsCompact K)
    (hs : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x ∉ K, u (t, x) = 0)
    (hv : ContDiffOn ℝ ∞ v futureDomain) :
    ¬ (∀ t ∈ Ico (0 : ℝ) 1, ∀ x, u (t, x) = v (t, x)) := by
  intro heq
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ futureDomain := fun _ hz ↦ ⟨hz.1.1, mem_univ _⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hv.continuousOn.mono hsub)
  have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t, x, ht, _, hlarge⟩ := hu (max M 1) hpos 1 zero_lt_one
  have hx : x ∈ K := by
    by_contra hnot
    rw [hs t ⟨ht.1.le, ht.2⟩ x hnot, norm_zero] at hlarge
    exact (not_lt_of_ge hpos.le) hlarge
  have hb := hM (t, x) ⟨⟨ht.1.le, ht.2.le⟩, hx⟩
  rw [heq t ⟨ht.1.le, ht.2⟩ x] at hlarge
  exact (not_lt_of_ge (hb.trans (le_max_left M 1))) hlarge

/-- Every field in this proposition is an explicit regularity, periodicity,
support, equation, initial-value, or blow-up condition. No existence is asserted
by introducing the proposition. -/
structure CandidateProperties (u : VelocityField) (p : PressureField)
    (f : VelocityField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  force_smooth : ContDiffOn ℝ ∞ f futureDomain
  velocity_periodic : UnitSpatialPeriodsOn (Ico 0 1) u
  pressure_periodic : UnitSpatialPeriodsOn (Ico 0 1) p
  force_periodic : UnitSpatialPeriodsOn (Ici 0) f
  zero_initial_velocity : ∀ x : Space, u (0, x) = 0
  force_time_support : CompactFutureTimeSupport f
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space,
    navierStokesResidual u p t x = f (t, x)
  speed_unbounded : SpeedUnboundedAtOne u

/-- Relative smoothness gives ordinary smoothness at every interior spacetime
point, where the ordinary derivatives in the equation are evaluated. -/
theorem smooth_at_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g preSingularDomain)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) :
    ContDiffAt ℝ ∞ g (t, x) := by
  exact hg.contDiffAt (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) Filter.univ_mem)

/-- The residual definition reduces to zero for zero velocity and pressure. -/
@[simp] theorem zero_residual (t : ℝ) (x : Space) :
    navierStokesResidual (fun _ ↦ 0) (fun _ ↦ 0) t x = 0 := by
  simp [navierStokesResidual, temporalDerivative, advection, spatialLaplacian,
    spatialDerivative, pressureGradient]

/-- The quantified blow-up condition excludes every uniform finite bound on
the physical presingular domain. This does not assert that the condition holds. -/
theorem unbounded_speed_excludes_uniform_bound {u : VelocityField}
    (h : SpeedUnboundedAtOne u) :
    ¬ ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, ‖u (t, x)‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hpositive : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨t, x, ht, _, hlarge⟩ := h (max C 1) hpositive 1 zero_lt_one
  have hbound := (hC t ⟨ht.1.le, ht.2⟩ x).trans (le_max_left C 1)
  exact (not_lt_of_ge hbound) hlarge

end NavierStokes.ProblemStatement
