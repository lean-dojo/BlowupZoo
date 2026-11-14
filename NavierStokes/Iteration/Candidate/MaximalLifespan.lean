/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Periodic.Uniqueness

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Maximal classical lifespan of the periodic candidate

Any field with `CandidateProperties`, such as the periodic model of the selected construction at
viscosity one, is a classical periodic solution on `[0, 1)` from rest, and its lifespan one is
maximal: no classical solution with the same force and datum lives past time one
(`candidate_no_solution_after_one`, `maximal_lifespan_eq_one`), and every shorter solution is a
restriction of it. The argument is that of the closing paragraph of the proof of Corollary 10.6,
at viscosity one: periodic energy uniqueness identifies any competitor with the candidate before
time one, and a continuous periodic field would have bounded speed up to time one.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Corollary 10.6, last paragraph.
-/

noncomputable section

open Set
open scoped Topology ContDiff

namespace NavierStokes.MaximalLifespan

open ProblemStatement PeriodicIntegration

/-- The slab `[0, T) × ℝ³`. -/
noncomputable def lifespanDomain (T : ℝ) : Set SpaceTime := Ico 0 T ×ˢ univ

/-- A finite, positive classical lifespan for the exact viscosity-one PDE.
The initial datum is a spatial velocity field; the pressure is a witness. -/
structure ClassicalSolution (f : VelocityField) (initial : ℝ^3 → ℝ^3)
    (T : ℝ) (u : VelocityField) (p : PressureField) : Prop where
  /-- The classical lifespan is positive. -/
  lifespan_pos : 0 < T
  /-- Velocity is jointly smooth on `[0, T) × ℝ³`. -/
  velocity_smooth : ContDiffOn ℝ ∞ u (lifespanDomain T)
  /-- Pressure is jointly smooth on `[0, T) × ℝ³`. -/
  pressure_smooth : ContDiffOn ℝ ∞ p (lifespanDomain T)
  /-- Velocity has unit spatial periods at each time in `[0, T)`. -/
  velocity_periodic : UnitSpatialPeriodsOn (Ico (0 : ℝ) T) u
  /-- Pressure has unit spatial periods at each time in `[0, T)`. -/
  pressure_periodic : UnitSpatialPeriodsOn (Ico (0 : ℝ) T) p
  /-- Velocity at time zero equals the prescribed initial datum. -/
  initial_velocity : ∀ x : ℝ^3, u (0, x) = initial x
  /-- Velocity is divergence-free at every time in `[0, T)`. -/
  divergence_free : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : ℝ^3, spatialDivergence u t x = 0
  /-- The viscosity-one momentum equation holds pointwise for `0 < t < T`. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3,
    navierStokesResidual u p t x = f (t, x)

/-- Two velocity fields agree on `[0, T) × ℝ³`. -/
noncomputable def VelocityAgreesOn (T : ℝ) (u v : VelocityField) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) T, ∀ x : ℝ^3, u (t, x) = v (t, x)

/-- An extension has a strictly larger time interval and preserves the
velocity on the entire original interval. Its pressure may have a different
time-dependent spatially constant normalization. -/
noncomputable def HasClassicalExtension (f : VelocityField) (initial : ℝ^3 → ℝ^3)
    (T : ℝ) (u : VelocityField) : Prop :=
  ∃ S : ℝ, ∃ v : VelocityField, ∃ q : PressureField,
    T < S ∧ ClassicalSolution f initial S v q ∧ VelocityAgreesOn T u v

/-- A classical solution on `[0, T)` with no classical extension beyond `T`. -/
noncomputable def IsMaximalClassicalSolution (f : VelocityField) (initial : ℝ^3 → ℝ^3)
    (T : ℝ) (u : VelocityField) (p : PressureField) : Prop :=
  ClassicalSolution f initial T u p ∧ ¬HasClassicalExtension f initial T u

/-- A classical solution on `[0, T)` restricts to one on `[0, S)` for `0 < S ≤ T`. -/
theorem ClassicalSolution.restrict {f : VelocityField} {initial : ℝ^3 → ℝ^3}
    {S T : ℝ} {u : VelocityField} {p : PressureField}
    (h : ClassicalSolution f initial T u p) (hS : 0 < S) (hST : S ≤ T) :
    ClassicalSolution f initial S u p := by
  have hsub : lifespanDomain S ⊆ lifespanDomain T := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans_le hST⟩, hz.2⟩
  exact ⟨hS, h.velocity_smooth.mono hsub, h.pressure_smooth.mono hsub,
    fun t ht ↦ h.velocity_periodic t ⟨ht.1, ht.2.trans_le hST⟩,
    fun t ht ↦ h.pressure_periodic t ⟨ht.1, ht.2.trans_le hST⟩, h.initial_velocity,
    fun t ht ↦ h.divergence_free t ⟨ht.1, ht.2.trans_le hST⟩,
    fun t ht ↦ h.navier_stokes t ⟨ht.1, ht.2.trans_le hST⟩⟩

/-- Any two classical solutions agree on their common interval.
This is derived by restriction to each compact subinterval and the proved
energy uniqueness theorem. Only velocity equality is asserted. -/
private theorem ClassicalSolution.agree_on_overlap {f : VelocityField} {initial : ℝ^3 → ℝ^3}
    {T S : ℝ} {u v : VelocityField} {p q : PressureField}
    (hu : ClassicalSolution f initial T u p) (hv : ClassicalSolution f initial S v q) :
    VelocityAgreesOn (min T S) u v := by
  intro t ht x
  have htT : t < T := (lt_min_iff.mp ht.2).1
  have htS : t < S := (lt_min_iff.mp ht.2).2
  have hsubT : PeriodicUniqueness.slab 0 t ⊆ lifespanDomain T := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans_lt htT⟩, hz.2⟩
  have hsubS : PeriodicUniqueness.slab 0 t ⊆ lifespanDomain S := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans_lt htS⟩, hz.2⟩
  exact PeriodicUniqueness.classical_uniqueness_on_Icc
    (hu.velocity_smooth.mono hsubT) (hv.velocity_smooth.mono hsubS)
    (hu.pressure_smooth.mono hsubT) (hv.pressure_smooth.mono hsubS)
    (fun r hr ↦ hu.velocity_periodic r ⟨hr.1, hr.2.trans_lt htT⟩)
    (fun r hr ↦ hv.velocity_periodic r ⟨hr.1, hr.2.trans_lt htS⟩)
    (fun r hr ↦ hu.pressure_periodic r ⟨hr.1, hr.2.trans_lt htT⟩)
    (fun r hr ↦ hv.pressure_periodic r ⟨hr.1, hr.2.trans_lt htS⟩)
    (fun r hr ↦ hu.divergence_free r ⟨hr.1.le, hr.2.trans htT⟩)
    (fun r hr ↦ hv.divergence_free r ⟨hr.1.le, hr.2.trans htS⟩)
    (fun r hr ↦ hu.navier_stokes r ⟨hr.1, hr.2.trans htT⟩)
    (fun r hr ↦ hv.navier_stokes r ⟨hr.1, hr.2.trans htS⟩)
    (fun y ↦ (hu.initial_velocity y).trans (hv.initial_velocity y).symm) t ⟨ht.1, le_rfl⟩ x

/-- The candidate is a classical solution on `[0, 1)` from rest. -/
private theorem candidate_is_classical_solution {u : VelocityField} {p : PressureField}
    {f : VelocityField} (h : CandidateProperties u p f) :
    ClassicalSolution f (fun _ ↦ 0) 1 u p :=
  ⟨zero_lt_one, h.velocity_smooth, h.pressure_smooth, h.velocity_periodic,
    h.pressure_periodic, h.zero_initial_velocity, h.divergence_free, h.navier_stokes⟩

/-- Compactness bounds a relatively continuous periodic field on an entire
closed time slab, uniformly over all spatial points. -/
theorem periodic_bound_on_slab {V : Type*} [NormedAddCommGroup V]
    {g : SpaceTime → V} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b ×ˢ (univ : Set ℝ^3)))
    (hperiod : UnitSpatialPeriodsOn (Icc a b) g) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x : ℝ^3, ‖g (t, x)‖ ≤ B := by
  have hK : IsCompact (toSpace '' cube) :=
    (show IsCompact cube from isCompact_Icc).image toSpace.continuous
  have hgK : ContinuousOn g (Icc a b ×ˢ (toSpace '' cube)) :=
    hg.mono (fun z hz ↦ ⟨hz.1, mem_univ z.2⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hgK
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht x
  obtain ⟨z, hz, hzx⟩ := PeriodicUniqueness.exists_cube_representative
    (f := fun y : ℝ^3 ↦ g (t, y)) (fun i y ↦ hperiod t ht y i) x
  have hzK : z ∈ toSpace '' cube := by
    refine ⟨toSpace.symm z, ?_, toSpace.apply_symm_apply z⟩
    exact ⟨fun i ↦ (hz i).1, fun i ↦ (hz i).2⟩
  calc
    ‖g (t, x)‖ = ‖g (t, z)‖ := congrArg norm hzx.symm
    _ ≤ B := hB (t, z) ⟨ht, hzK⟩
    _ ≤ max B 1 := le_max_left _ _

/-- Unbounded speed rules out even a continuous periodic extension through
time one, once agreement with the original field is known. -/
theorem unbounded_excludes_continuous_extension {u v : VelocityField}
    (h : SpeedUnboundedAtOne u)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ^3)))
    (hpv : UnitSpatialPeriodsOn (Icc (0 : ℝ) 1) v)
    (hagrees : VelocityAgreesOn 1 u v) : False := by
  obtain ⟨B, _, hB⟩ := periodic_bound_on_slab hv hpv
  apply unbounded_speed_excludes_uniform_bound h
  refine ⟨B, ?_⟩
  intro t ht x
  rw [hagrees t ht x]
  exact hB t ⟨ht.1, ht.2.le⟩ x

/-- No classical solution for the same force and datum can have lifespan
larger than one. Uniqueness supplies the required pre-one agreement. -/
private theorem candidate_no_solution_after_one {u v : VelocityField} {p q : PressureField}
    {f : VelocityField} {T : ℝ} (h : CandidateProperties u p f) (hT : 1 < T)
    (hv : ClassicalSolution f (fun _ ↦ 0) T v q) : False := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ^3) ⊆ lifespanDomain T := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩
  exact unbounded_excludes_continuous_extension h.speed_unbounded
    (hv.velocity_smooth.continuousOn.mono hsub)
    (fun t ht ↦ hv.velocity_periodic t ⟨ht.1, ht.2.trans_lt hT⟩)
    fun t ht x ↦ (hv.agree_on_overlap (candidate_is_classical_solution h) t
      ⟨ht.1, lt_min (ht.2.trans hT) ht.2⟩ x).symm

/-- Every classical solution with the candidate's force and datum has lifespan at most one. -/
private theorem candidate_all_lifespans_le_one {u v : VelocityField} {p q : PressureField}
    {f : VelocityField} {T : ℝ} (h : CandidateProperties u p f)
    (hv : ClassicalSolution f (fun _ ↦ 0) T v q) : T ≤ 1 :=
  le_of_not_gt fun hT ↦ candidate_no_solution_after_one h hT hv

/-- The given lifespan-one solution is maximal under extension of its
velocity. Pressure representatives are not compared. -/
theorem candidate_is_maximal {u : VelocityField} {p : PressureField}
    {f : VelocityField} (h : CandidateProperties u p f) :
    IsMaximalClassicalSolution f (fun _ ↦ 0) 1 u p := by
  refine ⟨candidate_is_classical_solution h, ?_⟩
  rintro ⟨T, v, q, hT, hv, _⟩
  exact candidate_no_solution_after_one h hT hv

/-- Any shorter classical solution is extended by the candidate field. -/
private theorem candidate_extends_shorter_solution {u v : VelocityField} {p q : PressureField}
    {f : VelocityField} {T : ℝ} (h : CandidateProperties u p f)
    (hv : ClassicalSolution f (fun _ ↦ 0) T v q) (hT : T < 1) :
    HasClassicalExtension f (fun _ ↦ 0) T v := by
  refine ⟨1, u, p, hT, candidate_is_classical_solution h, ?_⟩
  simpa only [min_eq_left hT.le] using hv.agree_on_overlap (candidate_is_classical_solution h)

/-- Every maximal classical solution for these data has exactly lifespan one. -/
theorem maximal_lifespan_eq_one {u v : VelocityField} {p q : PressureField}
    {f : VelocityField} {T : ℝ} (h : CandidateProperties u p f)
    (hv : IsMaximalClassicalSolution f (fun _ ↦ 0) T v q) : T = 1 := by
  refine (candidate_all_lifespans_le_one h hv.1).antisymm (le_of_not_gt fun hT ↦ ?_)
  exact hv.2 (candidate_extends_shorter_solution h hv.1 hT)

end NavierStokes.MaximalLifespan
