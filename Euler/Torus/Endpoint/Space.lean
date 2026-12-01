/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointSpace.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TorusFourier
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The space of the endpoint problem in `L²` of time and label

A velocity that is square integrable in time and label lies in `TorusEuler.endpointTorusSpace` when
its time mean and its divergence vanish against test functions. By
`TorusEuler.mem_endpointTorusSpace_iff_slices`, this means `∫₀ᵀ v(t, a) dt = 0` for almost every
label `a` and, for each smooth periodic `p`, `∫ ⟨∇p(a), v(t, a)⟩ da = 0` for almost every time `t`.
The subspace is closed (`TorusEuler.isClosed_endpointTorusSpace`), and
`Euler.Torus.Endpoint.WeakInstantaneous` and `Euler.Torus.Endpoint.RecoveryAssembly` state the weak
problem with it.

## Motivation

In Appendix A of the paper the unknown velocity of the endpoint problem satisfies `v = ℛ v`
with `ℛ = ℙ𝒬`: it is divergence-free in the label, and its time mean vanishes at each label,
which is the end condition `z(1) = 0` for `z = J v`. In which space does this make sense for a
velocity that is only square integrable in time and label? This module defines that space, as
a closed subspace of `L²` of the product of the time interval and the torus, and shows what
membership means on slices. The weak solution of the projected problem of Theorem A.1 lives in
this space, and coercivity is used on it.

## The idea

A square integrable function has no values on a single time or at a single label, so both
constraints are written with test functions. The time mean vanishes if the integral of each
component of `v` against every bounded measurable function of the label alone is zero. The
divergence vanishes if the integral of `v` against `η(t) ∇p(a)` is zero for every bounded
measurable `η` of time and every smooth periodic potential `p`. Each test is a bounded linear
functional, so the common kernel is a closed subspace. By Fubini's theorem, and because the
indicator functions of measurable sets are among the tests, the first family of tests says
that `∫₀ᵀ v(t, a) dt = 0` for almost every label `a`, and the second that for each `p` the
pairing `∫ ⟨∇p, v(t, ·)⟩` over the torus vanishes for almost every time `t`.

## Main results

* **definition** `TorusEuler.endpointTorusMeasure`: the product of Lebesgue measure on `(0, T]`
  and the Haar probability measure of the torus `𝕋³`; `TorusEuler.EndpointTorusL2` is `L²` of
  it with values in `ℝ³`.
* **definition** `TorusEuler.EndpointSmoothPotential`: a smooth periodic function on `ℝ³`, the
  test potential of the weak divergence; `TorusEuler.endpointPotentialGradient` is its gradient
  as a continuous field on the torus.
* **definition** `TorusEuler.endpointTorusSpace`: the subspace of `L²` of time and label of the
  fields with time mean zero and weak divergence zero, the range of `ℙ𝒬` in `L²`.
* **lemma** `TorusEuler.isClosed_endpointTorusSpace`: this subspace is closed.
* **lemma** `TorusEuler.mem_endpointTorusSpace_iff_slices`: `v` lies in it if and only if
  `∫₀ᵀ v(t, a) dt = 0` for almost every label `a` and, for every smooth periodic `p`,
  `∫ ⟨∇p(a), v(t, a)⟩ da = 0` for almost every time `t`.
* **lemma** `TorusEuler.endpointTorusMeanTests_iff_ae_zero` and
  `TorusEuler.endpointTorusDivergenceTests_iff_ae_zero`: the same for each of the two families
  of tests alone.
* **lemma** `TorusEuler.isOpenQuotientMap_toUnitTorus`: the map `ℝ³ → 𝕋³` is an open quotient
  map, so a function on the torus is continuous as soon as its lift is.

## Relations

The module uses the torus, its measure and the lift of periodic functions from
`Euler.Torus.Fourier.TorusFourier` (`TorusEuler.unitTorusMeasure`,
`TorusEuler.SpatiallyPeriodic.existsUnique_torusFunction`). The fixed-time form of the
divergence constraint, `TorusEuler.endpointSpatialSolenoidal`, and the slices of an element of
`endpointTorusSpace` are in `Euler.Torus.Endpoint.SpaceCompatibility`. The space is used by
`Euler.Torus.Endpoint.WeakInstantaneous` (the equation (A.9) at almost every time),
`Euler.Torus.Endpoint.RecoveryAssembly` (the continuous representative),
`Euler.Torus.Endpoint.MixedProjection` and `Euler.Torus.Endpoint.ConcreteProjection` (the
projection `ℙ𝒬` on Hölder fields with values in paths agrees with the orthogonal projection
onto this space), and `Euler.Torus.Paper.MeanStatements`. The potentials and their gradients
are also the test functions of the Leray projection in `Euler.Torus.Endpoint.PeriodicLerayL2`
and in the folders `Fourier/`, `Induction/` and `Paper/`.

## What stays open

Only the space is defined here. The orthogonal projection onto it, its Fourier description
and the solution of the projected problem are in later modules. In the membership criterion
the set of exceptional times depends on the potential `p`; one common set of full measure for
all potentials is obtained in `Euler.Torus.Endpoint.SpaceCompatibility`
(`TorusEuler.ae_endpointSpatialSlice_solenoidal`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

/-- The product of restricted time volume and spatial Haar probability.

It is the measure on `ℝ × 𝕋³` that is Lebesgue measure on the time interval `(0, T]` times the
Haar probability measure of the torus of labels. The weak form of the endpoint problem is
posed in `L²` of this measure. -/
noncomputable def endpointTorusMeasure (T : ℝ) : Measure (ℝ × UnitAddTorus (Fin 3)) :=
  (volume.restrict (Ioc 0 T)).prod unitTorusMeasure

/-- The space `L²((0, T] × 𝕋³; ℝ³)` of velocities that are square integrable in time and label
together. The weak solution of the endpoint problem is an element of it. -/
noncomputable abbrev EndpointTorusL2 (T : ℝ) := Lp Vec3 2 (endpointTorusMeasure T)

/-- The measure of time and label is finite: its total mass is the length of the time
interval. -/
instance endpointTorusMeasure_finite (T : ℝ) : IsFiniteMeasure (endpointTorusMeasure T) := by
  unfold endpointTorusMeasure unitTorusMeasure
  infer_instance

/-- Scalar factors for the time-mean and distributional divergence tests. -/
abbrev EndpointBoundedTest (α : Type*) [MeasurableSpace α] :=
  { f : α → ℝ // Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C }

/-- A smooth periodic scalar potential on the Euclidean lift of the torus.

It is a smooth function on `ℝ³` that is invariant under the translations of `ℤ³`. Its gradient
is the test field of the weak divergence: a field of `L²` is divergence-free when it is
orthogonal to the gradients of all such potentials. -/
structure EndpointSmoothPotential where
  lift : Vec3 → ℝ
  smooth : ContDiff ℝ ∞ lift
  periodic : SpatiallyPeriodic lift

/-- The map from `ℝ³` to the torus `𝕋³` is an open quotient map. So a function on the torus is
continuous if its composition with this map is continuous. The modules that pass from periodic
functions on `ℝ³` to functions on the torus use it for that. -/
theorem isOpenQuotientMap_toUnitTorus : IsOpenQuotientMap toUnitTorus := by
  have h : IsOpenQuotientMap
      (Pi.map fun _ : Fin 3 => fun x : ℝ => (x : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isOpenQuotientMap

/-- The gradient of a smooth periodic potential is periodic. -/
theorem EndpointSmoothPotential.periodic_gradient (p : EndpointSmoothPotential) :
    SpatiallyPeriodic (gradient p.lift) := by
  intro n x
  let a := latticeVector n
  have hf := ((p.smooth.differentiable (by simp)) (x + a)).hasFDerivAt
  have h := hf.comp x ((hasFDerivAt_id x).add_const a)
  have heq : (fun z => p.lift (z + a)) = p.lift := funext (p.periodic n)
  change HasFDerivAt (fun z => p.lift (z + a)) _ x at h
  rw [heq, ContinuousLinearMap.comp_id] at h
  exact congrArg (InnerProductSpace.toDual ℝ Vec3).symm h.fderiv.symm

/-- The gradient on the torus obtained from the gradient of a smooth periodic lift.

For a smooth periodic potential `p` it is the continuous field on `𝕋³` whose value at the class
of `x` is `∇p(x)`. These fields are the tests of the weak divergence in the folder; they span
the gradients that the Leray projection removes. It exists because the gradient of a periodic
function is periodic, and it is continuous because the map to the torus is an open quotient
map. -/
noncomputable def endpointPotentialGradient (p : EndpointSmoothPotential) :
    C(UnitAddTorus (Fin 3), Vec3) := by
  let h := p.periodic_gradient.existsUnique_torusFunction
  let g := h.exists.choose
  have hg : ∀ x, g (toUnitTorus x) = gradient p.lift x := h.exists.choose_spec
  refine ⟨g, isOpenQuotientMap_toUnitTorus.continuous_comp_iff.mp ?_⟩
  change Continuous (fun x => g (toUnitTorus x))
  simp only [hg]
  exact (InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
    ((p.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_fderiv (by simp))

/-- The gradient field on the torus takes at the class of `x` the value of the gradient of the
potential at `x`. -/
@[simp]
theorem endpointPotentialGradient_toUnitTorus (p : EndpointSmoothPotential) (x : Vec3) :
    endpointPotentialGradient p (toUnitTorus x) = gradient p.lift x :=
  p.periodic_gradient.existsUnique_torusFunction.exists.choose_spec x

/-- For a bounded measurable function `φ` of the label, the field `(t, a) ↦ φ(a) eᵢ`, with `eᵢ`
a coordinate vector, is square integrable in time and label. It is the test field of the time
mean of the component `i`. -/
theorem memLp_endpointMeanTest (T : ℝ) (i : Fin 3)
    (φ : EndpointBoundedTest (UnitAddTorus (Fin 3))) :
    MemLp (fun q : ℝ × UnitAddTorus (Fin 3) => φ.val q.2 • EuclideanSpace.single i (1 : ℝ))
      2 (endpointTorusMeasure T) := by
  obtain ⟨C, hC⟩ := φ.property.2
  refine MemLp.of_bound ?_ (C * ‖EuclideanSpace.single i (1 : ℝ)‖) ?_
  · exact (((φ.property.1.comp measurable_snd).aestronglyMeasurable).smul
      aestronglyMeasurable_const)
  · exact ae_of_all _ fun q => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC q.2) (norm_nonneg _)

/-- For a bounded measurable function `η` of time and a smooth periodic potential `p`, the field
`(t, a) ↦ η(t) ∇p(a)` is square integrable in time and label. It is the test field of the weak
divergence. -/
theorem memLp_endpointDivergenceTest (T : ℝ)
    (η : EndpointBoundedTest ℝ) (p : EndpointSmoothPotential) :
    MemLp (fun q : ℝ × UnitAddTorus (Fin 3) => η.val q.1 • endpointPotentialGradient p q.2)
      2 (endpointTorusMeasure T) := by
  obtain ⟨C, hC⟩ := η.property.2
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (endpointPotentialGradient p).continuous.continuousOn
  refine MemLp.of_bound ?_ (C * D) ?_
  · exact (((η.property.1.comp measurable_fst).aestronglyMeasurable).smul
      (((endpointPotentialGradient p).continuous.measurable.comp measurable_snd).aestronglyMeasurable))
  · exact ae_of_all _ fun q => by
      rw [norm_smul]
      exact mul_le_mul (hC q.1) (hD q.2 (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hC q.1))

/-- The componentwise time-mean test against a spatial scalar. -/
noncomputable def endpointTorusMeanTest (T : ℝ) (i : Fin 3)
    (φ : EndpointBoundedTest (UnitAddTorus (Fin 3))) : EndpointTorusL2 T →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_endpointMeanTest T i φ).toLp _)

/-- The weak spatial divergence test against a separated time factor and potential. -/
noncomputable def endpointTorusDivergenceTest (T : ℝ)
    (η : EndpointBoundedTest ℝ) (p : EndpointSmoothPotential) : EndpointTorusL2 T →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_endpointDivergenceTest T η p).toLp _)

private theorem endpointTorus_inner_test_eq (T : ℝ)
    {f : ℝ × UnitAddTorus (Fin 3) → Vec3} (hf : MemLp f 2 (endpointTorusMeasure T))
    (v : EndpointTorusL2 T) :
    innerSL ℝ (hf.toLp f) v = ∫ q, ⟪f q, v q⟫_ℝ ∂endpointTorusMeasure T := by
  rw [innerSL_apply_apply, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun q hq => congrArg (fun z => ⟪z, v q⟫_ℝ) hq)

/-- The time-mean test of `v` is the integral over time and label of `φ(a) vᵢ(t, a)`. -/
theorem endpointTorusMeanTest_apply (T : ℝ) (i : Fin 3)
    (φ : EndpointBoundedTest (UnitAddTorus (Fin 3))) (v : EndpointTorusL2 T) :
    endpointTorusMeanTest T i φ v = ∫ q, φ.val q.2 * (v q) i ∂endpointTorusMeasure T := by
  rw [endpointTorusMeanTest, endpointTorus_inner_test_eq T]
  congr 1
  funext q
  simp [real_inner_smul_left, EuclideanSpace.inner_single_left]

/-- The divergence test of `v` is the integral over time and label of
`η(t) ⟨∇p(a), v(t, a)⟩`. -/
theorem endpointTorusDivergenceTest_apply (T : ℝ)
    (η : EndpointBoundedTest ℝ) (p : EndpointSmoothPotential) (v : EndpointTorusL2 T) :
    endpointTorusDivergenceTest T η p v =
      ∫ q, η.val q.1 * ⟪endpointPotentialGradient p q.2, v q⟫_ℝ ∂endpointTorusMeasure T := by
  rw [endpointTorusDivergenceTest, endpointTorus_inner_test_eq T]
  simp only [real_inner_smul_left]

/-- The mean-zero time paths with weakly solenoidal spatial velocity.

It is the subspace of `L²((0, T] × 𝕋³; ℝ³)` on which all time-mean tests and all divergence
tests vanish: the velocities `v` with `∫₀ᵀ v(t, a) dt = 0` at almost every label and weak
divergence zero at almost every time (`mem_endpointTorusSpace_iff_slices`). In the paper it is
the range of `ℛ = ℙ𝒬` in `L²`, the space of the label velocities `v = ∂ₜz` of displacements
with `z(0) = z(T) = 0` and `divₐ z = 0`. The weak solution of the endpoint problem is an
element of it. -/
noncomputable def endpointTorusSpace (T : ℝ) : Submodule ℝ (EndpointTorusL2 T) :=
  (⨅ i, ⨅ φ, (endpointTorusMeanTest T i φ).ker) ⊓
    (⨅ η, ⨅ p, (endpointTorusDivergenceTest T η p).ker)

/-- The space of the endpoint problem is a closed subspace of `L²` of time and label, as an
intersection of kernels of bounded linear functionals. So it has an orthogonal projection, and
the Lax-Milgram theorem applies on it. -/
theorem isClosed_endpointTorusSpace (T : ℝ) :
    IsClosed (endpointTorusSpace T : Set (EndpointTorusL2 T)) := by
  simp only [endpointTorusSpace, Submodule.coe_inf, Submodule.coe_iInf]
  exact (isClosed_iInter fun i => isClosed_iInter fun φ => (endpointTorusMeanTest T i φ).isClosed_ker).inter
    (isClosed_iInter fun η => isClosed_iInter fun p => (endpointTorusDivergenceTest T η p).isClosed_ker)

private theorem forall_boundedTest_mul_integral_eq_zero_iff {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    (∀ φ : EndpointBoundedTest α, (∫ x, φ.val x * f x ∂μ) = 0) ↔ f =ᵐ[μ] 0 := by
  constructor
  · intro h
    apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    let φ : EndpointBoundedTest α :=
      ⟨s.indicator (fun _ => 1), measurable_const.indicator hs, 1, fun x => by
        by_cases hx : x ∈ s <;> simp [hx]⟩
    rw [← integral_indicator hs]
    simpa only [φ, ← indicator_mul_left, one_mul] using h φ
  · intro h φ
    exact (integral_congr_ae (h.mono fun x hx => by
      change f x = 0 at hx
      rw [hx, mul_zero])).trans (integral_zero α ℝ)

private theorem integrable_endpointTorus_inner_test (T : ℝ)
    {f : ℝ × UnitAddTorus (Fin 3) → Vec3} (hf : MemLp f 2 (endpointTorusMeasure T))
    (v : EndpointTorusL2 T) : Integrable (fun q => ⟪f q, v q⟫_ℝ) (endpointTorusMeasure T) :=
  (L2.integrable_inner (hf.toLp f) v).congr
    (hf.coeFn_toLp.mono fun q hq => congrArg (fun z => ⟪z, v q⟫_ℝ) hq)

/-- The time-mean tests detect the vanishing time integral at almost every label.

For `v` in `L²((0, T] × 𝕋³; ℝ³)`: all time-mean tests of `v` vanish if and only if
`∫₀ᵀ v(t, a) dt = 0` for almost every label `a`. This is the end condition `z(T) = 0` of the
displacement `z = J v`, label by label; it is the first half of
`mem_endpointTorusSpace_iff_slices`. The proof exchanges the integrals by Fubini's theorem
and tests against indicator functions of sets of labels. -/
theorem endpointTorusMeanTests_iff_ae_zero (T : ℝ) (v : EndpointTorusL2 T) :
    (∀ i φ, endpointTorusMeanTest T i φ v = 0) ↔
      (fun a => ∫ t in Ioc (0 : ℝ) T, v (t, a)) =ᵐ[unitTorusMeasure] 0 := by
  have hv : Integrable v (endpointTorusMeasure T) := (Lp.memLp v).integrable one_le_two
  have hmean (i : Fin 3) :
      Integrable (fun a => (∫ t in Ioc (0 : ℝ) T, v (t, a)) i) unitTorusMeasure := by
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using
      hv.integral_prod_right.const_inner (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
  have htest (i : Fin 3) (φ : EndpointBoundedTest (UnitAddTorus (Fin 3))) :
      endpointTorusMeanTest T i φ v =
        ∫ a, φ.val a * (∫ t in Ioc (0 : ℝ) T, v (t, a)) i ∂unitTorusMeasure := by
    have hprod : Integrable (fun q : ℝ × UnitAddTorus (Fin 3) => φ.val q.2 * (v q) i)
        (endpointTorusMeasure T) := by
      simpa only [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul] using
        integrable_endpointTorus_inner_test T (memLp_endpointMeanTest T i φ) v
    rw [endpointTorusMeanTest_apply]
    change (∫ q, _ ∂(volume.restrict (Ioc (0 : ℝ) T)).prod unitTorusMeasure) = _
    rw [integral_prod_symm _ hprod]
    apply integral_congr_ae
    filter_upwards [hv.prod_left_ae] with a ha
    rw [integral_const_mul]
    congr 1
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using
      integral_inner (𝕜 := ℝ) ha (EuclideanSpace.single i (1 : ℝ))
  simp_rw [htest, forall_boundedTest_mul_integral_eq_zero_iff (hmean _)]
  change (∀ i : Fin 3, ∀ᵐ a ∂unitTorusMeasure, (∫ t in Ioc (0 : ℝ) T, v (t, a)) i = 0) ↔
    ∀ᵐ a ∂unitTorusMeasure, (∫ t in Ioc (0 : ℝ) T, v (t, a)) = 0
  rw [← Filter.eventually_all]
  apply Filter.eventually_congr
  filter_upwards with a
  exact ⟨fun h => PiLp.ext fun i => h i, fun h i => congrArg (fun z : Vec3 => z i) h⟩

/-- At each fixed smooth periodic potential, the divergence tests detect the spatial
pairing's vanishing at almost every time.

For `v` in `L²((0, T] × 𝕋³; ℝ³)` and a smooth periodic potential `p`: the divergence tests of
`v` with `p` vanish for all bounded measurable factors of time if and only if
`∫ ⟨∇p(a), v(t, a)⟩ da = 0` for almost every time `t`. It is the second half of
`mem_endpointTorusSpace_iff_slices`. The proof exchanges the integrals by Fubini's theorem
and tests against indicator functions of sets of times. -/
theorem endpointTorusDivergenceTests_iff_ae_zero (T : ℝ) (v : EndpointTorusL2 T)
    (p : EndpointSmoothPotential) :
    (∀ η, endpointTorusDivergenceTest T η p v = 0) ↔
      (fun t => ∫ a, ⟪endpointPotentialGradient p a, v (t, a)⟫_ℝ ∂unitTorusMeasure) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) T)] 0 := by
  let g : ℝ × UnitAddTorus (Fin 3) → ℝ := fun q => ⟪endpointPotentialGradient p q.2, v q⟫_ℝ
  let one : EndpointBoundedTest ℝ := ⟨fun _ => 1, measurable_const, 1, fun _ => by simp⟩
  have hg : Integrable g (endpointTorusMeasure T) := by
    simpa only [g, one, one_smul] using
      integrable_endpointTorus_inner_test T (memLp_endpointDivergenceTest T one p) v
  have htest (η : EndpointBoundedTest ℝ) :
      endpointTorusDivergenceTest T η p v =
        ∫ t in Ioc (0 : ℝ) T, η.val t * ∫ a, g (t, a) ∂unitTorusMeasure := by
    have hprod : Integrable (fun q : ℝ × UnitAddTorus (Fin 3) => η.val q.1 * g q)
        (endpointTorusMeasure T) := by
      simpa only [g, real_inner_smul_left] using
        integrable_endpointTorus_inner_test T (memLp_endpointDivergenceTest T η p) v
    rw [endpointTorusDivergenceTest_apply]
    change (∫ q, η.val q.1 * g q ∂(volume.restrict (Ioc (0 : ℝ) T)).prod unitTorusMeasure) = _
    rw [integral_prod _ hprod]
    simp only [g, integral_const_mul]
  simp_rw [htest]
  exact forall_boundedTest_mul_integral_eq_zero_iff hg.integral_prod_left

/-- Membership imposes zero time integral at almost every label and vanishing
spatial gradient pairing at almost every time for each smooth periodic test.

A velocity `v` in `L²((0, T] × 𝕋³; ℝ³)` lies in `endpointTorusSpace T` if and only if
`∫₀ᵀ v(t, a) dt = 0` for almost every label `a` and, for every smooth periodic potential `p`,
`∫ ⟨∇p(a), v(t, a)⟩ da = 0` for almost every time `t`. The set of exceptional times may depend
on `p`. The later modules read the two constraints of the endpoint problem from this
criterion. The proof applies Fubini's theorem to each test and uses that a function whose
integral against every bounded measurable function vanishes is zero almost everywhere. -/
theorem mem_endpointTorusSpace_iff_slices (T : ℝ) (v : EndpointTorusL2 T) :
    v ∈ endpointTorusSpace T ↔
      ((fun a => ∫ t in Ioc (0 : ℝ) T, v (t, a)) =ᵐ[unitTorusMeasure] 0) ∧
      ∀ p : EndpointSmoothPotential,
        (fun t => ∫ a, ⟪endpointPotentialGradient p a, v (t, a)⟫_ℝ ∂unitTorusMeasure) =ᵐ[
          volume.restrict (Ioc (0 : ℝ) T)] 0 := by
  simp only [endpointTorusSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, endpointTorusMeanTests_iff_ae_zero]
  rw [forall_comm (α := EndpointBoundedTest ℝ) (β := EndpointSmoothPotential)]
  simp only [endpointTorusDivergenceTests_iff_ae_zero]

end TorusEuler
