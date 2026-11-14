/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The lifted pressure-gradient space on ℝ³ × T

The cylinder `LiftDomain period = ℝ³ × (ℝ / period ℤ)` is covered by `LiftTangent = ℝ³ × ℝ`, and
smoothness of a field is expressed through its local lifts to the cover. For `κ : ℝ` and `m : ℝ³`
the lifted gradient of a scalar is `D φ = κ ∇_y φ + m ∂_θ φ`, the operator `D_i` of §3.6 of the
paper. `gradientSpace κ m` is the closed span in `LiftL2 period` of the L² classes of `D φ` for
smooth compactly supported tests; its orthogonal complement `divergenceFreeSpace` is the space of
weakly divergence-free fields, and `gradientProjection` is the Leray-type projection. Both spaces
are invariant under translations, so the projection commutes with them. The angular measure has
total mass `period`; renormalizing it rescales L² norms by a fixed factor and leaves the subspaces
and the projection unchanged.

## Main definitions

* `liftedGradient`: the differential expression `D φ = κ ∇_y φ + m ∂_θ φ`
* `translatedTest`: translation of a scalar test function on the cylinder
* `translation`: translation `f ↦ f (· + a)` as a linear isometry of `LiftL2 period`
* `testGradientGenerators`: the generators of the gradient space: L² classes of the lifted gradients
  `D_{κ,m} φ` of smooth compactly supported scalar test functions `φ`
* `testGradientLp`: the L² class of the lifted gradient of a smooth compact test
* `gradientSpace`: the closed span of the smooth test gradients
* `gradientProjection`: orthogonal projection onto the closed lifted gradient subspace
* `divergenceFreeSpace`: the concrete L² weak divergence-free subspace

## Main results

* `translation_add`: translations compose additively
* `testGradientLp_ae`: the L² class agrees almost everywhere with the lifted gradient
* `testGradientLp_mem_generators`: each test gradient class is a generator
* `gradientSpace_closed`: the gradient space is closed
* `testGradient_mem`: every generator lies in the gradient space
* `gradientSpace_translation_mem`: the gradient space is invariant under translation
* `gradientProjection_translation`: orthogonal pressure projection commutes with every spatial or
  angular translation
* `weak_divergence_test_integral`: orthogonality to the gradient space is the vanishing of the weak
  divergence integral against every smooth compact test

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

section

namespace Euler.LiftedGradientSpace

open MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology

/-- The spatial cylinder with one periodic angle coordinate. -/
abbrev LiftDomain (period : ℝ) := ℝ^3 × AddCircle period
/-- The four dimensional real covering space of the cylinder. -/
abbrev LiftTangent := ℝ^3 × ℝ

/-- The unit period is positive, so the unit cylinder `LiftDomain 1` has the instances of a
cylinder of positive period. -/
instance fact_zero_lt_one : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

variable (period : ℝ) [Fact (0 < period)]

/-- Product Lebesgue and angle Haar measure on the cylinder. -/
@[expose] def liftMeasure : Measure (LiftDomain period) :=
  (volume : Measure (ℝ^3)).prod (volume : Measure (AddCircle period))

/-- The cylinder measure is finite on compact sets. -/
instance liftMeasure_finiteOnCompacts : IsFiniteMeasureOnCompacts (liftMeasure period) := by
  unfold liftMeasure
  infer_instance

/-- The Hilbert space of square integrable ℝ³-valued fields on the cylinder. -/
abbrev LiftL2 := Lp (ℝ^3) 2 (liftMeasure period)

/-- The scalar field pulled back to covering coordinates centered at x. -/
@[expose] def localLift (φ : LiftDomain period → ℝ) (x : LiftDomain period) : LiftTangent → ℝ :=
  fun h ↦ φ (x.1 + h.1, x.2 + (h.2 : AddCircle period))

/-- The quotient covering map from the real tangent space to the cylinder. -/
@[expose] def coveringMap : LiftTangent → LiftDomain period :=
  fun z ↦ (z.1, (z.2 : AddCircle period))

omit [Fact (0 < period)] in
/-- The covering map is an open quotient map. -/
theorem coveringMap_isOpenQuotient : IsOpenQuotientMap (coveringMap period) :=
  IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk

omit [Fact (0 < period)] in
/-- A local lift at a covering image is a shift of the local lift at the origin. -/
private theorem localLift_cover (φ : LiftDomain period → ℝ) (z : LiftTangent) :
    localLift period φ (coveringMap period z) = fun h ↦ localLift period φ 0 (z + h) := by
  funext h
  simp [localLift, coveringMap]

omit [Fact (0 < period)] in
/-- The derivative of a local lift at a covering image is the derivative of the base lift there. -/
private theorem fderiv_localLift_cover (φ : LiftDomain period → ℝ) (z : LiftTangent) :
    fderiv ℝ (localLift period φ (coveringMap period z)) 0 =
      fderiv ℝ (localLift period φ 0) z := by
  rw [localLift_cover, fderiv_comp_add_left, add_zero]

/-- The differential expression `D φ = κ ∇_y φ + m ∂_θ φ`. -/
@[expose] def liftedGradient (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (x : LiftDomain period) : ℝ^3 :=
  WithLp.toLp 2 fun i ↦
    κ * fderiv ℝ (localLift period φ x) 0 (EuclideanSpace.single i 1, 0) +
      m i * fderiv ℝ (localLift period φ x) 0 (0, 1)

omit [Fact (0 < period)] in
/-- The lifted gradient of a scalar with smooth local lifts is continuous. -/
theorem liftedGradient_continuous (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (hφ : ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    Continuous (liftedGradient period κ m φ) := by
  apply (coveringMap_isOpenQuotient period).isQuotientMap.continuous_iff.mpr
  have hd : Continuous (fderiv ℝ (localLift period φ 0)) :=
    (hφ 0).continuous_fderiv (by simp)
  have hcomp : liftedGradient period κ m φ ∘ coveringMap period =
      fun z ↦ WithLp.toLp 2 fun i ↦
        κ * fderiv ℝ (localLift period φ 0) z (EuclideanSpace.single i 1, 0) +
          m i * fderiv ℝ (localLift period φ 0) z (0, 1) := by
    funext z
    simp only [Function.comp_def, liftedGradient, fderiv_localLift_cover]
  rw [hcomp]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  exact (continuous_const.mul (hd.clm_apply continuous_const)).add
    (continuous_const.mul (hd.clm_apply continuous_const))

omit [Fact (0 < period)] in
/-- The lifted gradient vanishes off the topological support. -/
private theorem liftedGradient_zero_of_notMem_tsupport (κ : ℝ) (m : ℝ^3)
    (φ : LiftDomain period → ℝ) (x : LiftDomain period) (hx : x ∉ tsupport φ) :
    liftedGradient period κ m φ x = 0 := by
  have hc : Continuous (fun h : LiftTangent ↦
      (x.1 + h.1, x.2 + (h.2 : AddCircle period))) :=
    (continuous_const.add continuous_fst).prodMk
      (continuous_const.add ((AddCircle.continuous_mk' period).comp continuous_snd))
  have ht : Filter.Tendsto (fun h : LiftTangent ↦
      (x.1 + h.1, x.2 + (h.2 : AddCircle period))) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto (0 : LiftTangent)
  have hz : localLift period φ x =ᶠ[𝓝 0] (fun _ : LiftTangent ↦ (0 : ℝ)) :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto ht
  have hd : fderiv ℝ (localLift period φ x) 0 = 0 := by
    rw [hz.fderiv_eq]
    simp
  simp [liftedGradient, hd]
  rfl

omit [Fact (0 < period)] in
/-- The lifted gradient of a compactly supported scalar is compactly supported. -/
private theorem liftedGradient_hasCompactSupport (κ : ℝ) (m : ℝ^3)
    (φ : LiftDomain period → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (liftedGradient period κ m φ) :=
  HasCompactSupport.intro hφ (liftedGradient_zero_of_notMem_tsupport period κ m φ)

/-- Every smooth compact test has a square integrable lifted gradient. -/
theorem liftedGradient_memLp (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    MemLp (liftedGradient period κ m φ) 2 (liftMeasure period) := by
  exact (liftedGradient_continuous period κ m φ hφ.2).memLp_of_hasCompactSupport
    (liftedGradient_hasCompactSupport period κ m φ hφ.1)

/-- Translation of a scalar test function on the cylinder. -/
def translatedTest (a : LiftDomain period) (φ : LiftDomain period → ℝ) :
    LiftDomain period → ℝ := fun x ↦ φ (x + a)

omit [Fact (0 < period)] in
/-- The local lift of a translated test is the local lift at the shifted center. -/
@[simp]
private theorem localLift_translated (a x : LiftDomain period) (φ : LiftDomain period → ℝ) :
    localLift period (translatedTest period a φ) x = localLift period φ (x + a) := by
  funext h
  change φ (x.1 + h.1 + a.1, x.2 + (h.2 : AddCircle period) + a.2) =
    φ (x.1 + a.1 + h.1, x.2 + a.2 + (h.2 : AddCircle period))
  congr 1
  exact Prod.ext (add_right_comm _ _ _) (add_right_comm _ _ _)

omit [Fact (0 < period)] in
/-- Translation preserves smooth compact tests. -/
private theorem smoothCompactTest_translated (a : LiftDomain period) (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    HasCompactSupport (translatedTest period a φ) ∧
      ∀ x, ContDiff ℝ ∞ (localLift period (translatedTest period a φ) x) := by
  refine ⟨hφ.1.comp_homeomorph (Homeomorph.addRight a), fun x ↦ ?_⟩
  rw [localLift_translated]
  exact hφ.2 (x + a)

omit [Fact (0 < period)] in
/-- The lifted gradient commutes with translation. -/
@[simp]
private theorem liftedGradient_translated (κ : ℝ) (m : ℝ^3) (a x : LiftDomain period)
    (φ : LiftDomain period → ℝ) :
    liftedGradient period κ m (translatedTest period a φ) x =
      liftedGradient period κ m φ (x + a) := by
  simp only [liftedGradient, localLift_translated]

/-- Cylinder translations preserve the measure. -/
theorem measurePreserving_translation (a : LiftDomain period) :
    MeasurePreserving (fun x : LiftDomain period ↦ x + a)
      (liftMeasure period) (liftMeasure period) := by
  exact (measurePreserving_add_right (volume : Measure (ℝ^3)) a.1).prod
    (measurePreserving_add_right (volume : Measure (AddCircle period)) a.2)

/-- Translation `f ↦ f (· + a)` as a linear isometry of `LiftL2 period`.
`Euler.Analysis.Cylinder.Lp.Translation.Basic` defines the same construction for general coefficient
spaces, parametrized by covering vectors. -/
@[expose] def translation (a : LiftDomain period) : LiftL2 period →ₗᵢ[ℝ] LiftL2 period :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : LiftDomain period ↦ x + a)
    (measurePreserving_translation period a)

/-- Translation agrees almost everywhere with the shifted function. -/
theorem translation_ae (a : LiftDomain period) (f : LiftL2 period) :
    translation period a f =ᵐ[liftMeasure period] fun x ↦ f (x + a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_translation period a)

/-- Translation preserves the L² norm. -/
theorem translation_norm (a : LiftDomain period) (f : LiftL2 period) :
    ‖translation period a f‖ = ‖f‖ :=
  (translation period a).norm_map f

/-- Translations compose additively. -/
theorem translation_add (a b : LiftDomain period) (f : LiftL2 period) :
    translation period a (translation period b f) = translation period (a + b) f := by
  apply Lp.ext
  filter_upwards [translation_ae period a (translation period b f),
    (measurePreserving_translation period a).quasiMeasurePreserving.ae
      (translation_ae period b f), translation_ae period (a + b) f] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, hx₃, add_assoc]

/-- Translation by zero is the identity. -/
@[simp]
theorem translation_zero (f : LiftL2 period) : translation period 0 f = f := by
  apply Lp.ext
  filter_upwards [translation_ae period 0 f] with x hx
  simpa only [add_zero] using hx

/-- The generators of the gradient space: L² classes of the lifted gradients `D_{κ,m} φ`
of smooth compactly supported scalar test functions `φ`. -/
@[expose] def testGradientGenerators (κ : ℝ) (m : ℝ^3) : Set (LiftL2 period) :=
  {g | ∃ φ : LiftDomain period → ℝ,
    (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) ∧
    g =ᵐ[liftMeasure period] liftedGradient period κ m φ}

/-- The L² class of the lifted gradient of a smooth compact test. -/
def testGradientLp (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) : LiftL2 period :=
  (liftedGradient_memLp period κ m φ hφ).toLp (liftedGradient period κ m φ)

/-- The L² class agrees almost everywhere with the lifted gradient. -/
theorem testGradientLp_ae (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    testGradientLp period κ m φ hφ =ᵐ[liftMeasure period] liftedGradient period κ m φ :=
  (liftedGradient_memLp period κ m φ hφ).coeFn_toLp

/-- Each test gradient class is a generator. -/
theorem testGradientLp_mem_generators (κ : ℝ) (m : ℝ^3) (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    testGradientLp period κ m φ hφ ∈ testGradientGenerators period κ m :=
  ⟨φ, hφ, testGradientLp_ae period κ m φ hφ⟩

/-- The closed span of the smooth test gradients. For `κ = 0` and `m = 0` every generator is zero,
so the space is `⊥`. -/
@[expose] def gradientSpace (κ : ℝ) (m : ℝ^3) : Submodule ℝ (LiftL2 period) :=
  (Submodule.span ℝ (testGradientGenerators period κ m)).topologicalClosure

/-- The gradient space is closed. -/
theorem gradientSpace_closed (κ : ℝ) (m : ℝ^3) :
    IsClosed (gradientSpace period κ m : Set (LiftL2 period)) :=
  (Submodule.span ℝ (testGradientGenerators period κ m)).isClosed_topologicalClosure

/-- The gradient space is complete, so it admits an orthogonal projection. -/
instance gradientSpace_complete (κ : ℝ) (m : ℝ^3) :
    CompleteSpace (gradientSpace period κ m) :=
  (gradientSpace_closed period κ m).completeSpace_coe

/-- Orthogonal projection onto the closed lifted gradient subspace. -/
@[expose] def gradientProjection (κ : ℝ) (m : ℝ^3) : LiftL2 period →L[ℝ] LiftL2 period :=
  (gradientSpace period κ m).starProjection

/-- Every generator lies in the gradient space. -/
theorem testGradient_mem (κ : ℝ) (m : ℝ^3) {g : LiftL2 period}
    (hg : g ∈ testGradientGenerators period κ m) : g ∈ gradientSpace period κ m :=
  (Submodule.span ℝ (testGradientGenerators period κ m)).le_topologicalClosure
    (Submodule.subset_span hg)

/-- Translating a generator gives a generator. -/
private theorem gradientGenerators_translated (κ : ℝ) (m : ℝ^3) (a : LiftDomain period)
    {g : LiftL2 period} (hg : g ∈ testGradientGenerators period κ m) :
    translation period a g ∈ testGradientGenerators period κ m := by
  obtain ⟨φ, hφ, hgφ⟩ := hg
  refine ⟨translatedTest period a φ, smoothCompactTest_translated period a φ hφ, ?_⟩
  filter_upwards [translation_ae period a g,
    (measurePreserving_translation period a).quasiMeasurePreserving.ae hgφ] with x hx₁ hx₂
  rw [hx₁, hx₂, liftedGradient_translated]

/-- The gradient space is invariant under translation. -/
theorem gradientSpace_translation_mem (κ : ℝ) (m : ℝ^3) (a : LiftDomain period)
    {g : LiftL2 period} (hg : g ∈ gradientSpace period κ m) :
    translation period a g ∈ gradientSpace period κ m := by
  let τ := (translation period a).toContinuousLinearMap
  have hspan : Submodule.span ℝ (testGradientGenerators period κ m) ≤
      (gradientSpace period κ m).comap τ.toLinearMap := by
    apply Submodule.span_le.2
    intro f hf
    exact testGradient_mem period κ m (gradientGenerators_translated period κ m a hf)
  have hclosed : IsClosed ((gradientSpace period κ m).comap τ.toLinearMap : Set (LiftL2 period)) :=
    (gradientSpace_closed period κ m).preimage τ.continuous
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) hg

/-- Translation maps the gradient space onto itself. -/
private theorem gradientSpace_map_translation (κ : ℝ) (m : ℝ^3) (a : LiftDomain period) :
    (gradientSpace period κ m).map (translation period a).toLinearMap =
      gradientSpace period κ m := by
  apply le_antisymm
  · rintro g ⟨f, hf, rfl⟩
    exact gradientSpace_translation_mem period κ m a hf
  · intro g hg
    refine ⟨translation period (-a) g, gradientSpace_translation_mem period κ m (-a) hg, ?_⟩
    change translation period a (translation period (-a) g) = g
    rw [translation_add, add_neg_cancel, translation_zero]

/-- Orthogonal pressure projection commutes with every spatial or angular translation. -/
theorem gradientProjection_translation (κ : ℝ) (m : ℝ^3) (a : LiftDomain period)
    (f : LiftL2 period) :
    translation period a (gradientProjection period κ m f) =
      gradientProjection period κ m (translation period a f) := by
  have hmap := gradientSpace_map_translation period κ m a
  let :
      ((gradientSpace period κ m).map
          (translation period a).toLinearMap).HasOrthogonalProjection := by
    rw [hmap]
    infer_instance
  simpa only [gradientProjection, hmap] using
    (translation period a).map_starProjection (gradientSpace period κ m) f

/-- The concrete L² weak divergence-free subspace. -/
@[expose] def divergenceFreeSpace (κ : ℝ) (m : ℝ^3) : Submodule ℝ (LiftL2 period) :=
  (gradientSpace period κ m).orthogonal

/-- Pressure cancellation in the concrete lifted L² space. -/
theorem pressure_pairing_zero (κ : ℝ) (m : ℝ^3) {p e : LiftL2 period}
    (hp : p ∈ gradientSpace period κ m) (he : e ∈ divergenceFreeSpace period κ m) :
    ⟪p, e⟫_ℝ = 0 := he p hp

/-- Each generator is orthogonal to the divergence-free space. -/
private theorem testGradient_pairing_zero (κ : ℝ) (m : ℝ^3) {g e : LiftL2 period}
    (hg : g ∈ testGradientGenerators period κ m) (he : e ∈ divergenceFreeSpace period κ m) :
    ⟪g, e⟫_ℝ = 0 :=
  pressure_pairing_zero period κ m (testGradient_mem period κ m hg) he

/-- Orthogonality to the gradient space is the vanishing of the weak divergence integral against
every smooth compact test. -/
theorem weak_divergence_test_integral (κ : ℝ) (m : ℝ^3) {e : LiftL2 period}
    (he : e ∈ divergenceFreeSpace period κ m) (φ : LiftDomain period → ℝ)
    (hφ : HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ (localLift period φ x)) :
    ∫ x, ⟪liftedGradient period κ m φ x, e x⟫_ℝ ∂liftMeasure period = 0 := by
  have hz := testGradient_pairing_zero period κ m
    (testGradientLp_mem_generators period κ m φ hφ) he
  rw [MeasureTheory.L2.inner_def] at hz
  rw [← hz]
  apply integral_congr_ae
  filter_upwards [testGradientLp_ae period κ m φ hφ] with x hx
  rw [hx]

end Euler.LiftedGradientSpace

end

end
