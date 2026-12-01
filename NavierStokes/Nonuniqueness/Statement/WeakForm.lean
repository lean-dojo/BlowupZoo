/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Statement.Energy
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# The weak form of Definition 1

For a suitable Leray–Hopf solution `sol` of the unforced problem with horizon one whose velocity
is smooth on the open slab, the velocity `velocity sol` with the classical gradient
`gradient sol` satisfies the weak form of Definition 1 against every smooth compactly supported
divergence-free test field `v` vanishing near `t = 1` (`weakForm`).

The test field on spacetime `ℝ^(3 + 1)` is `spacetimeField v`, a solenoidal weak momentum test of
the library, and the library's weak momentum equation gives the identity with the integrand
`-⟨u, ∂ₜv⟩ - ⟨u ⊗ u, ∇v⟩ + ⟨Du, ∇v⟩`. On every slice of `(0, 1)` the stored gradient `Du` is the
classical one almost everywhere, and `-∫ ⟨u ⊗ u, ∇v⟩ = ∫ ⟨(u·∇)u, v⟩` because the slice is
divergence-free (tested with `⟨u, v⟩`). Each of the three space integrals is integrable in time on
`(0, 1)`: on `(0, 1) × ℝ³` the time-derivative term is dominated by `C (‖u‖² + 1_K)` and the
gradient term by `C (∑ⱼ ‖∂ⱼu‖² + 3 · 1_K)`, with `K` the support of `v`, which the energy bounds
make integrable, and the convective term is the library's integrable slice minus the other two.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3). Definition 1, property 1.
-/

@[expose] public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common
open scoped ContDiff ENNReal Topology

namespace NavierStokes.Nonuniqueness.Statement

/-! ### The test field -/

section TestField

open PDE

variable {v : ℝ → ℝ^3 → ℝ^3}

/-- A linear map applied to `y` is `∑ⱼ yⱼ` times its values on the coordinate vectors. -/
theorem clm_apply_eq_sum (w : ℝ^3 →L[ℝ] ℝ^3) (y : ℝ^3) :
    w y = ∑ j, y j • w (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- The time derivative of a smooth field is its spacetime derivative in the direction `(1, 0)`. -/
theorem hasDerivAt_time (hv : ContDiff ℝ ∞ (uncurry v)) (t : ℝ) (x : ℝ^3) :
    HasDerivAt (fun s ↦ v s x) (fderiv ℝ (uncurry v) (t, x) (1, 0)) t :=
  ((hv.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)) :)

/-- The time derivative of a smooth field is its spacetime derivative in the direction `(1, 0)`. -/
theorem deriv_time (hv : ContDiff ℝ ∞ (uncurry v)) (t : ℝ) (x : ℝ^3) :
    deriv (fun s ↦ v s x) t = fderiv ℝ (uncurry v) (t, x) (1, 0) :=
  (hasDerivAt_time hv t x).deriv

/-- The spatial derivative of a slice of a smooth field is the spatial part of its spacetime
derivative. -/
theorem fderiv_slice (hv : ContDiff ℝ ∞ (uncurry v)) (t : ℝ) (x : ℝ^3) :
    fderiv ℝ (v t) x =
      (fderiv ℝ (uncurry v) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^3)) := by
  have hcomp : v t = uncurry v ∘ fun y ↦ (t, y) := rfl
  rw [hcomp, fderiv_comp x (hv.differentiable (by simp) _) (by fun_prop)]
  congr 1
  exact (hasFDerivAt_prodMk_right t x).fderiv

/-- `∂ⱼ v(t, x)` is the spacetime derivative in the direction `(0, eⱼ)`. -/
theorem partialDeriv_slice (hv : ContDiff ℝ ∞ (uncurry v)) (j : Fin 3) (t : ℝ)
    (x : ℝ^3) :
    LerayHopf.partialDeriv j (v t) x =
      fderiv ℝ (uncurry v) (t, x) (0, EuclideanSpace.single j 1) := by
  rw [LerayHopf.partialDeriv, fderiv_slice hv]
  rfl

/-- The test field on spacetime: `(t, x) ↦ v t x` with time in coordinate `0`. -/
noncomputable def spacetimeField (v : ℝ → ℝ^3 → ℝ^3) (z : ℝ^(3 + 1)) : ℝ^3 :=
  v (z 0) (spatialPart z)

/-- The spacetime test field at `(t, x)`. -/
theorem spacetimeField_timeSpaceCons (t : ℝ) (x : ℝ^3) :
    spacetimeField v (timeSpaceCons t x) = v t x := by
  simp [spacetimeField]

/-- The spacetime test field is `uncurry v` after the time-space splitting. -/
theorem spacetimeField_eq :
    spacetimeField v = uncurry v ∘ timeSpaceContinuousLinearEquiv 3 := by
  funext z
  simp [spacetimeField, timeSpaceContinuousLinearEquiv_apply, PDE.time_apply]

/-- The spacetime test field is smooth. -/
theorem contDiff_spacetimeField (hv : ContDiff ℝ ∞ (uncurry v)) :
    ContDiff ℝ ∞ (spacetimeField v) := by
  rw [spacetimeField_eq]
  exact hv.comp (timeSpaceContinuousLinearEquiv 3).contDiff

/-- The spacetime test field has compact support. -/
theorem hasCompactSupport_spacetimeField (hvc : HasCompactSupport (uncurry v)) :
    HasCompactSupport (spacetimeField v) := by
  rw [spacetimeField_eq]
  exact hvc.comp_homeomorph (timeSpaceContinuousLinearEquiv 3).toHomeomorph

/-- The time derivative of the spacetime test field at `(t, x)`. -/
theorem timeDerivative_spacetimeField (hv : ContDiff ℝ ∞ (uncurry v)) (t : ℝ)
    (x : ℝ^3) :
    timeDerivative 3 (spacetimeField v) (timeSpaceCons t x) = deriv (fun s ↦ v s x) t := by
  have hd := (contDiff_spacetimeField hv).differentiable (by simp)
  ext i
  rw [timeDerivative_apply, partialDeriv_timeSpaceCons_eq_deriv (fun y ↦ spacetimeField v y i)
    x t ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (hd _))]
  simp only [spacetimeField_timeSpaceCons]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_time hv t x)).deriv).trans (by rw [deriv_time hv]; rfl)

/-- The spatial gradient of the spacetime test field at `(t, x)`: entry `(i, j)` is
`(∂ⱼ v(t, x))ᵢ`. -/
theorem spatialVelocityGradient_spacetimeField (hv : ContDiff ℝ ∞ (uncurry v))
    (t : ℝ) (x : ℝ^3) (i j : Fin 3) :
    spatialVelocityGradient 3 (spacetimeField v) (timeSpaceCons t x) (i, j) =
      LerayHopf.partialDeriv j (v t) x i := by
  have hd := (contDiff_spacetimeField hv).differentiable (by simp)
  rw [spatialVelocityGradient_apply, ← partialDeriv_timeSpaceCons_spatial j
    (fun y ↦ spacetimeField v y i) t x
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (hd _))]
  simp only [spacetimeField_timeSpaceCons]
  change fderiv ℝ (fun y ↦ v t y i) x _ = _
  have hvt : Differentiable ℝ (v t) := (hv.comp (contDiff_prodMk_right t)).differentiable (by simp)
  rw [PDE.Analysis.fderiv_coordinate (hvt x)]
  rfl

/-- The spatial divergence of the spacetime test field at `(t, x)`. -/
theorem spatialDivergence_spacetimeField (hv : ContDiff ℝ ∞ (uncurry v)) (t : ℝ)
    (x : ℝ^3) :
    spatialDivergence 3 (spacetimeField v) (timeSpaceCons t x) =
      LerayHopf.divergence (v t) x := by
  rw [spatialDivergence_apply, LerayHopf.divergence]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := spatialVelocityGradient_spacetimeField hv t x i i
  rwa [spatialVelocityGradient_apply] at h

/-- A test field of the statement is a solenoidal weak momentum test of the library. -/
theorem isSolenoidalWeakMomentumTest_spacetimeField (hv : ContDiff ℝ ∞ (uncurry v))
    (hvc : HasCompactSupport (uncurry v)) (hvT : tsupport (uncurry v) ⊆ Iio 1 ×ˢ univ)
    (hdiv : ∀ t x, LerayHopf.divergence (v t) x = 0) :
    NavierStokes.IsSolenoidalWeakMomentumTest 1 (spacetimeField v) := by
  refine ⟨⟨contDiff_spacetimeField hv, hasCompactSupport_spacetimeField hvc, fun x ↦ ?_⟩,
    fun t x ↦ ?_⟩
  · rw [spacetimeField_timeSpaceCons]
    exact image_eq_zero_of_notMem_tsupport (f := uncurry v) (x := (1, x))
      fun h ↦ lt_irrefl (1 : ℝ) (hvT h).1
  · change spatialDivergence 3 (spacetimeField v) (timeSpaceCons t x) = 0
    rw [spatialDivergence_spacetimeField hv, hdiv]

end TestField

/-! ### The integrand on a slice -/

section Slice

variable {u₀ : ℝ^3 → ℝ^3} {hu₀ : DistributionallyDivergenceFree u₀}
  {sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)} {v : ℝ → ℝ^3 → ℝ^3}

/-- The convective pairing `⟨u ⊗ u, ∇v⟩` is `⟨u, ∇v(u)⟩`. -/
theorem inner_outer_spatialVelocityGradient (hv : ContDiff ℝ ∞ (uncurry v)) (t : ℝ)
    (x a : ℝ^3) :
    inner ℝ (spatialOuterProduct a a)
        (spatialVelocityGradient 3 (spacetimeField v) (timeSpaceCons t x)) =
      inner ℝ a (fderiv ℝ (v t) x a) := by
  rw [clm_apply_eq_sum (fderiv ℝ (v t) x) a]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    spatialOuterProduct_apply, spatialVelocityGradient_spacetimeField hv, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LerayHopf.partialDeriv]
  ring

/-- On a slice of `(0, 1)` the pairing of the stored weak gradient with `∇v` is
`∑ⱼ ⟨∂ⱼu, ∂ⱼv⟩` almost everywhere. -/
theorem inner_du_ae_eq (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1)
    (hv : ContDiff ℝ ∞ (uncurry v)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂volume, inner ℝ (sol.Du (timeSpaceCons t x))
        (spatialVelocityGradient 3 (spacetimeField v) (timeSpaceCons t x)) =
      ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x) := by
  filter_upwards [du_slice_ae_eq hu hT ht] with x hx
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    spatialVelocityGradient_spacetimeField hv, hx]
  exact Finset.sum_comm

/-- The library integrand of the weak momentum equation for the unforced problem. -/
theorem integrand_eq (hv : ContDiff ℝ ∞ (uncurry v)) (t : ℝ) (x : ℝ^3) :
    solenoidalWeakMomentumIntegrand (unforcedProblem u₀ hu₀) sol.u sol.Du (spacetimeField v) t x =
      -inner ℝ (velocity sol t x) (deriv (fun s ↦ v s x) t) -
        inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x)) +
        inner ℝ (sol.Du (timeSpaceCons t x))
          (spatialVelocityGradient 3 (spacetimeField v) (timeSpaceCons t x)) := by
  simp only [solenoidalWeakMomentumIntegrand, weakMomentumIntegrand,
    inviscidWeakMomentumIntegrand, unforcedProblem_forcing, unforcedProblem_kinematicViscosity,
    timeDerivative_spacetimeField hv, inner_outer_spatialVelocityGradient hv, zero_mul,
    inner_zero_left, sub_zero, one_mul]
  rfl

/-- The spatial projection of the support of the test field. -/
def spatialSupport (v : ℝ → ℝ^3 → ℝ^3) : Set (ℝ^3) :=
  Prod.snd '' tsupport (uncurry v)

/-- The spatial projection of the support is compact. -/
theorem isCompact_spatialSupport (hvc : HasCompactSupport (uncurry v)) :
    IsCompact (spatialSupport v) :=
  hvc.isCompact.image continuous_snd

/-- Off the spatial projection of the support the test field vanishes. -/
theorem apply_eq_zero_of_notMem {x : ℝ^3} (hx : x ∉ spatialSupport v) (t : ℝ) :
    v t x = 0 :=
  image_eq_zero_of_notMem_tsupport (f := uncurry v) (x := (t, x)) fun h ↦ hx ⟨_, h, rfl⟩

/-- Off the spatial projection of the support the derivative of the test field vanishes. -/
theorem fderiv_eq_zero_of_notMem {x : ℝ^3} (hx : x ∉ spatialSupport v) (t : ℝ) :
    fderiv ℝ (uncurry v) (t, x) = 0 := by
  by_contra h
  exact hx ⟨_, support_fderiv_subset ℝ (Function.mem_support.mpr h), rfl⟩

/-- A continuous function vanishing off the spatial projection of the support is integrable. -/
theorem integrable_of_vanish (hvc : HasCompactSupport (uncurry v)) {f : ℝ^3 → ℝ}
    (hf : Continuous f) (h0 : ∀ x ∉ spatialSupport v, f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_spatialSupport hvc) h0)

/-- On a slice of `(0, 1)` the space integral of the library integrand is
`-∫ ⟨u, ∂ₜv⟩ + ∫ ∑ⱼ ⟨∂ⱼu, ∂ⱼv⟩ + ∫ ⟨(u·∇)u, v⟩`. -/
theorem slice_eq (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1)
    (hv : ContDiff ℝ ∞ (uncurry v)) (hvc : HasCompactSupport (uncurry v)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    solenoidalWeakMomentumSlice (unforcedProblem u₀ hu₀) sol.u sol.Du (spacetimeField v) t =
      -(∫ x, inner ℝ (velocity sol t x) (deriv (fun s => v s x) t)) +
        (∫ x, ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x)) +
        (∫ x, inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (v t x)) := by
  have hus := contDiff_velocity hu ht
  have hvt : ContDiff ℝ ∞ (v t) := hv.comp (contDiff_prodMk_right t)
  have cu : Continuous (velocity sol t) := hus.continuous
  have cDu : Continuous (fderiv ℝ (velocity sol t)) := hus.continuous_fderiv (by simp)
  have cv : Continuous (v t) := hvt.continuous
  have cDv : Continuous (fderiv ℝ (v t)) := hvt.continuous_fderiv (by simp)
  have cDV : Continuous fun x ↦ fderiv ℝ (uncurry v) (t, x) :=
    (hv.continuous_fderiv (by simp)).comp (Continuous.prodMk_right t)
  have hDv0 : ∀ x ∉ spatialSupport v, fderiv ℝ (v t) x = 0 := fun x hx ↦ by
    rw [fderiv_slice hv, fderiv_eq_zero_of_notMem hx, ContinuousLinearMap.zero_comp]
  have hA : (fun x ↦ inner ℝ (velocity sol t x) (deriv (fun s => v s x) t)) =
      fun x ↦ inner ℝ (velocity sol t x) (fderiv ℝ (uncurry v) (t, x) (1, 0)) :=
    funext fun x ↦ by rw [deriv_time hv]
  have IA : Integrable fun x ↦ inner ℝ (velocity sol t x) (deriv (fun s => v s x) t) := by
    rw [hA]
    refine integrable_of_vanish hvc (cu.inner (cDV.clm_apply continuous_const)) fun x hx ↦ ?_
    simp [fderiv_eq_zero_of_notMem hx]
  have IN : Integrable fun x ↦ inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x)) :=
    integrable_of_vanish hvc (cu.inner (cDv.clm_apply cu)) fun x hx ↦ by simp [hDv0 x hx]
  have IC : Integrable fun x ↦ inner ℝ (fderiv ℝ (velocity sol t) x (velocity sol t x)) (v t x) :=
    integrable_of_vanish hvc ((cDu.clm_apply cu).inner cv) fun x hx ↦ by
      simp [apply_eq_zero_of_notMem hx]
  have IB : Integrable fun x ↦
      ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x) := by
    refine integrable_of_vanish hvc (continuous_finsetSum _ fun j _ ↦
      (cDu.clm_apply continuous_const).inner (cDv.clm_apply continuous_const)) fun x hx ↦ ?_
    simp [LerayHopf.partialDeriv, hDv0 x hx]
  -- the slice is divergence-free, tested with `⟨u, v⟩`
  have hψ : ContDiff ℝ ∞ fun y ↦ inner ℝ (velocity sol t y) (v t y) := hus.inner ℝ hvt
  have hψc : HasCompactSupport fun y ↦ inner ℝ (velocity sol t y) (v t y) :=
    HasCompactSupport.intro (isCompact_spatialSupport hvc) fun x hx ↦ by
      simp [apply_eq_zero_of_notMem hx]
  have hdf := isDivergenceFree_velocity hT ⟨ht.1.le, ht.2.le⟩ _ hψ hψc
  have hdf' : (∫ x, inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x))) +
      ∫ x, inner ℝ (fderiv ℝ (velocity sol t) x (velocity sol t x)) (v t x) = 0 := by
    rw [← integral_add IN IC, ← hdf]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [fderiv_inner_apply ℝ (hus.differentiable (by simp) x) (hvt.differentiable (by simp) x)]
  have hCeq : (fun x ↦ inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (v t x)) =
      fun x ↦ inner ℝ (fderiv ℝ (velocity sol t) x (velocity sol t x)) (v t x) :=
    funext fun x ↦ by rw [clm_apply_eq_sum (fderiv ℝ (velocity sol t) x)]; rfl
  have hslice : solenoidalWeakMomentumSlice (unforcedProblem u₀ hu₀) sol.u sol.Du
      (spacetimeField v) t = ∫ x, (-inner ℝ (velocity sol t x) (deriv (fun s => v s x) t) -
        inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x)) +
        ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x)) := by
    refine integral_congr_ae ?_
    filter_upwards [inner_du_ae_eq hu hT hv ht] with x hx
    rw [← hx]
    exact integrand_eq hv t x
  have e1 : (∫ x, (-inner ℝ (velocity sol t x) (deriv (fun s => v s x) t) -
        inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x)) +
        ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x))) =
      (∫ x, (-inner ℝ (velocity sol t x) (deriv (fun s => v s x) t) -
        inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x)))) +
      ∫ x, ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x) :=
    integral_add (IA.neg.sub IN) IB
  have e2 : (∫ x, (-inner ℝ (velocity sol t x) (deriv (fun s => v s x) t) -
        inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x)))) =
      (∫ x, -inner ℝ (velocity sol t x) (deriv (fun s => v s x) t)) -
        ∫ x, inner ℝ (velocity sol t x) (fderiv ℝ (v t) x (velocity sol t x)) :=
    integral_sub IA.neg IN
  rw [hslice, e1, e2, integral_neg, hCeq]
  linarith

end Slice

/-! ### Integrability in time -/

section Integrability

variable {u₀ : ℝ^3 → ℝ^3} {hu₀ : DistributionallyDivergenceFree u₀}
  {sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)} {v : ℝ → ℝ^3 → ℝ^3}

/-- The product of Lebesgue measure on `(0, 1)` with Lebesgue measure on `ℝ³` is Lebesgue measure
on `(0, 1) × ℝ³`. -/
private theorem prod_restrict_Ioo :
    (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure (ℝ^3)) =
      volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (ℝ^3))) := by
  rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]

/-- A function continuous on the open slab is measurable for the product measure on
`(0, 1) × ℝ³`. -/
private theorem aestronglyMeasurable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ^3 → E} (hf : ContinuousOn f (Ioo 0 1 ×ˢ univ)) :
    AEStronglyMeasurable f ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  rw [prod_restrict_Ioo]
  exact hf.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)

/-- On `(0, 1)` the energy `∫ ‖u(t)‖²` is at most twice the initial energy. -/
private theorem integral_norm_sq_velocity_le (hT : (sol.T : ℝ) = 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ x, ‖velocity sol t x‖ ^ 2 ≤ 2 * initialKineticEnergy (unforcedProblem u₀ hu₀) := by
  have htT : t ∈ Icc 0 (sol.T : ℝ) := mem_Icc_T hT ⟨ht.1.le, ht.2.le⟩
  have hE := sol.energy_inequality htT
  have hF : forceWork (unforcedProblem u₀ hu₀) sol.u t = 0 := by
    simp [forceWork, forcePowerDensity]
  rw [hF, add_zero, unforcedProblem_kinematicViscosity, one_mul] at hE
  have hD : 0 ≤ ∫ s in Icc 0 t, weakGradientDissipation sol.Du s :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ integral_nonneg fun x ↦ by
      simp only [weakGradientDissipationDensity]; positivity
  have hK : kineticEnergy sol.u t = (1 / 2 : ℝ) * ∫ x, ‖velocity sol t x‖ ^ 2 := by
    rw [kineticEnergy, ← integral_const_mul]
    rfl
  linarith

/-- `‖u‖²` is integrable on `(0, 1) × ℝ³`. -/
private theorem integrable_norm_sq_velocity (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1) :
    Integrable (fun z : ℝ × ℝ^3 ↦ ‖velocity sol z.1 z.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ^3 ↦ ‖velocity sol z.1 z.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
    aestronglyMeasurable_of_continuousOn ((contDiffOn_velocity hu).continuousOn.norm.pow 2)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (memLp_velocity hT ⟨ht.1.le, ht.2.le⟩).integrable_norm_pow (by norm_num)
  · refine Integrable.of_bound hm.norm.integral_prod_right'
      (2 * initialKineticEnergy (unforcedProblem u₀ hu₀)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [norm_pow, norm_norm]
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ by positivity)]
    exact integral_norm_sq_velocity_le hT ht

/-- `∑ⱼ ‖∂ⱼu‖²` is integrable on `(0, 1) × ℝ³`. -/
private theorem integrable_norm_sq_gradient (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1) :
    Integrable (fun z : ℝ × ℝ^3 ↦ ∑ j, ‖gradient sol z.1 z.2 j‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  have hc := continuousOn_gradient hu
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ^3 ↦ ∑ j, ‖gradient sol z.1 z.2 j‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
    aestronglyMeasurable_of_continuousOn (continuousOn_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp_continuousOn hc).norm.pow 2))
  have hslice : ∀ t ∈ Ioo (0 : ℝ) 1, Integrable (fun x ↦ ‖sol.Du (timeSpaceCons t x)‖ ^ 2) :=
    fun t ht ↦ (sol.gradient_memLp_at (t := t) ⟨ht.1, by rw [hT]; exact ht.2.le⟩
      ).integrable_norm_pow (by norm_num)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hslice t ht).congr (norm_du_sq_ae_eq hu hT ht)
  · have hD : IntegrableOn (weakGradientDissipation sol.Du) (Ioo 0 1) :=
      sol.weakGradientDissipation_integrableOn.mono_set fun s hs ↦ ⟨hs.1.le, by
        rw [hT]; exact hs.2.le⟩
    refine hD.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    rw [weakGradientDissipation]
    refine integral_congr_ae ?_
    filter_upwards [norm_du_sq_ae_eq hu hT ht] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hx

/-- The support of the test field has finite measure for the product measure on
`(0, 1) × ℝ³`. -/
private theorem integrable_indicator_tsupport (hvc : HasCompactSupport (uncurry v)) :
    Integrable ((tsupport (uncurry v)).indicator fun _ ↦ (1 : ℝ))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  refine (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
    (integrableOn_const ?_)
  rw [prod_restrict_Ioo]
  exact ((Measure.restrict_apply_le _ _).trans_lt hvc.isCompact.measure_lt_top).ne

/-- The time-derivative pairing `⟨u, ∂ₜv⟩` is integrable on `(0, 1) × ℝ³`. -/
private theorem integrable_timeTerm (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1)
    (hv : ContDiff ℝ ∞ (uncurry v)) (hvc : HasCompactSupport (uncurry v)) :
    Integrable (fun z : ℝ × ℝ^3 ↦ inner ℝ (velocity sol z.1 z.2) (deriv (fun s ↦ v s z.2) z.1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  obtain ⟨M, hM⟩ := (hv.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hvc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have heq : (fun z : ℝ × ℝ^3 ↦ inner ℝ (velocity sol z.1 z.2) (deriv (fun s ↦ v s z.2) z.1)) =
      fun z ↦ inner ℝ (uncurry (velocity sol) z) (fderiv ℝ (uncurry v) z (1, 0)) :=
    funext fun z ↦ by rw [deriv_time hv]; rfl
  rw [heq]
  refine Integrable.mono' (((integrable_norm_sq_velocity hu hT).add
    (integrable_indicator_tsupport hvc)).const_mul M) ?_ (ae_of_all _ fun z ↦ ?_)
  · exact aestronglyMeasurable_of_continuousOn ((contDiffOn_velocity hu).continuousOn.inner
      (((hv.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn))
  · simp only [Pi.add_apply]
    by_cases hz : z ∈ tsupport (uncurry v)
    · rw [indicator_of_mem hz]
      have h1 : ‖fderiv ℝ (uncurry v) z (1, 0)‖ ≤ M :=
        ((fderiv ℝ (uncurry v) z).le_opNorm _).trans (by simpa using hM z)
      have h2 := (norm_inner_le_norm (𝕜 := ℝ) (uncurry (velocity sol) z)
        (fderiv ℝ (uncurry v) z (1, 0))).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      have h3 : ‖uncurry (velocity sol) z‖ ≤ ‖velocity sol z.1 z.2‖ ^ 2 + 1 := by
        change ‖velocity sol z.1 z.2‖ ≤ _
        nlinarith [norm_nonneg (velocity sol z.1 z.2)]
      nlinarith
    · rw [indicator_of_notMem hz, fderiv_of_notMem_tsupport ℝ hz]
      have h0 : (0 : ℝ) ≤ M * ‖velocity sol z.1 z.2‖ ^ 2 := by positivity
      simpa using h0

/-- The gradient pairing `∑ⱼ ⟨∂ⱼu, ∂ⱼv⟩` is integrable on `(0, 1) × ℝ³`. -/
private theorem integrable_gradientTerm (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1)
    (hv : ContDiff ℝ ∞ (uncurry v)) (hvc : HasCompactSupport (uncurry v)) :
    Integrable (fun z : ℝ × ℝ^3 ↦
        ∑ j, inner ℝ (gradient sol z.1 z.2 j) (LerayHopf.partialDeriv j (v z.1) z.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  obtain ⟨M, hM⟩ := (hv.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hvc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have heq : (fun z : ℝ × ℝ^3 ↦
        ∑ j, inner ℝ (gradient sol z.1 z.2 j) (LerayHopf.partialDeriv j (v z.1) z.2)) =
      fun z ↦ ∑ j, inner ℝ (uncurry (gradient sol) z j)
        (fderiv ℝ (uncurry v) z (0, EuclideanSpace.single j 1)) :=
    funext fun z ↦ by simp only [partialDeriv_slice hv]; rfl
  rw [heq]
  refine Integrable.mono' (((integrable_norm_sq_gradient hu hT).add
    ((integrable_indicator_tsupport hvc).const_mul 3)).const_mul M) ?_ (ae_of_all _ fun z ↦ ?_)
  · exact aestronglyMeasurable_of_continuousOn (continuousOn_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp_continuousOn (continuousOn_gradient hu)).inner
        (((hv.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn))
  · have hj : ∀ j : Fin 3, ‖inner ℝ (uncurry (gradient sol) z j)
        (fderiv ℝ (uncurry v) z (0, EuclideanSpace.single j 1))‖ ≤
        M * (‖gradient sol z.1 z.2 j‖ ^ 2 + (tsupport (uncurry v)).indicator (fun _ ↦ 1) z) := by
      intro j
      by_cases hz : z ∈ tsupport (uncurry v)
      · rw [indicator_of_mem hz]
        have h1 : ‖fderiv ℝ (uncurry v) z (0, EuclideanSpace.single j 1)‖ ≤ M :=
          ((fderiv ℝ (uncurry v) z).le_opNorm _).trans (by simpa using hM z)
        have h2 := (norm_inner_le_norm (𝕜 := ℝ) (uncurry (gradient sol) z j)
          (fderiv ℝ (uncurry v) z (0, EuclideanSpace.single j 1))).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        have h3 : ‖uncurry (gradient sol) z j‖ ≤ ‖gradient sol z.1 z.2 j‖ ^ 2 + 1 := by
          change ‖gradient sol z.1 z.2 j‖ ≤ _
          nlinarith [norm_nonneg (gradient sol z.1 z.2 j)]
        nlinarith
      · rw [indicator_of_notMem hz, fderiv_of_notMem_tsupport ℝ hz]
        have h0 : (0 : ℝ) ≤ M * ‖gradient sol z.1 z.2 j‖ ^ 2 := by positivity
        simpa using h0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_))
    simp only [Fin.sum_univ_three, Pi.add_apply]
    ring

end Integrability

/-! ### The weak form -/

variable {u₀ : ℝ^3 → ℝ^3} {hu₀ : DistributionallyDivergenceFree u₀}
  {sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)}

/-- **The weak form of Definition 1.** For a suitable Leray–Hopf solution with horizon one whose
velocity is smooth on the open slab, and every smooth compactly supported divergence-free test
field `v` vanishing near `t = 1`,
`-∫₀¹ ⟨u, ∂ₜv⟩ + ∫₀¹ ∑ⱼ ⟨∂ⱼu, ∂ⱼv⟩ + ∫₀¹ ⟨(u·∇)u, v⟩ = ⟨u₀, v(0, ·)⟩`. -/
theorem weakForm (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1) (v : ℝ → ℝ^3 → ℝ^3)
    (hv : ContDiff ℝ ∞ (uncurry v)) (hvc : HasCompactSupport (uncurry v))
    (hvT : tsupport (uncurry v) ⊆ Iio 1 ×ˢ univ)
    (hdiv : ∀ t x, LerayHopf.divergence (v t) x = 0) :
    -(∫ t in Ioo 0 1, ∫ x, inner ℝ (velocity sol t x) (deriv (fun s => v s x) t)) +
        (∫ t in Ioo 0 1, ∫ x, ∑ j,
          inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x)) +
        (∫ t in Ioo 0 1, ∫ x, inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (v t x)) =
      ∫ x, inner ℝ (u₀ x) (v 0 x) := by
  have hφ := isSolenoidalWeakMomentumTest_spacetimeField hv hvc hvT hdiv
  have hT' : (sol.toLerayHopfSolution.toWeakSolution.T : ℝ) = 1 := hT
  have hφ' : IsSolenoidalWeakMomentumTest (sol.toLerayHopfSolution.toWeakSolution.T : ℝ)
      (spacetimeField v) := by
    rw [hT']
    exact hφ
  have hmain : ∫ t in Icc 0 1, solenoidalWeakMomentumSlice (unforcedProblem u₀ hu₀) sol.u sol.Du
      (spacetimeField v) t = ∫ x, inner ℝ (u₀ x) (v 0 x) := by
    have h := sol.toLerayHopfSolution.toWeakSolution.weak_momentum_eq _ hφ'
    rw [hT'] at h
    refine h.trans ?_
    simp only [initialVelocityTestPairing, initialVelocityTestPairingDensity,
      spacetimeField_timeSpaceCons]
    rfl
  have hLs : IntegrableOn (fun t ↦ solenoidalWeakMomentumSlice (unforcedProblem u₀ hu₀) sol.u
      sol.Du (spacetimeField v) t) (Ioo 0 1) := by
    have h := (sol.toLerayHopfSolution.toWeakSolution.weak_momentum_integrable_on _ hφ').2
    rw [hT'] at h
    exact h.mono_set Ioo_subset_Icc_self
  have hIA : IntegrableOn (fun t ↦ ∫ x, inner ℝ (velocity sol t x) (deriv (fun s => v s x) t))
      (Ioo 0 1) :=
    (integrable_timeTerm hu hT hv hvc).integral_prod_left
  have hIB : IntegrableOn (fun t ↦ ∫ x, ∑ j,
      inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x)) (Ioo 0 1) :=
    (integrable_gradientTerm hu hT hv hvc).integral_prod_left
  have hIC : IntegrableOn (fun t ↦ ∫ x,
      inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (v t x)) (Ioo 0 1) := by
    refine ((hLs.add hIA).sub hIB).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [slice_eq hu hT hv hvc ht]
    ring
  rw [← hmain, integral_Icc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ slice_eq hu hT hv hvc ht]
  have e1 : ∫ t in Ioo 0 1, (-(∫ x, inner ℝ (velocity sol t x) (deriv (fun s => v s x) t)) +
        (∫ x, ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x)) +
        (∫ x, inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (v t x))) =
      (∫ t in Ioo 0 1, (-(∫ x, inner ℝ (velocity sol t x) (deriv (fun s => v s x) t)) +
        (∫ x, ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x)))) +
      ∫ t in Ioo 0 1, ∫ x, inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (v t x) :=
    integral_add (hIA.neg.add hIB) hIC
  have e2 : ∫ t in Ioo 0 1, (-(∫ x, inner ℝ (velocity sol t x) (deriv (fun s => v s x) t)) +
        (∫ x, ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x))) =
      (∫ t in Ioo 0 1, -(∫ x, inner ℝ (velocity sol t x) (deriv (fun s => v s x) t))) +
      ∫ t in Ioo 0 1, ∫ x, ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (v t) x) :=
    integral_add hIA.neg hIB
  rw [e1, e2, integral_neg]

end NavierStokes.Nonuniqueness.Statement
