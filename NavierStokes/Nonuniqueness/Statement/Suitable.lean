/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Statement.WeakForm
public import PDE.Analysis.MeasureTheory.SpaceTime
public import PDE.FDeriv.Operators

/-!
# The solution classes of Definition 1 and Remark 1

For a suitable Leray–Hopf solution `sol` of the unforced problem with horizon one whose velocity
and pressure are smooth on the open slab `(0, 1) × ℝ³`, the velocity `velocity sol`, the pressure
`pressure sol` and the classical gradient `gradient sol` are suitable in the sense of the
statement (`isSuitable`):

* the pressure is continuous on the open slab, so it lies in `L^{3/2}` on every compact subset;
* the Navier–Stokes equations hold in the sense of distributions on `(0, 1) × ℝ³`: the library's
  pressure-retaining weak momentum equation, tested with a field supported in the open slab, has
  no initial term, and on every slice of `(0, 1)` its integrand integrates to that of the
  statement (the stored gradient is the classical one almost everywhere, and the convective term
  is moved by the divergence-free property of the slice, `slice_eq`);
* the local energy inequality is the library's, moved from spacetime `ℝ^(3 + 1)` to `ℝ × ℝ³` by
  the measure-preserving splitting of spacetime, with the stored gradient replaced by the
  classical one on every slice.

`isSolution` also transfers the initial value, weak gradient, weak momentum equation and
energy inequality to Definition 1. These two bridges use the same classical gradient.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Remark 1, with equations (1.1) and (1.2).
-/

public section

open MeasureTheory Set Function Filter IncompressibleFlow PDE.Common
open scoped ContDiff ENNReal Topology Laplacian

namespace NavierStokes.Nonuniqueness.Statement

variable {u₀ : ℝ^3 → ℝ^3} {hu₀ : DistributionallyDivergenceFree u₀}

/-- The pressure is smooth at the points of the open slab `(0, 1) × ℝ³`. -/
@[expose]
def PressureSmoothOnSlab (sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)) : Prop :=
  ∀ z ∈ finiteTimeDomain 3 1, ContDiffAt ℝ (⊤ : ℕ∞) sol.p z

variable {sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀)}

/-! ### The pressure -/

/-- The pressure is jointly continuous on the open slab. -/
private theorem continuousOn_pressure (hp : PressureSmoothOnSlab sol) :
    ContinuousOn (uncurry (pressure sol)) (Ioo 0 1 ×ˢ univ) := fun q hq ↦ by
  have h1 : ContinuousAt (fun p : ℝ × ℝ^3 ↦ timeSpaceCons p.1 p.2) q :=
    (contDiff_timeSpaceCons_uncurry 3 (m := 0)).continuous.continuousAt
  exact ((hp _ (timeSpaceCons_mem_finiteTimeDomain hq.1 q.2)).continuousAt.comp
    (f := fun p : ℝ × ℝ^3 ↦ timeSpaceCons p.1 p.2) h1).continuousWithinAt

/-- The pressure lies in `L^{3/2}` on every compact subset of the open slab. -/
theorem memLp_pressure (hp : PressureSmoothOnSlab sol) (K : Set (ℝ × ℝ^3)) (hK : IsCompact K)
    (hKs : K ⊆ Ioo 0 1 ×ˢ univ) :
    MemLp (uncurry (pressure sol)) (3 / 2) (volume.restrict K) := by
  have hc := (continuousOn_pressure hp).mono hKs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact MemLp.of_bound (hc.aestronglyMeasurable hK.measurableSet) C
    (ae_restrict_of_forall_mem hK.measurableSet hC)

/-! ### Spacetime and `ℝ × ℝ³` -/

/-- Lebesgue integrals over spacetime are integrals over `ℝ × ℝ³` of the field at
`timeSpaceCons t x`. -/
private theorem integral_spacetime (f : ℝ^(3 + 1) → ℝ) :
    ∫ z, f z = ∫ q : ℝ × ℝ^3, f (timeSpaceCons q.1 q.2) := by
  have h := (measurePreserving_timeSpaceContinuousLinearEquiv (n := 3)).symm
    (timeSpaceContinuousLinearEquiv 3).toHomeomorph.toMeasurableEquiv
  have h' := h.integral_comp' (fun z ↦ f z)
  simpa [timeSpaceContinuousLinearEquiv_symm_apply] using h'.symm

/-- Integrable fields on spacetime give integrable fields on `ℝ × ℝ³`. -/
private theorem integrable_spacetime {f : ℝ^(3 + 1) → ℝ} (hf : Integrable f) :
    Integrable fun q : ℝ × ℝ^3 ↦ f (timeSpaceCons q.1 q.2) := by
  have h := (measurePreserving_timeSpaceContinuousLinearEquiv (n := 3)).symm
    (timeSpaceContinuousLinearEquiv 3).toHomeomorph.toMeasurableEquiv
  exact (h.integrable_comp_emb
    (timeSpaceContinuousLinearEquiv 3).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
    (g := f)).mpr hf

/-! ### The Navier–Stokes equations in the sense of distributions -/

section NavierStokes

variable {w : ℝ → ℝ^3 → ℝ^3}

/-- The integrand of the distributional Navier–Stokes equations of the statement,
`-⟨u, ∂ₜw⟩ + ∑ⱼ ⟨∂ⱼu, ∂ⱼw⟩ + ⟨(u·∇)u, w⟩ - p div w`. -/
private noncomputable def momentumIntegrand
    (sol : SuitableLerayHopfSolution (unforcedProblem u₀ hu₀))
    (w : ℝ → ℝ^3 → ℝ^3) (z : ℝ × ℝ^3) : ℝ :=
  -inner ℝ (velocity sol z.1 z.2) (deriv (fun s => w s z.2) z.1) +
    ∑ j, inner ℝ (gradient sol z.1 z.2 j) (LerayHopf.partialDeriv j (w z.1) z.2) +
    inner ℝ (∑ j, velocity sol z.1 z.2 j • gradient sol z.1 z.2 j) (w z.1 z.2) -
    pressure sol z.1 z.2 * LerayHopf.divergence (w z.1) z.2

/-- The divergence of a smooth field in terms of its spacetime derivative. -/
private theorem divergence_slice (hw : ContDiff ℝ ∞ (uncurry w)) (t : ℝ) (x : ℝ^3) :
    LerayHopf.divergence (w t) x =
      ∑ j, fderiv ℝ (uncurry w) (t, x) (0, EuclideanSpace.single j 1) j := by
  simp only [LerayHopf.divergence, partialDeriv_slice hw]

/-- The integrand vanishes off the support of the test field. -/
private theorem momentumIntegrand_eq_zero (hw : ContDiff ℝ ∞ (uncurry w)) {z : ℝ × ℝ^3}
    (hz : z ∉ tsupport (uncurry w)) : momentumIntegrand sol w z = 0 := by
  obtain ⟨t, x⟩ := z
  have h0 : w t x = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry w) (x := (t, x)) hz
  have hd := fderiv_of_notMem_tsupport ℝ hz
  simp [momentumIntegrand, deriv_time hw, partialDeriv_slice hw, divergence_slice hw, hd, h0]

/-- The integrand is continuous on the open slab. -/
private theorem continuousOn_momentumIntegrand (hu : SmoothOnSlab sol)
    (hp : PressureSmoothOnSlab sol)
    (hw : ContDiff ℝ ∞ (uncurry w)) :
    ContinuousOn (momentumIntegrand sol w) (Ioo 0 1 ×ˢ univ) := by
  have cu := (contDiffOn_velocity hu).continuousOn
  have cG := continuousOn_gradient hu
  have cp := continuousOn_pressure hp
  have cD : Continuous (fderiv ℝ (uncurry w)) := hw.continuous_fderiv (by simp)
  have cw : Continuous (uncurry w) := hw.continuous
  have heq : momentumIntegrand sol w = fun z ↦
      -inner ℝ (uncurry (velocity sol) z) (fderiv ℝ (uncurry w) z (1, 0)) +
        ∑ j, inner ℝ (uncurry (gradient sol) z j)
          (fderiv ℝ (uncurry w) z (0, EuclideanSpace.single j 1)) +
        inner ℝ (∑ j, uncurry (velocity sol) z j • uncurry (gradient sol) z j) (uncurry w z) -
        uncurry (pressure sol) z *
          ∑ j, fderiv ℝ (uncurry w) z (0, EuclideanSpace.single j 1) j := by
    funext z
    simp only [momentumIntegrand, deriv_time hw, partialDeriv_slice hw, divergence_slice hw]
    rfl
  rw [heq]
  have cGj : ∀ j : Fin 3, ContinuousOn (fun z ↦ uncurry (gradient sol) z j) (Ioo 0 1 ×ˢ univ) :=
    fun j ↦ (continuous_apply j).comp_continuousOn cG
  have cDj : ∀ j : Fin 3, Continuous fun z ↦
      fderiv ℝ (uncurry w) z (0, EuclideanSpace.single j (1 : ℝ)) :=
    fun j ↦ cD.clm_apply continuous_const
  refine ((((cu.inner (cD.clm_apply continuous_const).continuousOn).neg).add
    (continuousOn_finsetSum _ fun j _ ↦ (cGj j).inner (cDj j).continuousOn)).add
    ((continuousOn_finsetSum _ fun j _ ↦
      ((PiLp.continuous_apply 2 _ j).comp_continuousOn cu).smul (cGj j)).inner
        cw.continuousOn)).sub
    (cp.mul (continuousOn_finsetSum _ fun j _ ↦
      ((PiLp.continuous_apply 2 _ j).comp (cDj j)).continuousOn))

/-- The integrand is integrable on `ℝ × ℝ³`. -/
private theorem integrable_momentumIntegrand (hu : SmoothOnSlab sol) (hp : PressureSmoothOnSlab sol)
    (hw : ContDiff ℝ ∞ (uncurry w)) (hwc : HasCompactSupport (uncurry w))
    (hwT : tsupport (uncurry w) ⊆ Ioo 0 1 ×ˢ univ) :
    Integrable (momentumIntegrand sol w) :=
  (((continuousOn_momentumIntegrand hu hp hw).mono hwT).integrableOn_compact
    hwc.isCompact).integrable_of_forall_notMem_eq_zero fun _ hz ↦
      momentumIntegrand_eq_zero hw hz

/-- The library integrand with pressure is the pressure-free one minus `p div w`. -/
private theorem weakMomentumIntegrand_eq (hw : ContDiff ℝ ∞ (uncurry w)) (t : ℝ) (x : ℝ^3) :
    weakMomentumIntegrand (unforcedProblem u₀ hu₀) sol.u sol.p sol.Du (spacetimeField w) t x =
      solenoidalWeakMomentumIntegrand (unforcedProblem u₀ hu₀) sol.u sol.Du (spacetimeField w) t x -
        pressure sol t x * LerayHopf.divergence (w t) x := by
  rw [← spatialDivergence_spacetimeField hw]
  simp only [solenoidalWeakMomentumIntegrand, weakMomentumIntegrand,
    inviscidWeakMomentumIntegrand, pressure]
  ring

/-- On a slice of `(0, 1)` the four terms of the integrand are integrable in space. -/
private theorem integrable_momentum_terms (hu : SmoothOnSlab sol) (hp : PressureSmoothOnSlab sol)
    (hw : ContDiff ℝ ∞ (uncurry w)) (hwc : HasCompactSupport (uncurry w)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun x ↦ inner ℝ (velocity sol t x) (deriv (fun s => w s x) t)) ∧
      Integrable (fun x ↦ ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (w t) x)) ∧
      Integrable (fun x ↦ inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (w t x)) ∧
      Integrable (fun x ↦ pressure sol t x * LerayHopf.divergence (w t) x) := by
  have hus := contDiff_velocity hu ht
  have cu : Continuous (velocity sol t) := hus.continuous
  have cDu : Continuous (fderiv ℝ (velocity sol t)) := hus.continuous_fderiv (by simp)
  have cDV : Continuous fun x ↦ fderiv ℝ (uncurry w) (t, x) :=
    (hw.continuous_fderiv (by simp)).comp (Continuous.prodMk_right t)
  have cw : Continuous (w t) := hw.continuous.comp (Continuous.prodMk_right t)
  have cp : Continuous (pressure sol t) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have h := (continuousOn_pressure hp).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t, x) ∈ Ioo 0 1 ×ˢ univ from ⟨ht, trivial⟩))
    exact h.comp (f := fun y : ℝ^3 ↦ (t, y)) (Continuous.prodMk_right t).continuousAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hA : (fun x ↦ inner ℝ (velocity sol t x) (deriv (fun s => w s x) t)) =
        fun x ↦ inner ℝ (velocity sol t x) (fderiv ℝ (uncurry w) (t, x) (1, 0)) :=
      funext fun x ↦ by rw [deriv_time hw]
    rw [hA]
    refine integrable_of_vanish hwc (cu.inner (cDV.clm_apply continuous_const)) fun x hx ↦ ?_
    simp [fderiv_eq_zero_of_notMem hx]
  · have hB : (fun x ↦ ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (w t) x)) =
        fun x ↦ ∑ j, inner ℝ (fderiv ℝ (velocity sol t) x (EuclideanSpace.single j 1))
          (fderiv ℝ (uncurry w) (t, x) (0, EuclideanSpace.single j 1)) :=
      funext fun x ↦ by simp only [partialDeriv_slice hw]; rfl
    rw [hB]
    refine integrable_of_vanish hwc (continuous_finsetSum _ fun j _ ↦
      (cDu.clm_apply continuous_const).inner (cDV.clm_apply continuous_const)) fun x hx ↦ ?_
    simp [fderiv_eq_zero_of_notMem hx]
  · refine integrable_of_vanish hwc ((continuous_finsetSum _ fun j _ ↦
      ((PiLp.continuous_apply 2 _ j).comp cu).smul (cDu.clm_apply continuous_const)).inner cw)
      fun x hx ↦ ?_
    simp [apply_eq_zero_of_notMem hx]
  · have hP : (fun x ↦ pressure sol t x * LerayHopf.divergence (w t) x) =
        fun x ↦ pressure sol t x *
          ∑ j, fderiv ℝ (uncurry w) (t, x) (0, EuclideanSpace.single j 1) j :=
      funext fun x ↦ by rw [divergence_slice hw]
    rw [hP]
    refine integrable_of_vanish hwc (cp.mul (continuous_finsetSum _ fun j _ ↦
      (PiLp.continuous_apply 2 _ j).comp (cDV.clm_apply continuous_const))) fun x hx ↦ ?_
    simp [fderiv_eq_zero_of_notMem hx]

/-- On a slice of `(0, 1)` the space integral of the library integrand is that of the
statement. -/
private theorem weakMomentumSlice_eq (hu : SmoothOnSlab sol) (hp : PressureSmoothOnSlab sol)
    (hT : (sol.T : ℝ) = 1) (hw : ContDiff ℝ ∞ (uncurry w)) (hwc : HasCompactSupport (uncurry w))
    (hφ : IsWeakMomentumTest (sol.T : ℝ) (spacetimeField w)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    weakMomentumSlice (unforcedProblem u₀ hu₀) sol.u sol.p sol.Du (spacetimeField w) t =
      ∫ x, momentumIntegrand sol w (t, x) := by
  obtain ⟨IA, IB, IC, IP⟩ := integrable_momentum_terms hu hp hw hwc ht
  have htT : t ∈ Icc 0 (sol.T : ℝ) := by rw [hT]; exact ⟨ht.1.le, ht.2.le⟩
  have Ifull := (sol.weak_momentum_integrable_on _ hφ).1 t htT
  have Isol : Integrable fun x ↦ solenoidalWeakMomentumIntegrand (unforcedProblem u₀ hu₀)
      sol.u sol.Du (spacetimeField w) t x :=
    (Ifull.add IP).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.add_apply, weakMomentumIntegrand_eq hw t x, sub_add_cancel])
  have hfull : weakMomentumSlice (unforcedProblem u₀ hu₀) sol.u sol.p sol.Du (spacetimeField w) t =
      solenoidalWeakMomentumSlice (unforcedProblem u₀ hu₀) sol.u sol.Du (spacetimeField w) t -
        ∫ x, pressure sol t x * LerayHopf.divergence (w t) x := by
    rw [weakMomentumSlice, solenoidalWeakMomentumSlice, ← integral_sub Isol IP]
    exact integral_congr_ae (ae_of_all _ fun x ↦ weakMomentumIntegrand_eq hw t x)
  have hch : (∫ x, momentumIntegrand sol w (t, x)) =
      -(∫ x, inner ℝ (velocity sol t x) (deriv (fun s => w s x) t)) +
        (∫ x, ∑ j, inner ℝ (gradient sol t x j) (LerayHopf.partialDeriv j (w t) x)) +
        (∫ x, inner ℝ (∑ j, velocity sol t x j • gradient sol t x j) (w t x)) -
        ∫ x, pressure sol t x * LerayHopf.divergence (w t) x := by
    simp only [momentumIntegrand]
    rw [integral_sub ?_ IP, integral_add ?_ IC, integral_add ?_ IB, integral_neg]
    · exact IA.neg
    · exact IA.neg.add IB
    · exact (IA.neg.add IB).add IC
  rw [hfull, slice_eq hu hT hw hwc ht, hch]

/-- **The Navier–Stokes equations in the sense of distributions on `(0, 1) × ℝ³`.** -/
theorem navierStokes (hu : SmoothOnSlab sol) (hp : PressureSmoothOnSlab sol)
    (hT : (sol.T : ℝ) = 1) (w : ℝ → ℝ^3 → ℝ^3) (hw : ContDiff ℝ ∞ (uncurry w))
    (hwc : HasCompactSupport (uncurry w)) (hwT : tsupport (uncurry w) ⊆ Ioo 0 1 ×ˢ univ) :
    ∫ z : ℝ × ℝ^3, (-inner ℝ (velocity sol z.1 z.2) (deriv (fun s => w s z.2) z.1) +
        ∑ j, inner ℝ (gradient sol z.1 z.2 j) (LerayHopf.partialDeriv j (w z.1) z.2) +
        inner ℝ (∑ j, velocity sol z.1 z.2 j • gradient sol z.1 z.2 j) (w z.1 z.2) -
        pressure sol z.1 z.2 * LerayHopf.divergence (w z.1) z.2) = 0 := by
  change ∫ z, momentumIntegrand sol w z = 0
  have hw0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ x, (t, x) ∉ tsupport (uncurry w) :=
    fun t ht x hx ↦ ht (hwT hx).1
  have hφ : IsWeakMomentumTest (sol.T : ℝ) (spacetimeField w) := by
    refine ⟨contDiff_spacetimeField hw, hasCompactSupport_spacetimeField hwc, fun x ↦ ?_⟩
    rw [hT, spacetimeField_timeSpaceCons]
    exact image_eq_zero_of_notMem_tsupport (f := uncurry w) (x := (1, x))
      (hw0 1 (fun h ↦ lt_irrefl (1 : ℝ) h.2) x)
  have hlib := sol.weak_momentum_eq _ hφ
  have h0 : initialVelocityTestPairing (unforcedProblem u₀ hu₀).toInitialValueData
      (fun x ↦ spacetimeField w (timeSpaceCons 0 x)) = 0 := by
    have hz : ∀ x, w 0 x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport (f := uncurry w)
      (x := (0, x)) (hw0 0 (fun h ↦ lt_irrefl (0 : ℝ) h.1) x)
    simp [initialVelocityTestPairing, initialVelocityTestPairingDensity,
      spacetimeField_timeSpaceCons, hz]
  rw [h0, hT, integral_Icc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ weakMomentumSlice_eq hu hp hT hw hwc hφ ht]
    at hlib
  have hI := integrable_momentumIntegrand hu hp hw hwc hwT
  rw [Measure.volume_eq_prod] at hI ⊢
  rw [integral_prod _ hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 1)]
  · exact hlib
  · intro t ht
    simp [momentumIntegrand_eq_zero hw (hw0 t ht _)]

end NavierStokes

/-! ### The local energy inequality -/

section LocalEnergy

open PDE

variable {φ : ℝ → ℝ^3 → ℝ}

/-- The scalar test on spacetime: `(t, x) ↦ φ t x` with time in coordinate `0`. -/
private noncomputable def spacetimeScalar (φ : ℝ → ℝ^3 → ℝ) (z : ℝ^(3 + 1)) : ℝ :=
  φ (z 0) (spatialPart z)

/-- The spacetime scalar test at `(t, x)`. -/
private theorem spacetimeScalar_timeSpaceCons (t : ℝ) (x : ℝ^3) :
    spacetimeScalar φ (timeSpaceCons t x) = φ t x := by
  simp [spacetimeScalar]

/-- The spacetime scalar test is `uncurry φ` after the time-space splitting. -/
private theorem spacetimeScalar_eq :
    spacetimeScalar φ = uncurry φ ∘ timeSpaceContinuousLinearEquiv 3 := by
  funext z
  simp [spacetimeScalar, timeSpaceContinuousLinearEquiv_apply, PDE.time_apply]

/-- The spacetime scalar test is smooth. -/
private theorem contDiff_spacetimeScalar (hφ : ContDiff ℝ ∞ (uncurry φ)) :
    ContDiff ℝ ∞ (spacetimeScalar φ) := by
  rw [spacetimeScalar_eq]
  exact hφ.comp (timeSpaceContinuousLinearEquiv 3).contDiff

/-- A nonnegative test of the statement supported in the open slab is a local energy test of the
library. -/
private theorem isLocalEnergyTest_spacetimeScalar (hφ : ContDiff ℝ ∞ (uncurry φ))
    (hφc : HasCompactSupport (uncurry φ)) (hφT : tsupport (uncurry φ) ⊆ Ioo 0 1 ×ˢ univ)
    (hφ0 : ∀ t x, 0 ≤ φ t x) : IsLocalEnergyTest 1 (spacetimeScalar φ) := by
  refine ⟨contDiff_spacetimeScalar hφ, ?_, ?_, fun z ↦ hφ0 _ _⟩
  · rw [spacetimeScalar_eq]
    exact hφc.comp_homeomorph (timeSpaceContinuousLinearEquiv 3).toHomeomorph
  · rw [spacetimeScalar_eq]
    refine (tsupport_comp_subset_preimage (uncurry φ)
      (timeSpaceContinuousLinearEquiv 3).continuous).trans fun z hz ↦ ?_
    have h := (hφT hz).1
    simp only [timeSpaceContinuousLinearEquiv_apply, PDE.time_apply] at h
    exact h

/-- The dissipation density of the library at `(t, x)`. -/
private theorem localEnergyDissipationDensity_eq (t : ℝ) (x : ℝ^3) :
    localEnergyDissipationDensity (unforcedProblem u₀ hu₀) sol.Du (spacetimeScalar φ)
        (timeSpaceCons t x) = ‖sol.Du (timeSpaceCons t x)‖ ^ 2 * φ t x := by
  simp [localEnergyDissipationDensity, spacetimeScalar_timeSpaceCons]

/-- The diffusion density of the library at `(t, x)` is `½|u|² (∂ₜφ + Δφ)`. -/
private theorem localEnergyDiffusionDensity_eq (hφ : ContDiff ℝ ∞ (uncurry φ)) (t : ℝ) (x : ℝ^3) :
    localEnergyDiffusionDensity (unforcedProblem u₀ hu₀) sol.u (spacetimeScalar φ)
        (timeSpaceCons t x) =
      2⁻¹ * ‖velocity sol t x‖ ^ 2 * (deriv (fun s => φ s x) t + Δ (φ t) x) := by
  have hψ := contDiff_spacetimeScalar hφ
  have hφt : ContDiff ℝ 2 (φ t) :=
    (hφ.comp (contDiff_prodMk_right t)).of_le (by simp)
  rw [localEnergyDiffusionDensity, partialDeriv_timeSpaceCons_eq_deriv _ x t
    (hψ.differentiable (by simp) _), spatialLaplacian_timeSpaceCons
    (hψ.of_le (by simp)) t x]
  simp only [spacetimeScalar_timeSpaceCons, unforcedProblem_kinematicViscosity, one_mul,
    specificKineticEnergy, one_div]
  rw [hφt.contDiffAt.coordinate_laplacian_eq_laplacian]
  rfl

/-- The flux density of the library at `(t, x)` is `(½|u|² + p) u·∇φ`. -/
private theorem localEnergyFluxDensity_eq (hφ : ContDiff ℝ ∞ (uncurry φ)) (t : ℝ) (x : ℝ^3) :
    localEnergyFluxDensity sol.u sol.p (spacetimeScalar φ) (timeSpaceCons t x) =
      (2⁻¹ * ‖velocity sol t x‖ ^ 2 + pressure sol t x) *
        fderiv ℝ (φ t) x (velocity sol t x) := by
  have hψ := (contDiff_spacetimeScalar hφ).differentiable (by simp)
  have hg : ∀ a : ℝ^3, inner ℝ a (spatialGradient (spacetimeScalar φ) (timeSpaceCons t x)) =
      fderiv ℝ (φ t) x a := fun a ↦ by
    rw [fderiv_apply_eq_sum_partialDeriv_mul (φ t) x a]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spatialGradient_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← partialDeriv_timeSpaceCons_spatial i (spacetimeScalar φ) t x (hψ _)]
    simp only [spacetimeScalar_timeSpaceCons]
  rw [localEnergyFluxDensity, hg]
  simp only [specificKineticEnergy, one_div]
  rfl

/-- The force density of the library vanishes for the unforced problem. -/
private theorem localEnergyForceDensity_eq (z : ℝ^(3 + 1)) :
    localEnergyForceDensity (unforcedProblem u₀ hu₀) sol.u (spacetimeScalar φ) z = 0 := by
  simp [localEnergyForceDensity]

/-- The dissipation `(∑ⱼ ‖∂ⱼu‖²) φ` of the statement is integrable on `ℝ × ℝ³`. -/
private theorem integrable_dissipation (hu : SmoothOnSlab sol) (hφ : ContDiff ℝ ∞ (uncurry φ))
    (hφc : HasCompactSupport (uncurry φ)) (hφT : tsupport (uncurry φ) ⊆ Ioo 0 1 ×ˢ univ) :
    Integrable fun q : ℝ × ℝ^3 ↦ (∑ j, ‖gradient sol q.1 q.2 j‖ ^ 2) * φ q.1 q.2 := by
  have hc : ContinuousOn (fun q : ℝ × ℝ^3 ↦ (∑ j, ‖gradient sol q.1 q.2 j‖ ^ 2) * φ q.1 q.2)
      (Ioo 0 1 ×ˢ univ) :=
    (continuousOn_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp_continuousOn (continuousOn_gradient hu)).norm.pow 2).mul
      hφ.continuous.continuousOn
  refine ((hc.mono hφT).integrableOn_compact hφc.isCompact).integrable_of_forall_notMem_eq_zero
    fun q hq ↦ ?_
  have h0 : φ q.1 q.2 = 0 := image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := q) hq
  simp [h0]

/-- The dissipation of the library is that of the statement. -/
private theorem integral_dissipation_eq (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1)
    (hφT : tsupport (uncurry φ) ⊆ Ioo 0 1 ×ˢ univ)
    (hlib : Integrable fun q : ℝ × ℝ^3 ↦ ‖sol.Du (timeSpaceCons q.1 q.2)‖ ^ 2 * φ q.1 q.2)
    (hch : Integrable fun q : ℝ × ℝ^3 ↦ (∑ j, ‖gradient sol q.1 q.2 j‖ ^ 2) * φ q.1 q.2) :
    ∫ q : ℝ × ℝ^3, ‖sol.Du (timeSpaceCons q.1 q.2)‖ ^ 2 * φ q.1 q.2 =
      ∫ q : ℝ × ℝ^3, (∑ j, ‖gradient sol q.1 q.2 j‖ ^ 2) * φ q.1 q.2 := by
  rw [Measure.volume_eq_prod] at hlib hch ⊢
  rw [integral_prod _ hlib, integral_prod _ hch]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · refine integral_congr_ae ?_
    filter_upwards [norm_du_sq_ae_eq hu hT ht] with x hx
    rw [hx]
  · have h0 : ∀ x, φ t x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport (f := uncurry φ)
      (x := (t, x)) fun h ↦ ht (hφT h).1
    simp [h0]

/-- **The local energy inequality (1.2)** of the statement, from the library's. -/
theorem localEnergyInequality (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1)
    (φ : ℝ → ℝ^3 → ℝ) (hφ : ContDiff ℝ ∞ (uncurry φ)) (hφc : HasCompactSupport (uncurry φ))
    (hφT : tsupport (uncurry φ) ⊆ Ioo 0 1 ×ˢ univ) (hφ0 : ∀ t x, 0 ≤ φ t x) :
    ∫ z : ℝ × ℝ^3, (∑ j, ‖gradient sol z.1 z.2 j‖ ^ 2) * φ z.1 z.2 ≤
      ∫ z : ℝ × ℝ^3, (2⁻¹ * ‖velocity sol z.1 z.2‖ ^ 2 *
          (deriv (fun s => φ s z.2) z.1 + Δ (φ z.1) z.2) +
        (2⁻¹ * ‖velocity sol z.1 z.2‖ ^ 2 + pressure sol z.1 z.2) *
          fderiv ℝ (φ z.1) z.2 (velocity sol z.1 z.2)) := by
  have hψ : IsLocalEnergyTest (sol.T : ℝ) (spacetimeScalar φ) := by
    rw [hT]
    exact isLocalEnergyTest_spacetimeScalar hφ hφc hφT hφ0
  obtain ⟨⟨I1, I2, I3, -⟩, hle⟩ := sol.local_energy_inequality _ hψ
  have J1 : Integrable fun q : ℝ × ℝ^3 ↦ ‖sol.Du (timeSpaceCons q.1 q.2)‖ ^ 2 * φ q.1 q.2 :=
    (integrable_spacetime I1).congr (ae_of_all _ fun q ↦ localEnergyDissipationDensity_eq _ _)
  have J2 : Integrable fun q : ℝ × ℝ^3 ↦ 2⁻¹ * ‖velocity sol q.1 q.2‖ ^ 2 *
      (deriv (fun s => φ s q.2) q.1 + Δ (φ q.1) q.2) :=
    (integrable_spacetime I2).congr (ae_of_all _ fun q ↦ localEnergyDiffusionDensity_eq hφ _ _)
  have J3 : Integrable fun q : ℝ × ℝ^3 ↦ (2⁻¹ * ‖velocity sol q.1 q.2‖ ^ 2 + pressure sol q.1 q.2) *
      fderiv ℝ (φ q.1) q.2 (velocity sol q.1 q.2) :=
    (integrable_spacetime I3).congr (ae_of_all _ fun q ↦ localEnergyFluxDensity_eq hφ _ _)
  have hdis : localEnergyDissipation (unforcedProblem u₀ hu₀) sol.Du (spacetimeScalar φ) =
      ∫ q : ℝ × ℝ^3, ‖sol.Du (timeSpaceCons q.1 q.2)‖ ^ 2 * φ q.1 q.2 := by
    rw [localEnergyDissipation, integral_spacetime]
    simp only [localEnergyDissipationDensity_eq]
  have hin : localEnergyInput (unforcedProblem u₀ hu₀) sol.u sol.p (spacetimeScalar φ) =
      (∫ q : ℝ × ℝ^3, 2⁻¹ * ‖velocity sol q.1 q.2‖ ^ 2 *
          (deriv (fun s => φ s q.2) q.1 + Δ (φ q.1) q.2)) +
        ∫ q : ℝ × ℝ^3, (2⁻¹ * ‖velocity sol q.1 q.2‖ ^ 2 + pressure sol q.1 q.2) *
          fderiv ℝ (φ q.1) q.2 (velocity sol q.1 q.2) := by
    rw [localEnergyInput, integral_spacetime, integral_spacetime, integral_spacetime]
    simp only [localEnergyDiffusionDensity_eq hφ, localEnergyFluxDensity_eq hφ,
      localEnergyForceDensity_eq, integral_zero, add_zero]
  rw [← integral_dissipation_eq hu hT hφT J1 (integrable_dissipation hu hφ hφc hφT),
    ← hdis, integral_add J2 J3, ← hin]
  exact hle

/-- **Suitability (Remark 1).** For a suitable Leray–Hopf solution with horizon one whose
velocity and pressure are smooth on the open slab, the velocity, the pressure and the classical
gradient are suitable on `(0, 1) × ℝ³`. -/
theorem isSuitable (hu : SmoothOnSlab sol) (hp : PressureSmoothOnSlab sol)
    (hT : (sol.T : ℝ) = 1) :
    LerayHopf.IsSuitable 1 (velocity sol) (pressure sol) (gradient sol) where
  memLp_pressure := memLp_pressure hp
  navierStokes := navierStokes hu hp hT
  localEnergyInequality := localEnergyInequality hu hT

end LocalEnergy


/-- Definition 1 for the velocity of a library solution with horizon one, smooth on the open
slab, with the classical gradient. -/
theorem isSolution (hu : SmoothOnSlab sol) (hT : (sol.T : ℝ) = 1) :
    LerayHopf.IsSolution 1 u₀ (velocity sol) (gradient sol) where
  initialValue := velocity_zero_ae_eq hT
  aestronglyMeasurable :=
    (contDiffOn_velocity hu).continuousOn.aestronglyMeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)
  aestronglyMeasurable_gradient :=
    (continuousOn_gradient hu).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  memLp_two := (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦
    memLp_velocity hT ⟨ht.1.le, ht.2.le⟩
  divergenceFree := (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦
    isDivergenceFree_velocity hT ⟨ht.1.le, ht.2.le⟩
  weakGradient := isWeakGradient hu
  weakForm := weakForm hu hT
  energyInequality := fun _ ht ↦ energyInequality hu hT ht

end NavierStokes.Nonuniqueness.Statement
