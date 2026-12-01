/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.GlobalTraces
public import DeGregorio.Dynamics.Physical.Reconstruction

/-!
# The reconstructed physical solution is `C¹` up to its initial time

The physical vorticity reconstructed from a global continuation of the constructed
datum is jointly `C¹` on `ℝ × [0, T)`, where `T` is the physical lifetime, and its right
time derivative at `t = 0` is given by the De Gregorio equation. The PDE is used only at
positive times. At `t = 0` the right derivative comes from the limit of the time
derivative, which the equation expresses through the spatial traces; these are jointly
continuous up to the initial line on every closed rescaled slab.

## Main results

* `GlobalNormalizedH2Trajectory.isClassicalSolutionOn_physicallyReconstructedFields`: for a
  uniformly negative rate, the reconstructed physical fields solve the equation on `(0, T)`.
* `LocalInitialization.physical_initial_regularity`: the physical vorticity is `C¹` on
  `ℝ × [0, T)` and satisfies the equation at `t = 0` with its right time derivative.
-/

@[expose] public noncomputable section

open Filter Set Asymptotics
open scoped Topology

namespace DeGregorio.GlobalNormalizedH2Trajectory

open DynamicRescalingData Stability.EvolvedSpatial

variable {w₀ : ℝ → ℝ} (g : GlobalNormalizedH2Trajectory w₀)

/-- At positive times the trajectory also solves the rescaled equation for `actualFields` of its
vorticity, with the extended rate `forwardRate`: there the Hilbert primitive is its velocity and
`forwardRate` is its rate. -/
private theorem isClassicalRescaledSolutionOn_actualFields :
    IsClassicalRescaledSolutionOn 1 (actualFields g.fields.vorticity) g.forwardRate
      g.forwardRate (Ioi 0) := by
  have hu {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (y : ℝ) :
      (actualFields g.fields.vorticity).velocity y t = g.fields.velocity y t :=
    (congrFun (g.velocity_eq_hilbertPVVelocity ht.le) y).symm
  have hw : (actualFields g.fields.vorticity).vorticity = g.fields.vorticity := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x t ht
    exact g.solution.regularity.vorticity_differentiableAt ht
  · intro x t ht
    simpa only [hu ht] using g.solution.regularity.velocity_differentiableAt (x := x) ht
  · intro x t ht
    simpa only [hu ht, hw, g.forwardRate_of_nonneg ht.le] using g.solution.transport (x := x) ht
  · intro t ht
    simpa only [hu ht, hw] using g.solution.biotSavart ht

/-- For a uniformly negative rate, the physical fields reconstructed from the trajectory solve
the De Gregorio equation on the open lifespan. -/
theorem isClassicalSolutionOn_physicallyReconstructedFields {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -γ) :
    IsClassicalSolutionOn 1
      (physicallyReconstructedFields (ofRates g.forwardRate g.forwardRate)
        (actualFields g.fields.vorticity))
      (Ioo 0 (ofRates g.forwardRate g.forwardRate).lifetime) :=
  (g.isClassicalRescaledSolutionOn_actualFields.physicallyReconstructedFields_open_interval
    g.continuous_forwardRate g.continuous_forwardRate hγ hrate).2

end DeGregorio.GlobalNormalizedH2Trajectory

namespace DeGregorio.Dynamics

/-- Continuous partial derivatives on `ℝ × [0, T)` give joint `C¹` regularity up to the
initial line. The time derivative is taken within `[0, T)`, hence one-sided at `t = 0`. -/
private theorem contDiffOn_one_of_partials_Ico {f : ℝ × ℝ → ℝ} {dx dt : ℝ × ℝ → ℝ} {T : ℝ}
    (hdx : ContinuousOn dx (univ ×ˢ Ico 0 T)) (hdt : ContinuousOn dt (univ ×ˢ Ico 0 T))
    (hx : ∀ z ∈ univ ×ˢ Ico 0 T, HasDerivAt (fun y ↦ f (y, z.2)) (dx z) z.1)
    (ht : ∀ z ∈ univ ×ˢ Ico 0 T,
      HasDerivWithinAt (fun s ↦ f (z.1, s)) (dt z) (Ico 0 T) z.2) :
    ContDiffOn ℝ 1 f (univ ×ˢ Ico 0 T) := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T with hS
  let D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun z ↦
    dx z • ContinuousLinearMap.fst ℝ ℝ ℝ + dt z • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hD : ContinuousOn D S :=
    (hdx.smul continuousOn_const).add (hdt.smul continuousOn_const)
  let R : ℝ → ℝ →L[ℝ] ℝ := fun c ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c
  have hderiv : ∀ z ∈ S, HasFDerivWithinAt f (D z) S z := by
    intro z hz
    rw [hasFDerivWithinAt_iff_isLittleO]
    have htime : (fun w : ℝ × ℝ ↦ f (w.1, w.2) - f (w.1, z.2) - R (dt z) (w.2 - z.2))
        =o[𝓝[S] z] (fun w : ℝ × ℝ ↦ w.2 - z.2) := by
      refine isLittleO_iff.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hdt z hz) ε hε
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)] with w hw hwball
      have hseg : uIcc z.2 w.2 ⊆ Ico 0 T :=
        (convex_Ico 0 T).ordConnected.uIcc_subset hz.2 hw.2
      have hderivSeg : ∀ s ∈ uIcc z.2 w.2,
          HasDerivWithinAt (fun r ↦ f (w.1, r) - r * dt z) (dt (w.1, s) - dt z)
            (uIcc z.2 w.2) s := fun s hs ↦
        ((ht (w.1, s) ⟨mem_univ _, hseg hs⟩).mono hseg).sub
          (hasDerivAt_mul_const (dt z)).hasDerivWithinAt
      have hbound : ∀ s ∈ uIcc z.2 w.2, ‖dt (w.1, s) - dt z‖ ≤ ε := fun s hs ↦
        (hclose (x := (w.1, s)) ⟨mem_univ _, hseg hs⟩ ((max_le_max le_rfl
          (Real.dist_right_le_of_mem_uIcc (uIcc_comm z.2 w.2 ▸ hs))).trans_lt hwball)).le
      calc ‖f (w.1, w.2) - f (w.1, z.2) - R (dt z) (w.2 - z.2)‖
          = ‖(f (w.1, w.2) - w.2 * dt z) - (f (w.1, z.2) - z.2 * dt z)‖ := by
            congr 1
            simp only [Prod.mk.eta, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
              smul_eq_mul, R]
            ring
        _ ≤ ε * ‖w.2 - z.2‖ :=
          (convex_uIcc z.2 w.2).norm_image_sub_le_of_norm_hasDerivWithin_le hderivSeg hbound
            left_mem_uIcc right_mem_uIcc
    have hspace : (fun w : ℝ × ℝ ↦ f (w.1, z.2) - f z - (w.1 - z.1) • dx z)
        =o[𝓝[S] z] (fun w : ℝ × ℝ ↦ w.1 - z.1) := by
      simpa only [Function.comp_def, Prod.mk.eta] using
        (hasDerivAt_iff_isLittleO.mp (hx z hz)).comp_tendsto
          ((continuous_fst.tendsto z).mono_left nhdsWithin_le_nhds)
    refine ((htime.trans_isBigO (isBigO_of_le _ fun w ↦ norm_snd_le (w - z))).add
      (hspace.trans_isBigO (isBigO_of_le _ fun w ↦ norm_fst_le (w - z)))).congr_left fun w ↦ ?_
    simp only [Prod.mk.eta, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', Prod.fst_sub,
      ContinuousLinearMap.coe_snd', Prod.snd_sub, R, D]
    ring
  exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T))).2 ⟨by simp, D, contDiffOn_zero.mpr hD, hderiv⟩

open DynamicRescalingData PDE.Analysis
open Stability.EvolvedSpatial

/-- Before the lifetime, the inverse clock of a uniformly negative continuous rate returns a
nonnegative rescaled time. -/
theorem rescaledTime_ofRates_nonneg {ρ : ℝ → ℝ} (hρ : Continuous ρ) {γ : ℝ} (hγ : 0 < γ)
    (hrate : ∀ τ ∈ Ici (0 : ℝ), ρ τ ≤ -γ) {t : ℝ} (ht : t ∈ Ico 0 (ofRates ρ ρ).lifetime) :
    0 ≤ (ofRates ρ ρ).rescaledTime t := by
  have himage := physicalTime_image (fun s _ ↦ satisfiesDynamicScaleODEsAt_ofRates hρ hρ s)
    (fun s _ ↦ vorticityScale_ofRates_pos ρ ρ s) hrate hγ (physicalTime_ofRates_zero ρ ρ)
  rw [← himage] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  rw [rescaledTime_ofRates_physicalTime ρ hρ]
  exact hs

/-- The velocity gradient of a global continuation is jointly continuous on `ℝ × [0, ∞)`,
including its initial trace and every restart seam. -/
private theorem LocalInitialization.global_continuousOn_velocity_deriv
    {ε : ℝ} (p : LocalInitialization ε) (g : GlobalNormalizedH2Trajectory p.datum) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ g.fields.velocity y q.2) q.1)
      (univ ×ˢ Ici 0) :=
  continuousOn_Ici_of_closed_time_slabs
    (f := fun x t ↦ deriv (fun y ↦ g.fields.velocity y t) x) fun T hT ↦
    (p.globalSlab g (T := T) hT).continuous_velocity_deriv

/-- The spatial derivative of a profile rescaled as `y ↦ c * F (y / ℓ)`. -/
private theorem hasDerivAt_const_mul_comp_div {F : ℝ → ℝ} {x : ℝ} (c ℓ : ℝ)
    (hF : DifferentiableAt ℝ F (x / ℓ)) :
    HasDerivAt (fun y ↦ c * F (y / ℓ)) (c * ℓ⁻¹ * deriv F (x / ℓ)) x := by
  have h := hF.hasDerivAt.comp x ((hasDerivAt_id' x).div_const ℓ)
  exact (h.const_mul c).congr_deriv (by ring)

/-- The physical vorticity reconstructed from a global continuation of the constructed datum
is jointly `C¹` on `ℝ × [0, T)`, `T` the lifetime, and has at `t = 0` the right time
derivative given by the De Gregorio equation. Only the physical PDE on the open lifespan and
the closed-slab traces of the rescaled trajectory are used. -/
theorem LocalInitialization.physical_initial_regularity
    {ε : ℝ} (p : LocalInitialization ε) (g : GlobalNormalizedH2Trajectory p.datum)
    {γ : ℝ} (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -γ) :
    ContDiffOn ℝ 1
        (Function.uncurry (physicallyReconstructedFields (ofRates g.forwardRate g.forwardRate)
          (actualFields g.fields.vorticity)).vorticity)
        (univ ×ˢ Ico 0 (ofRates g.forwardRate g.forwardRate).lifetime) ∧
      ∀ x, HasDerivWithinAt
        ((physicallyReconstructedFields (ofRates g.forwardRate g.forwardRate)
          (actualFields g.fields.vorticity)).vorticity x)
        (deriv (fun y ↦ (physicallyReconstructedFields (ofRates g.forwardRate g.forwardRate)
            (actualFields g.fields.vorticity)).velocity y 0) x * p.datum x -
          (physicallyReconstructedFields (ofRates g.forwardRate g.forwardRate)
            (actualFields g.fields.vorticity)).velocity x 0 * deriv p.datum x) (Ici 0) 0 := by
  have hphys := g.isClassicalSolutionOn_physicallyReconstructedFields hγ hrate
  set ρ := g.forwardRate with hρdef
  have hρ : Continuous ρ := g.continuous_forwardRate
  set data := ofRates ρ ρ with hdata
  set physical := physicallyReconstructedFields data (actualFields g.fields.vorticity)
    with hphysical
  set T := data.lifetime with hT
  set S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T with hS
  set G := g.fields.vorticity with hG
  set U := g.fields.velocity with hU
  have hlaws := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ satisfiesDynamicScaleODEsAt_ofRates hρ hρ s
  have hpositive := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos ρ ρ s
  have hT0 : 0 < T := lifetime_pos hlaws hpositive hrate hγ
  have himage : data.physicalTime '' Ici 0 = Ico 0 T :=
    physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero ρ ρ)
  have hτ : ∀ t ∈ Ico 0 T, 0 ≤ data.rescaledTime t := fun t ht ↦
    rescaledTime_ofRates_nonneg hρ hγ hrate ht
  have hτc : ContinuousOn data.rescaledTime (Ico 0 T) := by
    rw [← himage]
    rintro _ ⟨s, -, rfl⟩
    exact (rescaledTime_ofRates_hasStrictDerivAt ρ hρ s).hasDerivAt.continuousAt
      |>.continuousWithinAt
  have hA : Continuous data.vorticityScale := continuous_iff_continuousAt.mpr fun s ↦
    (satisfiesDynamicScaleODEsAt_ofRates hρ hρ s).vorticityScale_hasDerivAt.continuousAt
  have hL : Continuous data.spatialScale := continuous_iff_continuousAt.mpr fun s ↦
    (satisfiesDynamicScaleODEsAt_ofRates hρ hρ s).spatialScale_hasDerivAt.continuousAt
  have hA0 : ∀ s, data.vorticityScale s ≠ 0 := fun s ↦ (vorticityScale_ofRates_pos ρ ρ s).ne'
  have hL0 : ∀ s, data.spatialScale s ≠ 0 := fun s ↦ (spatialScale_ofRates_pos ρ ρ s).ne'
  -- Time and the two scales along the inverse clock.
  have hτS : ContinuousOn (fun z : ℝ × ℝ ↦ data.rescaledTime z.2) S :=
    hτc.comp continuous_snd.continuousOn fun z hz ↦ hz.2
  have hAS : ContinuousOn (fun z : ℝ × ℝ ↦ (data.vorticityScale (data.rescaledTime z.2))⁻¹) S :=
    (hA.comp_continuousOn hτS).inv₀ fun z _ ↦ hA0 _
  have hLS : ContinuousOn (fun z : ℝ × ℝ ↦ (data.spatialScale (data.rescaledTime z.2))⁻¹) S :=
    (hL.comp_continuousOn hτS).inv₀ fun z _ ↦ hL0 _
  have hLS' : ContinuousOn (fun z : ℝ × ℝ ↦ data.spatialScale (data.rescaledTime z.2)) S :=
    hL.comp_continuousOn hτS
  -- The rescaled coordinates of a physical point.
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (z.1 / data.spatialScale (data.rescaledTime z.2), data.rescaledTime z.2)
  have hΦ : ContinuousOn Φ S :=
    (continuous_fst.continuousOn.div hLS' fun z _ ↦ hL0 _).prodMk hτS
  have hΦS : MapsTo Φ S (univ ×ˢ Ici 0) := fun z hz ↦ ⟨mem_univ _, hτ z.2 hz.2⟩
  have hslice : ∀ s, 0 ≤ s → ContDiff ℝ 1 (fun y ↦ G y s) := fun s hs ↦
    (g.trajectory (s + 1) (by linarith)).spatial_vorticity s ⟨hs, by linarith⟩
  have hvslice : ∀ s, 0 ≤ s → ContDiff ℝ 2 (fun y ↦ U y s) := fun s hs ↦
    (p.globalSlab g (show 0 < s + 1 by linarith)).spatial_velocity s ⟨hs, (lt_add_one s).le⟩
  -- The physical velocity in rescaled variables.
  have hu : ∀ x t, 0 ≤ data.rescaledTime t → physical.velocity x t =
      data.spatialScale (data.rescaledTime t) / data.vorticityScale (data.rescaledTime t) *
        U (x / data.spatialScale (data.rescaledTime t)) (data.rescaledTime t) := by
    intro x t ht
    change _ * hilbertPVVelocity (fun y ↦ G y (data.rescaledTime t)) _ = _
    rw [← g.velocity_eq_hilbertPVVelocity ht]
  -- The two partial derivatives.
  let wx : ℝ × ℝ → ℝ := fun z ↦
    (data.vorticityScale (data.rescaledTime z.2))⁻¹ *
      (data.spatialScale (data.rescaledTime z.2))⁻¹ *
        deriv (fun y ↦ G y (data.rescaledTime z.2)) (Φ z).1
  let ux : ℝ × ℝ → ℝ := fun z ↦
    (data.vorticityScale (data.rescaledTime z.2))⁻¹ *
      deriv (fun y ↦ U y (data.rescaledTime z.2)) (Φ z).1
  let wt : ℝ × ℝ → ℝ := fun z ↦
    ux z * physical.vorticity z.1 z.2 - physical.velocity z.1 z.2 * wx z
  have hwx : ∀ z ∈ S, HasDerivAt (fun y ↦ physical.vorticity y z.2) (wx z) z.1 := fun z hz ↦
    hasDerivAt_const_mul_comp_div _ _ ((hslice _ (hτ z.2 hz.2)).differentiable one_ne_zero _)
  have hux : ∀ z ∈ S, HasDerivAt (fun y ↦ physical.velocity y z.2) (ux z) z.1 := by
    intro z hz
    have hs := hτ z.2 hz.2
    rw [funext fun y ↦ hu y z.2 hs]
    refine (hasDerivAt_const_mul_comp_div _ _
      ((hvslice _ hs).differentiable two_ne_zero _)).congr_deriv ?_
    simp only [ux, Φ]
    field_simp [hL0, hA0]
  -- Continuity of the fields and of the partial derivatives on `S`, from the joint traces.
  have hwS : ContinuousOn (Function.uncurry physical.vorticity) S :=
    hAS.mul (g.continuousOn_vorticity.comp hΦ hΦS)
  have huS : ContinuousOn (Function.uncurry physical.velocity) S :=
    ((hLS'.div (hA.comp_continuousOn hτS) fun z _ ↦ hA0 _).mul
      (g.continuousOn_velocity.comp hΦ hΦS)).congr fun z hz ↦ hu z.1 z.2 (hτ z.2 hz.2)
  have hwxS : ContinuousOn wx S :=
    (hAS.mul hLS).mul ((p.global_continuousOn_spatial_deriv g).comp hΦ hΦS)
  have huxS : ContinuousOn ux S := hAS.mul ((p.global_continuousOn_velocity_deriv g).comp hΦ hΦS)
  have hwtS : ContinuousOn wt S := (huxS.mul hwS).sub (huS.mul hwxS)
  -- The time derivative at positive times, from the physical PDE.
  have hpos : ∀ z ∈ univ ×ˢ Ioo 0 T, HasDerivAt (physical.vorticity z.1) (wt z) z.2 := by
    intro z hz
    have hzS : z ∈ S := ⟨mem_univ _, Ioo_subset_Ico_self hz.2⟩
    have htr := hphys.transport (x := z.1) hz.2
    rw [(hwx z hzS).deriv, (hux z hzS).deriv] at htr
    convert (hphys.regularity.vorticity_time_differentiableAt (x := z.1) hz.2).hasDerivAt using 1
    simp only [wt]
    linarith
  -- The right derivative at the initial time, from the limit of the time derivative.
  have hzero : ∀ x, HasDerivWithinAt (physical.vorticity x) (wt (x, 0)) (Ici 0) 0 := by
    intro x
    have hline : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f S →
        ContinuousWithinAt (fun t ↦ f (x, t)) (Ico 0 T) 0 := fun hf ↦
      (hf (x, 0) ⟨mem_univ _, left_mem_Ico.mpr hT0⟩).comp
        (continuous_const.prodMk continuous_id).continuousWithinAt fun t ht ↦ ⟨mem_univ _, ht⟩
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht ↦ (hpos (x, t) ⟨mem_univ _, ht⟩).differentiableAt.differentiableWithinAt)
      ((hline hwS).mono Ioo_subset_Ico_self) (Ioo_mem_nhdsGT hT0) ?_
    refine (((hline hwtS).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT0)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT0] with t ht
    exact ((hpos (x, t) ⟨mem_univ _, ht⟩).deriv).symm
  refine ⟨contDiffOn_one_of_partials_Ico hwxS hwtS hwx ?_, fun x ↦ ?_⟩
  · rintro ⟨x, t⟩ ⟨-, ht⟩
    obtain rfl | h := ht.1.eq_or_lt
    · exact (hzero x).mono Ico_subset_Ici_self
    · exact (hpos (x, t) ⟨mem_univ _, h, ht.2⟩).hasDerivWithinAt
  · have hz0 : ((x, 0) : ℝ × ℝ) ∈ S := ⟨mem_univ _, left_mem_Ico.mpr hT0⟩
    have hdatum : (fun y ↦ physical.vorticity y 0) = p.datum := funext fun y ↦ by
      rw [physicallyReconstructedFields_vorticity_zero ρ hρ]
      exact g.initial y
    have h2 := (hwx (x, 0) hz0).deriv
    rw [hdatum] at h2
    convert hzero x using 1
    simp only [wt]
    rw [← (hux (x, 0) hz0).deriv, ← h2, ← congrFun hdatum x]

end DeGregorio.Dynamics
