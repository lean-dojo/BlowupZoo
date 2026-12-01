/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.Iteration.Smoothness.Traces
public import PDE.Analysis.Integration.Primitive.Basic
public import PDE.Fluid.DeGregorio.Regularity.Joint
public import DeGregorio.Dynamics.Classical.Uniqueness
public import DeGregorio.Dynamics.Continuation.SpatialRegularity

/-!
# The constructed solution stays smooth

Every finite slab of a global normalized trajectory from a smooth compact datum is the
rescaling of one coupled physical H² output with the same datum (`PhysicalSlabRealization`).
Persistence of smoothness for such outputs (`IsHkFrozenOutput.contDiff_vorticity`) makes every
normalized slice `C^∞`, and the explicit scaling transfers this to the physical solution
reconstructed from the trajectory, at every time before its lifetime. The same realization makes
every spatial derivative of the normalized vorticity jointly continuous on `ℝ × [0, ∞)`, and the
scaling makes every spatial derivative of the physical vorticity jointly continuous on
`ℝ × [0, T)`. With the classical-solution property
(`LocalInitialization.physical_isClassicalSolutionFrom`) this gives joint smoothness.

## Main results

* `LocalInitialization.physical_contDiff_vorticity`: the physical slices are `C^∞` on `[0, T)`.
* `LocalInitialization.physical_contDiffOn`: the physical vorticity and velocity are `C^∞` on
  `ℝ × [0, T)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev ContDiff

namespace DeGregorio

/-- Every finite slab of a global trajectory is realized by one coupled physical output. -/
private theorem GlobalNormalizedH2Trajectory.exists_physicalSlabRealization {w₀ : ℝ → ℝ}
    (g : GlobalNormalizedH2Trajectory w₀) {S : ℝ} (hS : 0 < S) :
    Nonempty (PhysicalSlabRealization w₀ g.fields S) := by
  have h := g.trajectory S hS
  obtain ⟨B, hB⟩ := g.locally_bounded S hS
  have hrep (t : Icc (0 : ℝ) S) :
      (oneDimensionalPushforwardL2 (g.base t) : ℝ → ℝ) =ᵐ[volume]
        fun x ↦ g.fields.vorticity x t := g.representative t t.property.1
  have hbase := Iteration.continuous_base_of_common_compact_support
    (f := fun t : Icc (0 : ℝ) S ↦ g.base t) (w := fun t x ↦ g.fields.vorticity x t)
    isCompact_Icc h.continuous_vorticity
    (fun t ↦ subset_closure.trans (h.support t t.property)) hrep
  let F : C(Icc (0 : ℝ) S, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B) :=
    ⟨fun t ↦ ⟨g.base t, hB t t.property⟩, hbase.subtype_mk _⟩
  exact h.exists_physicalSlabRealization F hrep

/-- Every normalized slice of a global trajectory from a smooth compact datum is `C^∞`. -/
private theorem GlobalNormalizedH2Trajectory.contDiff_vorticity {w₀ : ℝ → ℝ}
    (g : GlobalNormalizedH2Trajectory w₀) (hw₀ : ContDiff ℝ ∞ w₀) (hc₀ : HasCompactSupport w₀)
    {τ : ℝ} (hτ : 0 ≤ τ) : ContDiff ℝ ∞ (fun x ↦ g.fields.vorticity x τ) := by
  obtain ⟨p⟩ := g.exists_physicalSlabRealization (show 0 < τ + 1 by linarith)
  have hτI : τ ∈ Icc 0 (τ + 1) := ⟨hτ, by linarith⟩
  have hd : ContDiff ℝ ∞ (fun x ↦
      (dynamicallyRescaledFields p.data p.physical).vorticity x τ) :=
    contDiff_const.mul
      ((p.output.contDiff_vorticity hw₀ hc₀ (p.time_mem hτI)).comp
        (contDiff_const.mul contDiff_id))
  simpa only [p.recover] using hd

/-- Every spatial derivative of the normalized vorticity of a global trajectory from a smooth
compact datum is jointly continuous on `ℝ × [0, ∞)`. -/
private theorem GlobalNormalizedH2Trajectory.continuousOn_iterate_deriv {w₀ : ℝ → ℝ}
    (g : GlobalNormalizedH2Trajectory w₀) (hw₀ : ContDiff ℝ ∞ w₀) (hc₀ : HasCompactSupport w₀)
    (k : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv^[k] (fun y ↦ g.fields.vorticity y q.2) q.1)
      (univ ×ˢ Ici 0) := by
  apply PDE.Analysis.continuousOn_Ici_of_closed_time_slabs
    (f := fun x τ ↦ deriv^[k] (fun y ↦ g.fields.vorticity y τ) x)
  intro S hS
  obtain ⟨p⟩ := g.exists_physicalSlabRealization hS
  have hslice (t : Icc (0 : ℝ) S) :
      (fun y ↦ g.fields.vorticity y t) = fun y ↦ p.data.vorticityScale t *
        p.physical.vorticity (p.data.spatialScale t * y) (p.data.physicalTime t) := by
    funext y
    have h := congrFun (congrFun (congrArg Fields.vorticity p.recover) y) t
    rw [← h]
    rfl
  have hsmooth (t : Icc (0 : ℝ) S) :
      ContDiff ℝ ∞ (fun y ↦ p.physical.vorticity y (p.data.physicalTime t)) :=
    p.output.contDiff_vorticity hw₀ hc₀ (p.time_mem t.property)
  have heq (q : ℝ × Icc (0 : ℝ) S) :
      deriv^[k] (fun y ↦ g.fields.vorticity y q.2) q.1 =
        p.data.vorticityScale q.2 * p.data.spatialScale q.2 ^ k *
          deriv^[k] (fun y ↦ p.physical.vorticity y (p.data.physicalTime q.2))
            (p.data.spatialScale q.2 * q.1) := by
    rw [hslice]
    simp only [← iteratedDeriv_eq_iterate]
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (contDiff_infty.mp (hsmooth q.2) k), mul_assoc]
  simp only [heq]
  have hΨ := p.output.continuous_iterate_deriv hw₀ hc₀ k
  have htime : Continuous (fun t : Icc (0 : ℝ) S ↦
      (⟨p.data.physicalTime t, p.time_mem t.property⟩ : Icc (0 : ℝ) p.duration)) :=
    p.time_continuous.subtype_mk _
  exact ((p.amplitude_continuous.comp continuous_snd).mul
    ((p.scale_continuous.comp continuous_snd).pow k)).mul
      (hΨ.comp (((p.scale_continuous.comp continuous_snd).mul continuous_fst).prodMk
        (htime.comp continuous_snd)))

namespace Dynamics

open DynamicRescalingData Stability.EvolvedSpatial

/-- The physical vorticity reconstructed from a global continuation of the constructed datum is
`C^∞` in space at every time before its lifetime. -/
theorem LocalInitialization.physical_contDiff_vorticity
    {ε : ℝ} (p : LocalInitialization ε) (g : GlobalNormalizedH2Trajectory p.datum)
    {γ : ℝ} (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -γ)
    {t : ℝ} (ht : t ∈ Ico 0 (ofRates g.forwardRate g.forwardRate).lifetime) :
    ContDiff ℝ ∞ (fun x ↦ (physicallyReconstructedFields
      (ofRates g.forwardRate g.forwardRate) (actualFields g.fields.vorticity)).vorticity x t) := by
  have hτ := rescaledTime_ofRates_nonneg g.continuous_forwardRate hγ hrate ht
  have hs := g.contDiff_vorticity p.smooth p.compact hτ
  exact contDiff_const.mul (hs.comp (contDiff_id.div_const _))

/-- Every spatial derivative of the physical vorticity reconstructed from a global continuation
of the constructed datum is jointly continuous on `ℝ × [0, T)`. -/
private theorem LocalInitialization.physical_continuousOn_iterate_deriv
    {ε : ℝ} (p : LocalInitialization ε) (g : GlobalNormalizedH2Trajectory p.datum)
    {γ : ℝ} (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -γ) (k : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv^[k] (fun y ↦ (physicallyReconstructedFields
      (ofRates g.forwardRate g.forwardRate) (actualFields g.fields.vorticity)).vorticity y q.2) q.1)
      (univ ×ˢ Ico 0 (ofRates g.forwardRate g.forwardRate).lifetime) := by
  set ρ := g.forwardRate with hρdef
  have hρ : Continuous ρ := g.continuous_forwardRate
  set data := ofRates ρ ρ with hdata
  set T := data.lifetime with hT
  have hlaws := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ satisfiesDynamicScaleODEsAt_ofRates hρ hρ s
  have hpositive := fun s (_ : s ∈ Ici (0 : ℝ)) ↦ vorticityScale_ofRates_pos ρ ρ s
  have himage : data.physicalTime '' Ici 0 = Ico 0 T :=
    physicalTime_image hlaws hpositive hrate hγ (physicalTime_ofRates_zero ρ ρ)
  have hτ : ∀ t ∈ Ico 0 T, 0 ≤ data.rescaledTime t := fun t ht ↦
    rescaledTime_ofRates_nonneg hρ hγ hrate ht
  have hτc : ContinuousOn data.rescaledTime (Ico 0 T) := by
    intro t ht
    rw [← himage] at ht
    obtain ⟨s, -, rfl⟩ := ht
    exact (rescaledTime_ofRates_hasStrictDerivAt ρ hρ s).hasDerivAt.continuousAt
      |>.continuousWithinAt
  have hA : Continuous data.vorticityScale := continuous_iff_continuousAt.mpr fun s ↦
    (satisfiesDynamicScaleODEsAt_ofRates hρ hρ s).vorticityScale_hasDerivAt.continuousAt
  have hL : Continuous data.spatialScale := continuous_iff_continuousAt.mpr fun s ↦
    (satisfiesDynamicScaleODEsAt_ofRates hρ hρ s).spatialScale_hasDerivAt.continuousAt
  have hA0 : ∀ s, data.vorticityScale s ≠ 0 := fun s ↦ (vorticityScale_ofRates_pos ρ ρ s).ne'
  have hL0 : ∀ s, data.spatialScale s ≠ 0 := fun s ↦ (spatialScale_ofRates_pos ρ ρ s).ne'
  set S : Set (ℝ × ℝ) := univ ×ˢ Ico 0 T with hS
  have hτS : ContinuousOn (fun z : ℝ × ℝ ↦ data.rescaledTime z.2) S :=
    hτc.comp continuous_snd.continuousOn fun z hz ↦ hz.2
  have hG := g.continuousOn_iterate_deriv p.smooth p.compact k
  have heq (z : ℝ × ℝ) (hz : z ∈ S) :
      deriv^[k] (fun y ↦ (physicallyReconstructedFields data
        (actualFields g.fields.vorticity)).vorticity y z.2) z.1 =
        (data.vorticityScale (data.rescaledTime z.2))⁻¹ *
          (data.spatialScale (data.rescaledTime z.2))⁻¹ ^ k *
          deriv^[k] (fun y ↦ g.fields.vorticity y (data.rescaledTime z.2))
            ((data.spatialScale (data.rescaledTime z.2))⁻¹ * z.1) := by
    have hs := g.contDiff_vorticity p.smooth p.compact (hτ z.2 hz.2)
    have hfun : (fun y ↦ (physicallyReconstructedFields data
        (actualFields g.fields.vorticity)).vorticity y z.2) =
        fun y ↦ (data.vorticityScale (data.rescaledTime z.2))⁻¹ *
          g.fields.vorticity ((data.spatialScale (data.rescaledTime z.2))⁻¹ * y)
            (data.rescaledTime z.2) := by
      funext y
      change (data.vorticityScale (data.rescaledTime z.2))⁻¹ *
        g.fields.vorticity (y / data.spatialScale (data.rescaledTime z.2))
          (data.rescaledTime z.2) = _
      rw [div_eq_inv_mul]
    rw [hfun]
    simp only [← iteratedDeriv_eq_iterate]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (contDiff_infty.mp hs k),
      mul_assoc]
  apply ContinuousOn.congr _ heq
  have hAS : ContinuousOn (fun z : ℝ × ℝ ↦ (data.vorticityScale (data.rescaledTime z.2))⁻¹) S :=
    (hA.comp_continuousOn hτS).inv₀ fun z _ ↦ hA0 _
  have hLS : ContinuousOn (fun z : ℝ × ℝ ↦ (data.spatialScale (data.rescaledTime z.2))⁻¹) S :=
    (hL.comp_continuousOn hτS).inv₀ fun z _ ↦ hL0 _
  have hΦ : ContinuousOn (fun z : ℝ × ℝ ↦
      ((data.spatialScale (data.rescaledTime z.2))⁻¹ * z.1, data.rescaledTime z.2)) S :=
    (hLS.mul continuous_fst.continuousOn).prodMk hτS
  exact (hAS.mul (hLS.pow k)).mul (hG.comp hΦ fun z hz ↦ ⟨mem_univ _, hτ z.2 hz.2⟩)

/-- The physical vorticity and velocity reconstructed from a global continuation of the
constructed datum are jointly `C^∞` on `ℝ × [0, T)`, with one-sided time derivatives at
`t = 0`. -/
theorem LocalInitialization.physical_contDiffOn
    {ε : ℝ} (p : LocalInitialization ε) (g : GlobalNormalizedH2Trajectory p.datum)
    {γ : ℝ} (hγ : 0 < γ) (hrate : ∀ τ ∈ Ici (0 : ℝ), g.forwardRate τ ≤ -γ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (physicallyReconstructedFields
      (ofRates g.forwardRate g.forwardRate) (actualFields g.fields.vorticity)).vorticity q.1 q.2)
        (univ ×ˢ Ico 0 (ofRates g.forwardRate g.forwardRate).lifetime) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (physicallyReconstructedFields
        (ofRates g.forwardRate g.forwardRate) (actualFields g.fields.vorticity)).velocity q.1 q.2)
          (univ ×ˢ Ico 0 (ofRates g.forwardRate g.forwardRate).lifetime) :=
  (p.physical_isClassicalSolutionFrom g hγ hrate).contDiffOn_fields
    (fun _ ht ↦ p.physical_contDiff_vorticity g hγ hrate ht)
    (p.physical_continuousOn_iterate_deriv g hγ hrate)

end Dynamics

end DeGregorio
