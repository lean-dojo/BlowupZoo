/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Sobolev
public import PDE.Fluid.DeGregorio.DynamicRescaling.Reconstruction
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.PhysicalRecognition
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.SupportedContinuity
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.SupportedRepresentative

/-!
# A physical realization of a finite normalized slab

The clock and the H² graph are reconstructed on the whole closed slab.
The resulting physical trajectory satisfies the coupled Picard output
contract with the original initial datum, including across any restart seams.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

/-- A physical realization of the whole finite normalized slab.
All fields in this witness are constructed from the normalized trajectory. -/
structure PhysicalSlabRealization (w₀ : ℝ → ℝ) (fields : Fields) (T : ℝ) where
  /-- Physical duration. -/
  duration : ℝ
  /-- Physical time advances strictly. -/
  duration_pos : 0 < duration
  /-- One compact physical support enclosure. -/
  radius : ℝ
  /-- Uniform physical H² bound on this finite slab. -/
  bound : NNReal
  /-- Continuous physical base curve. -/
  base : C(Icc (0 : ℝ) duration, supportedHkBaseBall 1 2 univ
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-radius) radius) bound)
  /-- Initial H² graph. -/
  initialGraph : W^{2,2}(ℝ^1)
  /-- The physical fields. -/
  physical : Fields
  /-- The continuous Hilbert coefficient of the physical curve. -/
  coefficient : ℝ → ℝ → ℝ
  /-- The equation supplies the analytic Picard contract. -/
  output : Iteration.IsHkFrozenOutput duration_pos.le base base initialGraph w₀
    coefficient physical.vorticity
  /-- The scaling and clock. -/
  data : DynamicRescalingData
  /-- Reconstruction recovers the given fields. -/
  recover : dynamicallyRescaledFields data physical = fields
  /-- The finite clock stays in the physical slab. -/
  time_mem : MapsTo data.physicalTime (Icc 0 T) (Icc 0 duration)
  /-- The clock is continuous up to both traces. -/
  time_continuous : Continuous (fun t : Icc (0 : ℝ) T ↦ data.physicalTime t)
  /-- The spatial scale is continuous up to both traces. -/
  scale_continuous : Continuous (fun t : Icc (0 : ℝ) T ↦ data.spatialScale t)
  /-- The amplitude is continuous up to both traces. -/
  amplitude_continuous : Continuous (fun t : Icc (0 : ℝ) T ↦ data.vorticityScale t)

open DynamicRescalingData Iteration

/-- A closed normalized H² trajectory has a constructed physical coupled
output on the whole corresponding physical slab. No physical regularity
or higher spatial derivatives are supplied as inputs. -/
theorem IsNormalizedLocalTrajectory.exists_physicalSlabRealization
    {w₀ : ℝ → ℝ} {fields : Fields} {ρ : ℝ → ℝ} {T : ℝ} {B : NNReal}
    (h : IsNormalizedLocalTrajectory w₀ fields ρ T)
    (F : C(Icc (0 : ℝ) T, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B))
    (hrep : ∀ t, (oneDimensionalPushforwardL2 (F t).val : ℝ → ℝ)
      =ᵐ[volume] fun x ↦ fields.vorticity x t) :
    Nonempty (PhysicalSlabRealization w₀ fields T) := by
  let r : ℝ → ℝ := fun t ↦ ρ (projIcc 0 T h.duration_pos.le t)
  have hr : Continuous r := (continuousOn_iff_continuous_domRestrict.mp
    h.continuous_rate).comp (continuous_projIcc (h := h.duration_pos.le))
  have hre (t : ℝ) (ht : t ∈ Icc 0 T) : r t = ρ t := by
    simp only [r, projIcc_of_mem h.duration_pos.le ht]
  let data := ofRates r r
  have hA : Continuous data.vorticityScale := continuous_iff_continuousAt.mpr
    fun t ↦ (satisfiesDynamicScaleODEsAt_ofRates hr hr t).vorticityScale_hasDerivAt.continuousAt
  have hL : Continuous data.spatialScale := continuous_iff_continuousAt.mpr
    fun t ↦ (satisfiesDynamicScaleODEsAt_ofRates hr hr t).spatialScale_hasDerivAt.continuousAt
  have hp : Continuous data.physicalTime := continuous_iff_continuousAt.mpr
    fun t ↦ (physicalTime_ofRates_hasStrictDerivAt r hr t).hasDerivAt.continuousAt
  have hmono : StrictMono data.physicalTime := physicalTime_ofRates_strictMono r hr
  have hp0 : data.physicalTime 0 = 0 := physicalTime_ofRates_zero r r
  let P := data.physicalTime T
  have hP : 0 < P := by simpa only [hp0] using hmono h.duration_pos
  have himg : data.physicalTime '' Icc 0 T = Icc 0 P := by
    simpa only [hp0] using hp.image_Icc_of_strictMono hmono (a := 0) (b := T)
  have himgo : data.physicalTime '' Ioo 0 T = Ioo 0 P := by
    simpa only [hp0] using hp.image_Ioo_of_strictMono hmono (a := 0) (b := T)
  have hinv (t : ℝ) (ht : t ∈ Icc 0 P) :
      data.rescaledTime t ∈ Icc 0 T ∧ data.physicalTime (data.rescaledTime t) = t := by
    obtain ⟨s, hs, rfl⟩ := himg.symm ▸ ht
    simpa only [data, rescaledTime_ofRates_physicalTime r hr] using
      (show s ∈ Icc 0 T ∧ data.physicalTime s = data.physicalTime s from ⟨hs, rfl⟩)
  let τ : Icc (0 : ℝ) P → Icc (0 : ℝ) T :=
    fun t ↦ ⟨data.rescaledTime t, (hinv t t.property).1⟩
  have hτ : Continuous τ := by
    refine (continuous_iff_continuousAt.mpr fun t ↦ ?_).subtype_mk _
    have hc := (rescaledTime_ofRates_hasStrictDerivAt r hr
      (data.rescaledTime t)).hasDerivAt.continuousAt
    rw [(hinv t t.property).2] at hc
    exact hc.comp continuous_subtype_val.continuousAt
  let phys := physicallyReconstructedFields data fields
  have hsol : IsClassicalRescaledSolutionOn 1 fields r r (Ioo 0 T) := by
    refine ⟨h.solution.regularity, ?_, h.solution.biotSavart⟩
    intro x t ht
    simpa only [hre t (Ioo_subset_Icc_self ht)] using h.solution.transport (x := x) ht
  have hphys : IsClassicalSolutionOn 1 phys (Ioo 0 P) := by
    simpa only [← himgo] using hsol.physicallyReconstructedFields hr hr
  have htc : Continuous (fun t : Icc (0 : ℝ) P ↦ data.rescaledTime t) :=
    continuous_subtype_val.comp hτ
  have hAc := hA.comp htc
  have hLc := hL.comp htc
  have hLpos (t : ℝ) : 0 < data.spatialScale t := spatialScale_ofRates_pos r r t
  have hApos (t : ℝ) : 0 < data.vorticityScale t := vorticityScale_ofRates_pos r r t
  have hw : Continuous (fun p : ℝ × Icc (0 : ℝ) P ↦ phys.vorticity p.1 p.2) :=
    ((hAc.inv₀ (fun t ↦ (hApos _).ne')).comp continuous_snd).mul
      (h.continuous_vorticity.comp
        ((continuous_fst.div (hLc.comp continuous_snd) (fun p ↦ (hLpos _).ne')).prodMk
          (hτ.comp continuous_snd)))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hL.continuousOn : ContinuousOn data.spatialScale (Icc 0 T))
  let R := 10 * |D|
  have hsupport (t : ℝ) (ht : t ∈ Icc 0 P) :
      tsupport (fun x ↦ phys.vorticity x t) ⊆ Icc (-R) R := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    have hnon : fields.vorticity (x / data.spatialScale (data.rescaledTime t))
        (data.rescaledTime t) ≠ 0 :=
      fun hz ↦ hx (by simp only [phys, physicallyReconstructedFields, hz, mul_zero])
    have ha : |x / data.spatialScale (data.rescaledTime t)| ≤ 10 :=
      abs_le.mpr (h.support _ (hinv t ht).1 (subset_closure hnon))
    have hb : data.spatialScale (data.rescaledTime t) ≤ |D| :=
      (le_abs_self _).trans ((hD _ (hinv t ht).1).trans (le_abs_self _))
    rw [abs_div, abs_of_pos (hLpos _), div_le_iff₀ (hLpos _)] at ha
    exact abs_le.mp (ha.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  choose W hWnorm hWbase using fun t : Icc (0 : ℝ) P ↦ (F (τ t)).property.1
  have hWr (t : Icc (0 : ℝ) P) :
      (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (W t)) : ℝ → ℝ)
        =ᵐ[volume] fun x ↦ fields.vorticity x (τ t) :=
    hWbase t ▸ hrep (τ t)
  choose V hVr hVn using fun t : Icc (0 : ℝ) P ↦ exists_h2_scaled_representative (W t)
    (h.spatial_vorticity _ (τ t).property).continuous (hWr t)
    (data.vorticityScale (τ t))⁻¹ (inv_pos.mpr (hLpos (τ t)))
  have hVrep (t : Icc (0 : ℝ) P) :
      (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (V t)) : ℝ → ℝ)
        =ᵐ[volume] fun x ↦ phys.vorticity x t := by
    simpa only [phys, physicallyReconstructedFields, τ, div_eq_mul_inv, mul_comm] using hVr t
  let C : Icc (0 : ℝ) P → ℝ := fun t ↦
    |(data.vorticityScale (τ t))⁻¹| * (succOrderAssemblyNormBound 1 1 *
      (Real.sqrt ((data.spatialScale (τ t))⁻¹)⁻¹ *
        (1 + 2 * ((data.spatialScale (τ t))⁻¹ +
          (data.spatialScale (τ t))⁻¹ * (data.spatialScale (τ t))⁻¹)) * B))
  have hLi : Continuous (fun t : Icc (0 : ℝ) P ↦ (data.spatialScale (τ t))⁻¹) :=
    hLc.inv₀ (fun t ↦ (hLpos _).ne')
  have hC : Continuous C :=
    (hAc.inv₀ (fun t ↦ (hApos _).ne')).abs.mul (continuous_const.mul
      (((hLi.inv₀ (fun t ↦ inv_ne_zero (hLpos _).ne')).sqrt.mul
        (continuous_const.add (continuous_const.mul (hLi.add (hLi.mul hLi))))).mul
          continuous_const))
  have hCV (t : Icc (0 : ℝ) P) : ‖V t‖ ≤ C t := by
    apply (hVn t).trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ succOrderAssemblyNormBound_nonneg
    apply mul_le_mul_of_nonneg_left (hWnorm t)
    have hpos := hLpos (τ t)
    positivity
  obtain ⟨s, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (Icc (0 : ℝ) P)).Nonempty from ⟨⟨0, le_rfl, hP.le⟩, mem_univ _⟩)
    hC.continuousOn
  let K : NNReal := ⟨C s, (norm_nonneg _).trans (hCV s)⟩
  have hVbound (t : Icc (0 : ℝ) P) : ‖V t‖ ≤ K := (hCV t).trans (hmax (mem_univ t))
  have hbase := continuous_base_of_common_compact_support
    (f := fun t : Icc (0 : ℝ) P ↦ wkpBaseCoordinateCLM (V t))
    (w := fun t x ↦ phys.vorticity x t) isCompact_Icc hw
    (fun t ↦ subset_closure.trans (hsupport t t.property)) hVrep
  let G : C(Icc (0 : ℝ) P, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) K) :=
    ⟨fun t ↦ ⟨wkpBaseCoordinateCLM (V t),
      mem_supportedHkBaseBall_of_real_representative measurableSet_Icc
        ⟨V t, hVbound t, rfl⟩ (hVrep t) (subset_closure.trans (hsupport t t.property))⟩,
      hbase.subtype_mk _⟩
  have hzero (t : ℝ) (ht : t ∈ Ioo 0 P) : phys.velocity 0 t = 0 := by
    simp only [phys, physicallyReconstructedFields, zero_div,
      h.origin _ (hinv t (Ioo_subset_Icc_self ht)).1, mul_zero]
  obtain ⟨W₀, c, hout⟩ := exists_isHkFrozenOutput_of_classical hP.le G
    hphys hw hVrep hsupport hzero
  have hinit : (fun x ↦ phys.vorticity x 0) = w₀ := funext fun x ↦ by
    simp only [phys, physicallyReconstructedFields, data, rescaledTime_ofRates_zero r hr,
      vorticityScale_ofRates_zero, spatialScale_ofRates_zero, inv_one, div_one, one_mul,
      h.initial]
  rw [hinit] at hout
  exact ⟨⟨P, hP, R, K, G, W₀, phys, c, hout, data,
    dynamicallyRescaledFields_physicallyReconstructedFields r hr fields,
    fun t ht ↦ himg ▸ mem_image_of_mem _ ht,
    hp.comp continuous_subtype_val, hL.comp continuous_subtype_val,
    hA.comp continuous_subtype_val⟩⟩

end DeGregorio
