/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.SpatialRegularity
public import PDE.Fluid.DeGregorio.Iteration.HilbertCoefficientDerivative

/-!
# Coupled spatial traces on continued normalized slabs

The H² Hilbert coefficient supplies two velocity derivatives independently
of vorticity C². Combined with transport persistence, these traces discharge
the compactness hypotheses of the differentiated transport bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio.NormalizedH2Segment

open Iteration

variable {w₀ : ℝ → ℝ} (a : NormalizedH2Segment w₀)

/-- Locally bounded H² supplies joint first derivatives of both fields,
joint second velocity derivatives, and C² velocity slices. Smooth initial
data are not needed for this Hilbert regularity statement. -/
theorem coupled_spatial_traces_on_Icc {s : ℝ} (hs : s ∈ Ioo 0 a.duration) :
    (∀ t ∈ Icc 0 s, ContDiff ℝ 2 (fun x ↦ a.fields.velocity x t)) ∧
      Continuous (fun q : ℝ × Icc (0 : ℝ) s ↦
        deriv (fun y ↦ a.fields.vorticity y q.2) q.1) ∧
      Continuous (fun q : ℝ × Icc (0 : ℝ) s ↦
        deriv (fun y ↦ a.fields.velocity y q.2) q.1) ∧
      Continuous (fun q : ℝ × Icc (0 : ℝ) s ↦
        deriv (deriv (fun y ↦ a.fields.velocity y q.2)) q.1) := by
  obtain ⟨B, hB⟩ := a.locally_bounded s hs
  let h := a.trajectory.restriction s hs
  have ht (t : Icc (0 : ℝ) s) : (t : ℝ) ∈ Ico 0 a.duration :=
    ⟨t.property.1, t.property.2.trans_lt hs.2⟩
  have hrep (t : Icc (0 : ℝ) s) := a.representative t (ht t)
  have hbase := continuous_base_of_common_compact_support
    (f := fun t : Icc (0 : ℝ) s ↦ a.base t)
    (w := fun t x ↦ a.fields.vorticity x t) isCompact_Icc h.continuous_vorticity
    (fun t ↦ subset_closure.trans (h.support t t.property)) hrep
  let F : C(Icc (0 : ℝ) s, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B) :=
    ⟨fun t ↦ ⟨a.base t, hB t t.property⟩, hbase.subtype_mk _⟩
  obtain ⟨c, hc, hpair, hvel, _, _⟩ := exists_hkCurve_hilbert_coefficient hs.1.le F
  obtain ⟨d, hd, hder, _, _⟩ :=
    exists_hkCurve_hilbert_coefficient_hasDerivAt hs.1.le F hc hpair
  have hueq (t : Icc (0 : ℝ) s) :
      (fun x ↦ a.fields.velocity x t) = fun x ↦ hkCurveHilbertVelocity hs.1.le F x t := by
    rw [a.trajectory.velocity_eq_hilbertPVVelocity (ht t)]
    have hcompact : HasCompactSupport (fun x ↦ a.fields.vorticity x t) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.support t t.property)
    rw [hilbertPVVelocity_eq_l2Primitive_of_ae (h.spatial_vorticity t t.property)
      hcompact (hrep t)]
    simp only [hkCurveHilbertVelocity, projIcc_of_mem hs.1.le t.property, F,
      ContinuousMap.coe_mk]
  have hud (t : Icc (0 : ℝ) s) (x : ℝ) :
      HasDerivAt (fun y ↦ a.fields.velocity y t) (c x t) x := by
    rw [hueq t]
    exact hvel x t
  have hudd (t : Icc (0 : ℝ) s) (x : ℝ) :
      HasDerivAt (deriv (fun y ↦ a.fields.velocity y t)) (d x t) x := by
    rw [show deriv (fun y ↦ a.fields.velocity y t) = fun y ↦ c y t from
      funext fun y ↦ (hud t y).deriv]
    exact hder x t
  have hdc : Continuous (fun q : ℝ × Icc (0 : ℝ) s ↦ d q.1 q.2) :=
    hd.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine ⟨?_, (continuous_representative_and_deriv_of_hkBaseBall hbase
    (fun t ↦ (hB t t.property).1)
    (fun t ↦ (h.spatial_vorticity t t.property).continuous) hrep).2, ?_,
      hdc.congr (fun q ↦ (hudd q.2 q.1).deriv.symm)⟩
  · intro t ht'
    let τ : Icc (0 : ℝ) s := ⟨t, ht'⟩
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun x ↦ (hud τ x).differentiableAt, by simp, ?_⟩
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x ↦ (hudd τ x).differentiableAt, ?_⟩
    exact (hdc.comp (continuous_id.prodMk continuous_const)).congr
      fun x ↦ (hudd τ x).deriv.symm
  · exact (hc.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr
        (fun q ↦ (hud q.2 q.1).deriv.symm)

end DeGregorio.NormalizedH2Segment
