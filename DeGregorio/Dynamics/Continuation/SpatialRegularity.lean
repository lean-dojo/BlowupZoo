/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.PhysicalSlab
public import DeGregorio.Dynamics.Continuation.Segment
public import DeGregorio.Dynamics.Continuation.Maximal
public import DeGregorio.Dynamics.LocalTrajectory.SecondTraces

/-!
# Spatial C² persistence along normalized continuations

Each finite slab is reconstructed in physical coordinates and recognized as
the same coupled transport solution with the original datum. Transport
regularity then propagates two spatial derivatives, and the explicit scaling
transfers them back. This is not a Sobolev embedding from H² to C².
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

namespace PhysicalSlabRealization

variable {w₀ : ℝ → ℝ} {fields : Fields} {T : ℝ}
    (p : PhysicalSlabRealization w₀ fields T)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀)

include p hw₀ hc₀

/-- The transport regularity theorem applies to the reconstructed whole slab
with the original smooth compact datum. -/
private theorem contDiff_two_vorticity {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 2 (fun x ↦ fields.vorticity x t) := by
  have hd : ContDiff ℝ 2 (fun x ↦
      (dynamicallyRescaledFields p.data p.physical).vorticity x t) :=
    contDiff_const.mul
      ((p.output.contDiff_two_vorticity_on_Icc p.duration_pos hw₀ hc₀ (p.time_mem ht)).comp
        (contDiff_const.mul contDiff_id))
  simpa only [p.recover] using hd

/-- The second spatial derivative transforms by the amplitude times
the square of the spatial scale. -/
private theorem second_deriv_vorticity {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (deriv (fun y ↦ fields.vorticity y t)) x =
      (p.data.vorticityScale t * p.data.spatialScale t * p.data.spatialScale t) *
        deriv (deriv (fun y ↦ p.physical.vorticity y (p.data.physicalTime t)))
          (p.data.spatialScale t * x) := by
  have hc := p.output.contDiff_two_vorticity_on_Icc p.duration_pos hw₀ hc₀ (p.time_mem ht)
  have he :
      deriv (fun y ↦ fields.vorticity y t) =
        fun y ↦ (p.data.vorticityScale t * p.data.spatialScale t) *
          deriv (fun z ↦ p.physical.vorticity z (p.data.physicalTime t))
            (p.data.spatialScale t * y) := by
    simpa only [p.recover] using
      (funext fun y ↦ deriv_dynamicallyRescaledFields_vorticity p.data p.physical y t
        (hc.differentiable (by norm_num) _))
  rw [he]
  have hd := (((hc.differentiable_deriv_two (p.data.spatialScale t * x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul (p.data.spatialScale t))).const_mul
      (p.data.vorticityScale t * p.data.spatialScale t)).deriv
  simpa only [Function.comp_apply, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using hd

/-- Joint second spatial traces and a uniform finite-slab bound are derived
from the physical transport theorem and continuous scale factors. -/
private theorem continuous_second_deriv_and_bound :
    Continuous (fun q : ℝ × Icc (0 : ℝ) T ↦
      deriv (deriv (fun y ↦ fields.vorticity y q.2)) q.1) ∧
      ∃ C ≥ 0, ∀ (t : Icc (0 : ℝ) T) x,
        ‖deriv (deriv (fun y ↦ fields.vorticity y t)) x‖ ≤ C := by
  obtain ⟨hd, C, hC, hb⟩ :=
    p.output.continuous_spatial_second_deriv_and_bound p.duration_pos hw₀ hc₀
  let k : Icc (0 : ℝ) T → ℝ := fun t ↦
    p.data.vorticityScale t * p.data.spatialScale t * p.data.spatialScale t
  have hk : Continuous k :=
    (p.amplitude_continuous.mul p.scale_continuous).mul p.scale_continuous
  have htime : Continuous (fun t : Icc (0 : ℝ) T ↦
      (⟨p.data.physicalTime t, p.time_mem t.property⟩ : Icc (0 : ℝ) p.duration)) :=
    p.time_continuous.subtype_mk _
  have hcont := (hk.comp
    (continuous_snd : Continuous (Prod.snd : ℝ × Icc (0 : ℝ) T → _))).mul
      (hd.comp (((p.scale_continuous.comp continuous_snd).mul continuous_fst).prodMk
        (htime.comp continuous_snd)))
  refine ⟨hcont.congr (fun q ↦ (p.second_deriv_vorticity hw₀ hc₀ q.2.property q.1).symm), ?_⟩
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  refine ⟨|K| * C, mul_nonneg (abs_nonneg _) hC, fun t x ↦ ?_⟩
  rw [p.second_deriv_vorticity hw₀ hc₀ t.property x, norm_mul]
  exact mul_le_mul ((hK t (mem_univ t)).trans (le_abs_self K))
    (hb ⟨p.data.physicalTime t, p.time_mem t.property⟩ _) (norm_nonneg _) (abs_nonneg _)

end PhysicalSlabRealization

/-- Smooth compact initial data propagate spatial C² and joint bounded
second spatial traces on any closed normalized H² slab. The equation supplies the extra regularity
beyond Sobolev embedding. -/
private theorem IsNormalizedLocalTrajectory.spatial_regularity_of_h2
    {w₀ : ℝ → ℝ} {fields : Fields} {ρ : ℝ → ℝ} {T : ℝ} {B : NNReal}
    (h : IsNormalizedLocalTrajectory w₀ fields ρ T)
    {f : Icc (0 : ℝ) T → DerivLp 1 2 univ}
    (hf : ∀ t, f t ∈ supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B)
    (hrep : ∀ t, (oneDimensionalPushforwardL2 (f t) : ℝ → ℝ)
      =ᵐ[volume] fun x ↦ fields.vorticity x t)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀) :
    (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun x ↦ fields.vorticity x t)) ∧
      Continuous (fun q : ℝ × Icc (0 : ℝ) T ↦
        deriv (deriv (fun y ↦ fields.vorticity y q.2)) q.1) ∧
      ∃ C ≥ 0, ∀ (t : Icc (0 : ℝ) T) x,
        ‖deriv (deriv (fun y ↦ fields.vorticity y t)) x‖ ≤ C := by
  have hbase := Iteration.continuous_base_of_common_compact_support
    (f := f) (w := fun t x ↦ fields.vorticity x t) isCompact_Icc h.continuous_vorticity
    (fun t ↦ subset_closure.trans (h.support t t.property)) hrep
  let F : C(Icc (0 : ℝ) T, supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B) :=
    ⟨fun t ↦ ⟨f t, hf t⟩, hbase.subtype_mk _⟩
  obtain ⟨p⟩ := h.exists_physicalSlabRealization F hrep
  exact ⟨fun _ ht ↦ p.contDiff_two_vorticity hw₀ hc₀ ht,
    p.continuous_second_deriv_and_bound hw₀ hc₀⟩

namespace NormalizedH2Segment

variable {w₀ : ℝ → ℝ} (a : NormalizedH2Segment w₀)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀)

include a hw₀ hc₀

/-- Every shorter closed slab of a continued segment inherits spatial C², joint
second traces, and a finite second-derivative bound from the smooth compact
datum, across all earlier restart points. -/
theorem spatial_regularity_on_Icc {s : ℝ} (hs : s ∈ Ioo 0 a.duration) :
    (∀ t ∈ Icc 0 s, ContDiff ℝ 2 (fun x ↦ a.fields.vorticity x t)) ∧
      Continuous (fun q : ℝ × Icc (0 : ℝ) s ↦
        deriv (deriv (fun y ↦ a.fields.vorticity y q.2)) q.1) ∧
      ∃ C ≥ 0, ∀ (t : Icc (0 : ℝ) s) x,
        ‖deriv (deriv (fun y ↦ a.fields.vorticity y t)) x‖ ≤ C := by
  obtain ⟨B, hB⟩ := a.locally_bounded s hs
  exact (a.trajectory.restriction s hs).spatial_regularity_of_h2
    (fun t ↦ hB t t.property)
    (fun t ↦ a.representative t ⟨t.property.1, t.property.2.trans_lt hs.2⟩) hw₀ hc₀

end NormalizedH2Segment

end DeGregorio
