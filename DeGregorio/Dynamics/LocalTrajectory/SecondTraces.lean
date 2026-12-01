/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.SpatialRegularity
public import DeGregorio.Dynamics.LocalTrajectory.Traces
public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.SupportedContinuity

/-!
# Closed second spatial derivatives of the normalized trajectory

The propagated H² graph of the first derivative has a continuous L² base:
the first derivative is jointly continuous and has fixed compact
support. The existing compact Sobolev convergence theorem then gives joint
continuity of the second derivative. Endpoint normalization preserves these
traces and their uniform bound.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open scoped Topology Sobolev ENNReal
open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

local notation "U" => hkCurveHilbertVelocity hT F

/-- The second spatial derivative is jointly continuous on the closed
local slab and has a uniform bound from the propagated derivative graph. -/
theorem IsHkFrozenOutput.continuous_spatial_second_deriv_and_bound
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀) :
    Continuous (fun p : ℝ × Icc (0 : ℝ) T ↦
      deriv (deriv (fun x ↦ w x p.2)) p.1) ∧
      ∃ C ≥ 0, ∀ (t : Icc (0 : ℝ) T) x, ‖deriv (deriv (fun y ↦ w y t)) x‖ ≤ C := by
  obtain ⟨q, _, ⟨C, hC, hqnorm⟩, hqrep⟩ :=
    h.exists_h2_spatialDerivative_of_contDiff hpos hw₀ hc₀
  have hrep (t : Icc (0 : ℝ) T) :
      (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (q t)) : ℝ → ℝ)
        =ᵐ[volume] deriv (fun x ↦ w x t) :=
    (realLineRepresentative_lowerOrder_ae (q t)).trans (.of_eq (hqrep t))
  have hv (t : Icc (0 : ℝ) T) : Continuous (deriv (fun x ↦ w x t)) :=
    (h.contDiff_vorticity_on_Icc t.property).continuous_deriv_one
  have hbase := continuous_base_of_common_compact_support isCompact_Icc
    h.continuous_spatial_deriv
    (fun t ↦ support_deriv_subset.trans (h.tsupport_on_Icc t.property)) hrep
  have hball (t : Icc (0 : ℝ) T) :
      wkpBaseCoordinateCLM (q t) ∈ hkBaseBall 1 2 univ (⟨C, hC⟩ : NNReal) :=
    ⟨q t, hqnorm t, rfl⟩
  refine ⟨(continuous_representative_and_deriv_of_hkBaseBall hbase hball hv hrep).2,
    2 * C, by positivity, fun t x ↦ ?_⟩
  exact ((contDiff_and_bounds_of_h2_representative (q t) (hv t) (hrep t)).2 x).2.trans
    (mul_le_mul_of_nonneg_left (hqnorm t) (by norm_num))

/-- The endpoint-normalized vorticity is spatially C² at every closed
local time, derived from smooth compact initial data. -/
theorem IsHkFrozenOutput.contDiff_two_normalized_vorticity
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀)
    (n : LocalEndpointNormalization U T) {τ : ℝ} (hτ : τ ∈ Icc 0 n.duration) :
    ContDiff ℝ 2 (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).vorticity y τ) := by
  change ContDiff ℝ 2 (fun y ↦ n.data.vorticityScale τ *
    w (n.data.spatialScale τ * y) (n.data.physicalTime τ))
  exact contDiff_const.mul
    ((h.contDiff_two_vorticity_on_Icc hpos hw₀ hc₀ (n.time_mem hτ)).comp
      (contDiff_const.mul contDiff_id))

/-- Reciprocal normalization leaves only one spatial scale factor in the
second vorticity derivative. -/
private theorem IsHkFrozenOutput.normalized_second_deriv_vorticity
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀)
    (n : LocalEndpointNormalization U T) {τ : ℝ} (hτ : τ ∈ Icc 0 n.duration) (x : ℝ) :
    deriv (deriv (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).vorticity y τ)) x =
      n.data.spatialScale τ *
        deriv (deriv (fun y ↦ w y (n.data.physicalTime τ))) (n.data.spatialScale τ * x) := by
  have heq :
      deriv (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).vorticity y τ) =
        fun y ↦ deriv (fun z ↦ w z (n.data.physicalTime τ)) (n.data.spatialScale τ * y) :=
    funext fun y ↦ (h.normalized_hasDerivAt_vorticity n hτ y).deriv
  rw [heq]
  have hd := (h.contDiff_two_vorticity_on_Icc hpos hw₀ hc₀
    (n.time_mem hτ)).differentiable_deriv_two
  have hp := ((hd (n.data.spatialScale τ * x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul (n.data.spatialScale τ))).deriv
  simpa only [Function.comp_def, mul_one] using hp.trans (mul_comm _ _)

/-- Joint continuity and a uniform second-derivative bound survive the
constructed local normalization. -/
theorem IsHkFrozenOutput.continuous_normalized_second_deriv_and_bound
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀)
    (n : LocalEndpointNormalization U T) :
    Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦
      deriv (deriv (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).vorticity y p.2)) p.1) ∧
      ∃ C ≥ 0, ∀ (τ : Icc (0 : ℝ) n.duration) x,
        ‖deriv (deriv (fun y ↦
          (dynamicallyRescaledFields n.data ⟨w, U⟩).vorticity y τ)) x‖ ≤ C := by
  obtain ⟨hd, C, hC, hbound⟩ :=
    h.continuous_spatial_second_deriv_and_bound hpos hw₀ hc₀
  have hcont := (n.continuous_spatialScale.comp
    (continuous_snd : Continuous (Prod.snd : ℝ × Icc (0 : ℝ) n.duration → _))).mul
      (hd.comp (((n.continuous_spatialScale.comp continuous_snd).mul continuous_fst).prodMk
        (n.continuous_physicalTime.comp continuous_snd)))
  refine ⟨hcont.congr (fun p ↦
    (h.normalized_second_deriv_vorticity hpos hw₀ hc₀ n p.2.property p.1).symm), ?_⟩
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    n.continuous_spatialScale.continuousOn
  refine ⟨|L| * C, mul_nonneg (abs_nonneg _) hC, fun τ x ↦ ?_⟩
  rw [h.normalized_second_deriv_vorticity hpos hw₀ hc₀ n τ.property x, norm_mul]
  exact mul_le_mul ((hL τ (mem_univ τ)).trans (le_abs_self L))
    (hbound ⟨n.data.physicalTime τ, n.time_mem τ.property⟩ _) (norm_nonneg _) (abs_nonneg _)

end DeGregorio.Iteration
