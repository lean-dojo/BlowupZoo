/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Characteristics
public import PDE.Fluid.DeGregorio.Iteration.Picard.SpatialTraces
import CAS.ExactTactic

/-!
# Closed derivative traces of the normalized Picard trajectory

The constructed scales transfer the continuous spatial derivative traces of
the H² output to the normalized fields. Their transport right-hand side is
therefore continuous on the closed slab.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open scoped Topology Sobolev

open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio

namespace Iteration

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

local notation "U" => hkCurveHilbertVelocity hT F

/-- Reciprocal scales cancel in the first spatial vorticity derivative. -/
theorem IsHkFrozenOutput.normalized_hasDerivAt_vorticity
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization U T) {τ : ℝ} (hτ : τ ∈ Icc 0 n.duration) (x : ℝ) :
    HasDerivAt (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).vorticity y τ)
      (deriv (fun y ↦ w y (n.data.physicalTime τ)) (n.data.spatialScale τ * x)) x := by
  have hd := (((h.contDiff_vorticity_on_Icc (n.time_mem hτ)).differentiable
    one_ne_zero (n.data.spatialScale τ * x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul (n.data.spatialScale τ))).const_mul
        (n.data.vorticityScale τ)
  change HasDerivAt (fun y ↦ n.data.vorticityScale τ *
    w (n.data.spatialScale τ * y) (n.data.physicalTime τ)) _ x
  convert hd using 1
  · rfl
  · rw [n.amplitude_eq]
    have hne := (n.scale_pos τ hτ).ne'
    cas using hne

/-- The normalized velocity derivative is the scaled Hilbert coefficient. -/
theorem IsHkFrozenOutput.normalized_hasDerivAt_velocity
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization U T) {τ : ℝ} (hτ : τ ∈ Icc 0 n.duration) (x : ℝ) :
    HasDerivAt (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).velocity y τ)
      (n.data.vorticityScale τ * c (n.data.spatialScale τ * x) (n.data.physicalTime τ)) x := by
  exact hasDerivAt_dynamicallyRescaledFields_velocity n.data ⟨w, U⟩ x τ
    (n.scale_pos τ hτ).ne'
    (h.velocity_derivative (n.data.spatialScale τ * x) (n.data.physicalTime τ))

/-- H² spatial derivative traces remain jointly continuous after normalization. -/
theorem IsHkFrozenOutput.continuous_normalized_spatial_deriv
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization U T) :
    Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦
      deriv (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).vorticity y p.2) p.1) := by
  have hc := h.continuous_spatial_deriv.comp
    (((n.continuous_spatialScale.comp continuous_snd).mul continuous_fst).prodMk
      (n.continuous_physicalTime.comp continuous_snd))
  apply hc.congr
  intro p
  exact (h.normalized_hasDerivAt_vorticity n p.2.property p.1).deriv.symm

/-- The normalized Hilbert derivative has continuous closed-time traces. -/
theorem IsHkFrozenOutput.continuous_normalized_velocity_deriv
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization U T) :
    Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦
      deriv (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).velocity y p.2) p.1) := by
  have hc := (n.continuous_vorticityScale.comp continuous_snd).mul
    (h.coefficient_continuous.comp
      (((n.continuous_spatialScale.comp continuous_snd).mul continuous_fst).prodMk
        (continuous_subtype_val.comp (n.continuous_physicalTime.comp continuous_snd))))
  apply hc.congr
  intro p
  exact (h.normalized_hasDerivAt_velocity n p.2.property p.1).deriv.symm

end Iteration

namespace IsNormalizedLocalTrajectory

variable {w₀ : ℝ → ℝ} {fields : Fields} {rate : ℝ → ℝ} {S : ℝ}
  (h : IsNormalizedLocalTrajectory w₀ fields rate S)
  (hwx : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
    deriv (fun y ↦ fields.vorticity y p.2) p.1))
  (hux : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
    deriv (fun y ↦ fields.velocity y p.2) p.1))

include h hwx hux in
/-- Spatial derivative traces determine a continuous closed transport value.
Both derivative continuity hypotheses are derived for the Picard output
by the preceding normalization theorems. -/
theorem continuous_transport_rhs :
    Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
      (rate p.2 + deriv (fun y ↦ fields.velocity y p.2) p.1) *
        fields.vorticity p.1 p.2 -
      (rate p.2 * p.1 + fields.velocity p.1 p.2) *
        deriv (fun y ↦ fields.vorticity y p.2) p.1) := by
  have hr : Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦ rate p.2) :=
    (continuousOn_iff_continuous_domRestrict.mp h.continuous_rate).comp continuous_snd
  exact ((hr.add hux).mul h.continuous_vorticity).sub
    (((hr.mul continuous_fst).add h.continuous_velocity).mul hwx)

end IsNormalizedLocalTrajectory

end DeGregorio
