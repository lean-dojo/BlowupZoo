/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Traces
public import PDE.Fluid.DeGregorio.Iteration.HilbertCoefficientDerivative

/-!
# Second velocity derivatives of the normalized local trajectory

The H² input curve already supplies a jointly continuous spatial derivative
of its Hilbert coefficient. Reciprocal endpoint normalization cancels the
extra spatial scale in the second velocity derivative. This gives C²
velocity slices and continuous closed-time curvature traces without assuming
a second classical derivative of vorticity.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis PDE.Common
open scoped Sobolev
open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

local notation "U" => hkCurveHilbertVelocity hT F

/-- The normalized velocity has a continuous second derivative bounded
by the physical H² budget. The amplitude and spatial scales cancel exactly. -/
private theorem IsHkFrozenOutput.exists_normalized_velocity_second_derivative
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization U T) :
    ∃ D : ℝ → Icc (0 : ℝ) n.duration → ℝ,
      Continuous (Function.uncurry D) ∧
      (∀ (x : ℝ) (τ : Icc (0 : ℝ) n.duration), HasDerivAt
        (deriv (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).velocity y τ))
        (D x τ) x) ∧
      ∀ x τ, ‖D x τ‖ ≤ 2 * (B : ℝ) := by
  obtain ⟨d, hd, hderiv, hbound, _⟩ :=
    exists_hkCurve_hilbert_coefficient_hasDerivAt hT F
      h.coefficient_continuous h.hilbert_pair
  let D : ℝ → Icc (0 : ℝ) n.duration → ℝ :=
    fun x τ ↦ d (n.data.spatialScale τ * x) (n.data.physicalTime τ)
  refine ⟨D, hd.comp
    (((n.continuous_spatialScale.comp continuous_snd).mul continuous_fst).prodMk
      (continuous_subtype_val.comp (n.continuous_physicalTime.comp continuous_snd))),
    ?_, fun x τ ↦ hbound _ _⟩
  intro x τ
  have heq :
      deriv (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).velocity y τ) =
        fun y ↦ n.data.vorticityScale τ *
          c (n.data.spatialScale τ * y) (n.data.physicalTime τ) :=
    funext fun y ↦ (h.normalized_hasDerivAt_velocity n τ.property y).deriv
  rw [heq]
  have hp := ((hderiv (n.data.spatialScale τ * x) (n.data.physicalTime τ)).comp x
    ((hasDerivAt_id x).const_mul (n.data.spatialScale τ))).const_mul
      (n.data.vorticityScale τ)
  convert hp using 1
  · rfl
  · dsimp only [D]
    rw [n.amplitude_eq]
    field_simp [(n.scale_pos τ τ.property).ne']

/-- The normalized velocity is spatially C² at every closed local time. -/
theorem IsHkFrozenOutput.contDiff_two_normalized_velocity
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization U T) {τ : ℝ} (hτ : τ ∈ Icc 0 n.duration) :
    ContDiff ℝ 2 (fun y ↦ (dynamicallyRescaledFields n.data ⟨w, U⟩).velocity y τ) := by
  obtain ⟨D, hD, hderiv, _⟩ := h.exists_normalized_velocity_second_derivative n
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x ↦ (h.normalized_hasDerivAt_velocity n hτ x).differentiableAt,
    by simp, ?_⟩
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x ↦ (hderiv x ⟨τ, hτ⟩).differentiableAt, ?_⟩
  exact (hD.comp (continuous_id.prodMk continuous_const)).congr
    fun x ↦ (hderiv x ⟨τ, hτ⟩).deriv.symm

/-- The classical second velocity derivatives have joint closed-time continuity. -/
theorem IsHkFrozenOutput.continuous_normalized_velocity_second_deriv
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization U T) :
    Continuous (fun p : ℝ × Icc (0 : ℝ) n.duration ↦
      deriv (deriv (fun y ↦
        (dynamicallyRescaledFields n.data ⟨w, U⟩).velocity y p.2)) p.1) := by
  obtain ⟨D, hD, hderiv, _⟩ := h.exists_normalized_velocity_second_derivative n
  exact hD.congr fun p ↦ (hderiv p.1 p.2).deriv.symm

end DeGregorio.Iteration
