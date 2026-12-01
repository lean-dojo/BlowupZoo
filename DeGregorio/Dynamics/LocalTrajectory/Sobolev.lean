/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Traces
public import PDE.Spaces.Sobolev.GraphSpace.RealLine.Pullback.SecondOrder

/-!
# H² graphs after endpoint normalization

The weak H² pullback theorem applies to the positive scalar change of
coordinates. Multiplication by the amplitude then gives a graph of the
normalized vorticity. Compactness of the closed time interval bounds the
explicit scale-dependent norm factor.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open scoped Topology Sobolev
open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

/-- The normalized Picard output has weak H² representatives uniformly
bounded on its closed local interval. The graph is built from the physical
Picard graph and the constructed normalization, rather than postulated. -/
theorem IsHkFrozenOutput.exists_normalized_h2_graph
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w)
    (n : LocalEndpointNormalization (hkCurveHilbertVelocity hT F) T) :
    ∃ (K : ℝ) (V : Icc (0 : ℝ) n.duration → W^{2,2}(ℝ^1)),
      0 ≤ K ∧ (∀ τ, ‖V τ‖ ≤ K) ∧
      ∀ τ, (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (V τ)) : ℝ → ℝ)
        =ᵐ[volume] fun x ↦ (dynamicallyRescaledFields n.data
          ⟨w, hkCurveHilbertVelocity hT F⟩).vorticity x τ := by
  have hgraphs (τ : Icc (0 : ℝ) n.duration) :=
    (F ⟨n.data.physicalTime τ, n.time_mem τ.property⟩).property.1
  choose W hWnorm hWbase using hgraphs
  have hrep (τ : Icc (0 : ℝ) n.duration) :
      (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (W τ)) : ℝ → ℝ)
        =ᵐ[volume] fun x ↦ w x (n.data.physicalTime τ) := by
    rw [hWbase τ]
    exact h.representative ⟨n.data.physicalTime τ, n.time_mem τ.property⟩
  have hex (τ : Icc (0 : ℝ) n.duration) :=
    exists_h2_scaled_representative (W τ)
      (h.contDiff_vorticity_on_Icc (n.time_mem τ.property)).continuous (hrep τ)
      (n.data.vorticityScale τ) (n.scale_pos τ τ.property)
  choose V hVrep hVnorm using hex
  let C : Icc (0 : ℝ) n.duration → ℝ := fun τ ↦
    |n.data.vorticityScale τ| * (succOrderAssemblyNormBound 1 1 *
      (Real.sqrt (n.data.spatialScale τ)⁻¹ *
        (1 + 2 * (n.data.spatialScale τ + n.data.spatialScale τ * n.data.spatialScale τ)) *
          B))
  have hC : Continuous C :=
    n.continuous_vorticityScale.abs.mul (continuous_const.mul
      (((n.continuous_spatialScale.inv₀
        (fun τ ↦ (n.scale_pos τ τ.property).ne')).sqrt.mul
          (continuous_const.add (continuous_const.mul
            (n.continuous_spatialScale.add
              (n.continuous_spatialScale.mul n.continuous_spatialScale))))).mul
                continuous_const))
  have hCV (τ : Icc (0 : ℝ) n.duration) : ‖V τ‖ ≤ C τ := by
    apply (hVnorm τ).trans
    dsimp only [C]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ succOrderAssemblyNormBound_nonneg
    apply mul_le_mul_of_nonneg_left (hWnorm τ)
    have hL := n.scale_pos τ τ.property
    positivity
  have hne : (univ : Set (Icc (0 : ℝ) n.duration)).Nonempty :=
    ⟨⟨0, left_mem_Icc.mpr n.duration_pos.le⟩, mem_univ _⟩
  obtain ⟨τ, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hC.continuousOn
  exact ⟨C τ, V, (norm_nonneg _).trans (hCV τ),
    fun s ↦ (hCV s).trans (hmax (mem_univ s)), hVrep⟩

end DeGregorio.Iteration
