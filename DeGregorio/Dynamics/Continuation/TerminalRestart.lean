/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.DeGregorio.Iteration.Picard.Continuation.WeakTerminalRestart
public import DeGregorio.Dynamics.LocalTrajectory.Sobolev

/-!
# Normalized restart of the constructed finite terminal state

The weak terminal restart and the local endpoint normalization compose
without a new analytic hypothesis. Both
the incoming and outgoing fields use equal rates and the fixed boundary ten.
This constructs the outgoing slab and matching traces; joining it to a closed
extension of the incoming slab is a separate step.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio

/-- Uniform H¹ control constructs a normalized outgoing trajectory,
with a bounded H² graph and all initial spatial traces matching the finite
terminal traces. The outgoing solution and normalization are constructed. -/
theorem IsClassicalRescaledSolutionOn.exists_normalized_terminal_restart_of_local_h2_h1
    {fields : Fields} {ρ : ℝ → ℝ} {a t₀ T M : ℝ}
    (hsol : IsClassicalRescaledSolutionOn 1 fields ρ ρ (Ioo a T))
    (ht₀ : t₀ ∈ Ioo a T)
    {F : ℝ → DerivLp 1 2 univ}
    (hlocal : ∀ c d : ℝ, Icc c d ⊆ Ioo a T →
      ∃ B : NNReal, ∀ t ∈ Icc c d, F t ∈ supportedHkBaseBall 1 2 univ
        (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-10) 10) B)
    (hrep : ∀ t ∈ Ioo a T,
      (oneDimensionalPushforwardL2 (F t) : ℝ → ℝ) =ᵐ[volume]
        (fun x ↦ fields.vorticity x t))
    (hzero : ∀ t ∈ Ioo a T, fields.velocity 0 t = 0)
    (hnormalized : ∀ t ∈ Ioo a T, ρ t = -fields.velocity 10 t / 10)
    (hH1 : ∀ t ∈ Ioo a T,
      lpNorm (fun x ↦ fields.vorticity x t) 2 volume +
        lpNorm (deriv (fun x ↦ fields.vorticity x t)) 2 volume ≤ M)
    (hodd : ∀ t ∈ Ioo a T, Function.Odd (fun x ↦ fields.vorticity x t)) :
    ∃ (v : ℝ → ℝ) (next : Fields) (σ : ℝ → ℝ) (S : ℝ),
      IsNormalizedLocalTrajectory v next σ S ∧
      Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
        deriv (fun x ↦ next.vorticity x p.2) p.1) ∧
      Continuous (fun p : ℝ × Icc (0 : ℝ) S ↦
        deriv (fun x ↦ next.velocity x p.2) p.1) ∧
      (∀ t ∈ Icc 0 S, Differentiable ℝ (fun x ↦ next.velocity x t)) ∧
      (∃ (B : ℝ) (V : Icc (0 : ℝ) S → W^{2,2}(ℝ^1)),
        0 ≤ B ∧ (∀ τ, ‖V τ‖ ≤ B) ∧
        ∀ τ, (oneDimensionalPushforwardL2 (wkpBaseCoordinateCLM (V τ)) : ℝ → ℝ)
          =ᵐ[volume] fun x ↦ next.vorticity x τ) ∧
      (∀ A : Set ℝ, IsCompact A →
        TendstoUniformlyOn (fun t x ↦ fields.vorticity x t)
          (fun x ↦ next.vorticity x 0) (𝓝[<] T) A ∧
        TendstoUniformlyOn (fun t ↦ deriv (fun x ↦ fields.vorticity x t))
          (deriv (fun x ↦ next.vorticity x 0)) (𝓝[<] T) A ∧
        TendstoUniformlyOn (fun t ↦ deriv (fun x ↦ fields.velocity x t))
          (deriv (fun x ↦ next.velocity x 0)) (𝓝[<] T) A ∧
        TendstoUniformlyOn (fun t x ↦ fields.velocity x t)
          (fun x ↦ next.velocity x 0) (𝓝[<] T) A) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 (σ 0)) := by
  obtain ⟨U, v, S, hS, D, G, d, z, _, hvodd, hvs, _, hG, _, _, htraces, hρ⟩ :=
    hsol.exists_terminal_picard_restart_of_local_h2_h1 ht₀ (by norm_num : (0 : ℝ) < 10)
      hlocal hrep hzero hnormalized hH1 hodd
  obtain ⟨n, hn⟩ := hG.exists_normalized_local_trajectory hS hvodd
    (subset_closure.trans hvs)
  let next := dynamicallyRescaledFields n.data ⟨z, Iteration.hkCurveHilbertVelocity hS.le G⟩
  have hω : (fun x ↦ next.vorticity x 0) = fun x ↦ z x 0 :=
    funext fun x ↦ (hn.initial x).trans (hG.initial x).symm
  have hu : (fun x ↦ next.velocity x 0) =
      fun x ↦ Iteration.hkCurveHilbertVelocity hS.le G x 0 := by
    rw [hG.velocity_eq_hilbertPVVelocity_on_Icc (left_mem_Icc.mpr hS.le),
      show (fun x ↦ z x 0) = v from funext hG.initial]
    exact funext hn.initial_velocity
  have hux : deriv (fun x ↦ next.velocity x 0) = fun x ↦ d x 0 := by
    funext x
    have hd := (hG.normalized_hasDerivAt_velocity n
      (left_mem_Icc.mpr n.duration_pos.le) x).deriv
    simpa only [n.amplitude_eq, n.scale_zero, inv_one, n.time_zero, one_mul] using hd
  refine ⟨v, next, n.data.spatialRate, n.duration, hn,
    hG.continuous_normalized_spatial_deriv n,
    hG.continuous_normalized_velocity_deriv n,
    (fun _ ht x ↦ (hG.normalized_hasDerivAt_velocity n ht x).differentiableAt),
    hG.exists_normalized_h2_graph n, ?_, ?_⟩
  · intro A hA
    rw [hux, hω, hu]
    exact htraces A hA
  · rw [hn.endpoint 0 (left_mem_Icc.mpr n.duration_pos.le), congrFun hu 10]
    exact hρ

end DeGregorio
