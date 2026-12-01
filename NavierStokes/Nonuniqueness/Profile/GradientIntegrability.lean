/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientDecay
public import NavierStokes.Nonuniqueness.Profile.Integrability
public import PDE.Spaces.Sobolev.Calculus.LocalLipschitz
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Finite whole-space gradient energy of the exact candidate

The inverse-square derivative bound gives `Lᵖ` for each finite `p > 3/2`, including finite gradient
energy. The component partial derivatives represent global weak derivatives and inherit these `Lᵖ`
bounds after removal of the single origin exception. No global `L²` membership of the velocity
itself is asserted.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Filter SobolevSpace.GraphSpace
open scoped ENNReal Topology

/-- A derivative majorant `C / (1 + ‖x‖)²` puts the derivative in every finite `Lᵖ` with
`p > 3/2`. -/
theorem memLp_fderiv_of_one_add_norm_sq_bound {U : ℝ^3 → ℝ^3}
    (h : ∃ C ≥ 0, ∀ x : ℝ^3, ‖fderiv ℝ U x‖ ≤ C / (1 + ‖x‖) ^ 2) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) : MemLp (fderiv ℝ U) p volume := by
  obtain ⟨C, hC, hbound⟩ := h
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    (measurable_fderiv ℝ U).aestronglyMeasurable hC (k := 2) (Eventually.of_forall hbound)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)

/-- The component partial derivatives of a locally Lipschitz field are its global weak
derivatives. -/
theorem hasWeakDerivativeOn_component_of_locallyLipschitz {U : ℝ^3 → ℝ^3}
    (hU : LocallyLipschitz U) (i j : Fin 3) :
    SobolevSpace.HasWeakDerivativeOn Set.univ [j] (fun x ↦ U x i)
      (PDE.partialDeriv j (fun x ↦ U x i)) := by
  apply hasWeakDerivativeOn_partialDeriv_of_locallyLipschitz
  exact (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp hU

/-- For a field differentiable off zero, every component partial derivative inherits the
`Lᵖ` class of the totalized derivative. -/
theorem memLp_partialDeriv_component_of_memLp_fderiv {U : ℝ^3 → ℝ^3}
    (hU : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ U x) {p : ℝ≥0∞}
    (hD : MemLp (fderiv ℝ U) p volume) (i j : Fin 3) :
    MemLp (PDE.partialDeriv j (fun x ↦ U x i)) p volume := by
  let L : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (ℝ^3) (EuclideanSpace.single j 1))
  apply MemLp.ae_eq ?_ (hD.continuousLinearMap_comp L)
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hU hx).hasFDerivAt
  change HasFDerivAt (fun y ↦ U y i) _ x at hd
  rw [PDE.partialDeriv, hd.fderiv]
  rfl

/-- The derivative belongs to every finite whole-space `Lᵖ` with `p > 3/2`. -/
theorem CandidateCoefficients.memLp_fderiv_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) : MemLp (fderiv ℝ B.cartesianVelocity) p volume :=
  memLp_fderiv_of_one_add_norm_sq_bound
    (B.exists_one_add_norm_sq_bound_fderiv_cartesianVelocity hscale) hp

/-- In particular, the exact reconstructed candidate has finite whole-space gradient energy. -/
theorem CandidateCoefficients.memLp_two_fderiv_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ B.cartesianVelocity) 2 volume :=
  B.memLp_fderiv_cartesianVelocity hscale (p := 2) (by norm_num)

/-- Scalar partial derivative representatives inherit the whole-space derivative `Lᵖ` bounds. -/
theorem CandidateCoefficients.memLp_partialDeriv_cartesianVelocity_component {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 / 2 < p.toReal) (i j : Fin 3) :
    MemLp (PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i)) p volume :=
  memLp_partialDeriv_component_of_memLp_fderiv B.differentiableAt_cartesianVelocity
    (B.memLp_fderiv_cartesianVelocity hscale hp) i j

end NavierStokes.SpectralProfile
