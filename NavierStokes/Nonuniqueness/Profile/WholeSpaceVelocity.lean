/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.WholeSpaceSobolev
public import PDE.Fluid.NavierStokes.Stationary.Representative

/-!
# Reconstructed fields as divergence-free elements of the whole-space velocity space

A locally Lipschitz field, differentiable off the origin with zero classical divergence there,
with finite energy and finite gradient energy, is the representative of an element `w` of
`H¹(ℝ³)³`, the space `PiLp 2 (fun _ ↦ H¹(ℝ³))` of whole-space velocity corrections, with zero
weak divergence `Stationary.divergenceCLM w = 0`. The gradient coordinates of `w` are the
classical partial derivatives almost everywhere, so the norm and the pairings of such elements
are integrals of the classical field and its partial derivatives.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

/-- A locally Lipschitz field, differentiable and divergence free off the origin, with finite
energy and gradient energy, is the representative of a divergence-free element of the
whole-space velocity space whose gradient coordinates are its classical partial derivatives. -/
theorem exists_solenoidal_velocityH1_of_locallyLipschitz {U : ℝ^3 → ℝ^3}
    (hlip : LocallyLipschitz U) (hdiff : ∀ {x : ℝ^3}, x ≠ 0 → DifferentiableAt ℝ U x)
    (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence U x = 0) (hU : MemLp U 2 volume)
    (hD : MemLp (fderiv ℝ U) 2 volume) :
    ∃ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.divergenceCLM w = 0 ∧
      Stationary.representative w =ᵐ[volume] U ∧
      ∀ i j, (Stationary.gradientCLM w i j : ℝ^3 → ℝ) =ᵐ[volume]
        PDE.partialDeriv j (fun x ↦ U x i) := by
  obtain ⟨V, hbase, hderiv, hneg⟩ :=
    exists_solenoidal_wholeSpace_H1_of_locallyLipschitz hlip hdiff hdiv hU hD
  refine ⟨WithLp.toLp 2 V, ?_, ?_, fun i j ↦ ?_⟩
  · rw [Stationary.divergenceCLM_apply]
    have h := congrArg Neg.neg hneg
    simp only [negativeDivergence, neg_neg, neg_zero] at h
    exact h
  · have hall : ∀ᵐ x ∂volume, ∀ i, baseRepresentative (V i) x = U x i := by
      rw [ae_all_iff]
      intro i
      have h := hbase i
      simp only [domainMeasure, Measure.restrict_univ] at h
      exact h
    filter_upwards [hall] with x hx
    ext i
    simp only [Stationary.representative_apply, Stationary.massCLM_apply]
    exact hx i
  · have h := hderiv i j
    simp only [domainMeasure, Measure.restrict_univ] at h
    exact h

end NavierStokes.SpectralProfile
