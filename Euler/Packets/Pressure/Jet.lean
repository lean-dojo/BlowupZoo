/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Sliced.Jets

/-!
# The pressure jet

The pressure enters the PDE only through its first space and angle derivatives. `pressureJet`
keeps the value and the first derivative in `(x, θ)`, and commutes with finite grade sums of
differentiable pressures.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPointJets

open Euler.FiniteGrades Finset

/-- The value and first `(x, θ)` derivative of a scalar pressure. -/
@[expose] def pressureJet (p : Domain → ℝ) (z : Domain) : ScalarJet :=
  (p z, joinDerivative 0 (fderiv ℝ (fun y ↦ p (z.1, y)) z.2))

/-- The spatial part of the pressure jet. -/
theorem pressureJet_space (p : Domain → ℝ) (z : Domain) (v : ℝ^3) :
    (pressureJet p z).2 (spatialInjection v)=fderiv ℝ (fun y ↦ p (z.1, y)) z.2 (v, 0) := by
  simp [pressureJet, joinDerivative, spatialInjection]

/-- The angular part of the pressure jet. -/
theorem pressureJet_angle (p : Domain → ℝ) (z : Domain) :
    (pressureJet p z).2 angleDirection=fderiv ℝ (fun y ↦ p (z.1, y)) z.2 (0, 1) := by
  simp [pressureJet, joinDerivative, angleDirection]

/-- The pressure jet of a grade sum is the sum of the grade jets. -/
theorem pressureJet_fieldSum (M : ℕ) (κ : ℝ) (p : ℕ → Domain → ℝ) (z : Domain)
    (hp : ∀ n ≤ M, DifferentiableAt ℝ (fun y ↦ p n (z.1, y)) z.2) :
    pressureJet (fieldSum M κ p) z=evaluate M κ (fun n ↦ pressureJet (p n) z) := by
  have hspace := HasFDerivAt.fun_sum (u := range (M+1))
    (fun n hn ↦ ((hp n (by have h := mem_range.mp hn; omega)).hasFDerivAt).const_smul (κ^n))
  have hdx : fderiv ℝ (fun y ↦ fieldSum M κ p (z.1, y)) z.2=
      ∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y ↦ p n (z.1, y)) z.2 := hspace.fderiv
  apply Prod.ext
  · change (∑ n ∈ range (M+1), κ^n • p n z)=
      (AddMonoidHom.fst ℝ (Domain →L[ℝ] ℝ)) (∑ n ∈ range (M+1), κ^n • pressureJet (p n) z)
    rw [map_sum]
    rfl
  · change joinDerivative 0 _=
      (AddMonoidHom.snd ℝ (Domain →L[ℝ] ℝ)) (∑ n ∈ range (M+1), κ^n • pressureJet (p n) z)
    rw [hdx, map_sum]
    change joinDerivative 0 (∑ n ∈ range (M+1), κ^n • fderiv ℝ (fun y ↦ p n (z.1, y)) z.2)=
      ∑ n ∈ range (M+1), κ^n • joinDerivative 0 (fderiv ℝ (fun y ↦ p n (z.1, y)) z.2)
    apply ContinuousLinearMap.ext
    intro h
    simp only [joinDerivative_apply, smul_zero, zero_add, _root_.sum_apply, smul_apply]

end Euler.PacketPointJets
