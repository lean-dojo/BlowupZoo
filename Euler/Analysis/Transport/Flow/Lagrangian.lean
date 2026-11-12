/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import PDE.Analysis.Calculus.Composition

/-!
# Euler perturbations along particle paths

The momentum residual `∂ₜu + (u·∇)u + ∇p` of a perturbed field `u + w`, written along a
trajectory of the parent velocity `u`. When the parent solves Euler, only the material derivative
of `w`, the stretching and self-transport terms and the pressure perturbation remain. Under a
diffeomorphic change of variables, gradients transform by the adjoint of the inverse Jacobian.

## Main definitions

* `Euler.Lagrangian.momentumResidual`: `∂ₜu + (u · ∇)u + ∇p`.

## Main results

* `Euler.Lagrangian.momentum_perturbation`: the residual of `u + w`, `p + q`, expanded.
* `Euler.Lagrangian.euler_perturbation_along_flow`: the same along a parent trajectory.
* `Euler.Lagrangian.gradient_pullback`, `Euler.Lagrangian.gradient_pullback_inverse`: gradients
  under a change of variables.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.Lagrangian

open InnerProductSpace
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The unforced Euler momentum residual `∂ₜu + (u · ∇)u + ∇p`, computed from the space-time
derivative of `u` and the gradient of `p` in space. -/
@[expose] def momentumResidual (u : ℝ × E → E) (p : ℝ × E → ℝ) (z : ℝ × E) : E :=
  fderiv ℝ u z (1, u z) + ∇ (fun x ↦ p (z.1, x)) z.2

/-- The gradient of a sum of two differentiable scalar functions is the sum of the
gradients. -/
theorem gradient_add (f g : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y + g y) x = ∇ f x + ∇ g x := by
  have hs : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [gradient, hs.fderiv, map_add]

/-- Expansion of the momentum residual of a perturbed solution `u + w`, `p + q` into the
parent residual and the perturbation terms. -/
private theorem momentum_perturbation (u w : ℝ × E → E) (p q : ℝ × E → ℝ)
    (z : ℝ × E) (Du Dw : (ℝ × E) →L[ℝ] E)
    (hu : HasFDerivAt u Du z) (hw : HasFDerivAt w Dw z)
    (hp : DifferentiableAt ℝ (fun x ↦ p (z.1, x)) z.2)
    (hq : DifferentiableAt ℝ (fun x ↦ q (z.1, x)) z.2) :
    momentumResidual (fun y ↦ u y + w y) (fun y ↦ p y + q y) z =
      momentumResidual u p z + Dw (1, u z) + Du (0, w z) + Dw (0, w z) +
        ∇ (fun x ↦ q (z.1, x)) z.2 := by
  have hsplit : ((1 : ℝ), u z + w z) = (1, u z) + (0, w z) := by simp
  have hs : HasFDerivAt (fun y ↦ u y + w y) (Du + Dw) z := hu.add hw
  simp only [momentumResidual, hs.fderiv, hu.fderiv,
    add_apply, hsplit, map_add,
    gradient_add _ _ _ hp hq]
  abel

/-- Along a trajectory of a parent solution, the residual of `u + w` is the material
derivative of `w` plus the stretching, self-transport and pressure terms. -/
theorem euler_perturbation_along_flow (u w : ℝ × E → E)
    (p q : ℝ × E → ℝ) (X : ℝ → E) (t : ℝ)
    (Du Dw : (ℝ × E) →L[ℝ] E) (V : E)
    (hX : HasDerivAt X (u (t, X t)) t)
    (hu : HasFDerivAt u Du (t, X t)) (hw : HasFDerivAt w Dw (t, X t))
    (hW : HasDerivAt (fun s ↦ w (s, X s)) V t)
    (hp : DifferentiableAt ℝ (fun x ↦ p (t, x)) (X t))
    (hq : DifferentiableAt ℝ (fun x ↦ q (t, x)) (X t))
    (hparent : momentumResidual u p (t, X t) = 0) :
    momentumResidual (fun y ↦ u y + w y) (fun y ↦ p y + q y) (t, X t) =
      V + Du (0, w (t, X t)) + Dw (0, w (t, X t)) +
        ∇ (fun x ↦ q (t, x)) (X t) := by
  have hV := hW.unique (PDE.Analysis.HasFDerivAt.hasDerivAt_trajectory hw hX)
  rw [momentum_perturbation u w p q (t, X t) Du Dw hu hw hp hq, hparent,
    zero_add, ← hV]

omit [CompleteSpace E] in
/-- The derivative of `f` at `X x` is recovered from the derivative of `f ∘ X` by composing
with the inverse Jacobian. -/
theorem derivative_pullback_inverse (f X : E → E) (F : E ≃L[ℝ] E) (x : E)
    (hX : HasFDerivAt X F.toContinuousLinearMap x)
    (hf : DifferentiableAt ℝ f (X x)) :
    fderiv ℝ f (X x) = (fderiv ℝ (f ∘ X) x).comp F.symm.toContinuousLinearMap := by
  rw [(hf.hasFDerivAt.comp x hX).fderiv]
  ext v
  simp

/-- The gradient of a pullback is the adjoint Jacobian applied to the gradient. -/
theorem gradient_pullback (f : E → ℝ) (X : E → E) (F : E →L[ℝ] E) (x : E)
    (hX : HasFDerivAt X F x) (hf : DifferentiableAt ℝ f (X x)) :
    ∇ (f ∘ X) x = F.adjoint (∇ f (X x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    (hf.hasFDerivAt.comp x hX).fderiv]
  rfl

/-- The gradient at `X x` is the inverse adjoint Jacobian applied to the gradient of the
pullback. -/
theorem gradient_pullback_inverse (f : E → ℝ) (X : E → E) (F : E ≃L[ℝ] E) (x : E)
    (hX : HasFDerivAt X F.toContinuousLinearMap x)
    (hf : DifferentiableAt ℝ f (X x)) :
    ∇ f (X x) = F.symm.toContinuousLinearMap.adjoint (∇ (f ∘ X) x) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, gradient_pullback f X _ x hX hf,
    ContinuousLinearMap.adjoint_inner_left]
  simp

end Euler.Lagrangian

end
