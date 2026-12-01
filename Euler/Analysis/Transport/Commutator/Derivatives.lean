/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.L2.Metric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Directional derivatives of transport

Directional derivatives along constant vectors, the transport derivative `b · ∇f`, and
their commutator: differentiating `b · ∇f` along `a` gives `b · ∇(∂ₐ f) + (∂ₐ b) · ∇f`, by
the chain rule and the symmetry of second derivatives. On the covering coordinates of the
periodic cylinder, `fieldDerivative` differentiates a field through its local lift.

## Main definitions

* `Euler.TransportDerivatives.directionalDerivative`: `∂ₐ f`.
* `Euler.TransportDerivatives.transport`: `b · ∇f`.
* `Euler.TransportDerivatives.fieldDerivative`: `∂ₐ f` for a field on the lifted cylinder.

## Main results

* `Euler.TransportDerivatives.directional_transport_commutator`: the commutator formula.
* `Euler.TransportDerivatives.localFieldLift_fieldDerivative`: lifting commutes with `∂ₐ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TransportDerivatives

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
open scoped ContDiff ENNReal NNReal Topology

section Euclidean

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Fréchet directional derivative along a constant vector. -/
@[expose] def directionalDerivative (a : V) (f : V → W) (x : V) : W := fderiv ℝ f x a

/-- Differentiation of a field in the direction of a variable transport field. -/
@[expose] def transport (b : V → V) (f : V → W) (x : V) : W := fderiv ℝ f x (b x)

/-- The derivative of a smooth field along a fixed vector is smooth. -/
private theorem directionalDerivative_smooth (a : V) (f : V → W) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (directionalDerivative a f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Differentiating `b·∇f` along `a` gives `b·∇(∂ₐf)` plus the term where the derivative
falls on `b`. -/
theorem directional_transport_commutator (a : V) (b : V → V) (f : V → W)
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) (x : V) :
    directionalDerivative a (transport b f) x =
      transport b (directionalDerivative a f) x +
        fderiv ℝ f x (directionalDerivative a b x) := by
  have hdf := (((hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp)) x).hasFDerivAt
  have hdb := (hb.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
  have hdT := congrArg (fun L : V →L[ℝ] W ↦ L a) (hdf.clm_apply hdb).fderiv
  have hdA := congrArg (fun L : V →L[ℝ] W ↦ L (b x))
    (hdf.clm_apply (hasFDerivAt_const a x)).fderiv
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) a (b x)
  change fderiv ℝ (transport b f) x a = _ at hdT
  change fderiv ℝ (directionalDerivative a f) x (b x) = _ at hdA
  change fderiv ℝ (transport b f) x a =
    fderiv ℝ (directionalDerivative a f) x (b x) + fderiv ℝ f x (fderiv ℝ b x a)
  rw [hdT, hdA]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add]
  rw [hs]
  exact add_comm _ _

end Euclidean

variable (period : ℝ)

section Fields

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Directional differentiation in the cylinder covering coordinates. -/
@[expose] def fieldDerivative (a : LiftTangent) (f : LiftDomain period → W)
    (x : LiftDomain period) : W := fderiv ℝ (localFieldLift period f x) 0 a

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The local lift at a shifted base point is the local lift at the original point,
translated. -/
private theorem localFieldLift_shift (f : LiftDomain period → W) (x : LiftDomain period)
    (h : LiftTangent) :
    localFieldLift period f (x.1 + h.1, x.2 + (h.2 : AddCircle period)) =
      fun u ↦ localFieldLift period f x (h + u) := by
  funext u
  simp [localFieldLift, add_assoc]

/-- The derivative at zero of the lift at a shifted point is the derivative of the original
lift at the shift. -/
theorem fderiv_localFieldLift_shift (f : LiftDomain period → W) (x : LiftDomain period)
    (h : LiftTangent) :
    fderiv ℝ (localFieldLift period f
      (x.1 + h.1, x.2 + (h.2 : AddCircle period))) 0 =
      fderiv ℝ (localFieldLift period f x) h := by
  rw [localFieldLift_shift, fderiv_comp_add_left, add_zero]

/-- Lifting commutes with the derivative along a constant tangent direction. -/
theorem localFieldLift_fieldDerivative (a : LiftTangent)
    (f : LiftDomain period → W) (x : LiftDomain period) :
    localFieldLift period (fieldDerivative period a f) x =
      directionalDerivative a (localFieldLift period f x) := by
  funext h
  exact congrArg (fun L : LiftTangent →L[ℝ] W ↦ L a)
    (fderiv_localFieldLift_shift period f x h)

/-- The derivative of a locally smooth cylinder field along a constant direction is again
locally smooth. -/
theorem fieldDerivative_smooth (a : LiftTangent) (f : LiftDomain period → W)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (fieldDerivative period a f) x) := by
  rw [localFieldLift_fieldDerivative]
  exact directionalDerivative_smooth a _ (hf x)

end Fields

end Euler.TransportDerivatives

end
