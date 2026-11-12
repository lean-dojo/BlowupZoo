/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Transport.Flow.Lagrangian
public import Euler.Packets.Graph.Hessian
public import Euler.Packets.Residual.Cancellation
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The finite pressure covector

On the graph `θ = k ⟨m, x⟩` the physical gradient of a lifted pressure `p` is the covector
`∇ₓ p + k ∂θ p m`. For the truncated expansion of §3.5 the covector is a finite sum over grades,
where the angle derivative of the high pressure of grade `i` enters one grade earlier. The
physical gradient through a particle map `Y` is the adjoint of `DY` applied to this covector.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPressure

open Set Finset InnerProductSpace ContinuousLinearMap Euler.PacketPointJets
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.FiniteGrades Euler.PacketGraphHessian
  Euler.GraphPullback
open scoped ContDiff Gradient

/-- The angular pressure force `∂θ p · m`. -/
@[expose] def angularPressure (m : ℝ^3) (p : ScalarField) : VectorField :=
  fun z ↦ (pressureJet p z).2 angleDirection • m

/-- The lifted pressure covector `∇ₓ p + k ∂θ p m`. -/
@[expose] def covector (k : ℝ) (m : ℝ^3) (p : ScalarField) : VectorField :=
  pressureGradient p + k • angularPressure m p

/-- The grades of the pressure covector of a truncated profile family. -/
@[expose] def covectorGrades (N : ℕ) (m : ℝ^3) (a : ℕ → Profile) : ℕ → VectorField :=
  assemble N (fun i ↦ pressureGradient (a i).meanPressure+angularPressure m (a i).highPressure)
    (fun i ↦ pressureGradient (a i).highPressure)

/-- The spatial gradient of a scalar jet. -/
private def gradientLinear : ScalarJet →ₗ[ℝ] ℝ^3 where
  toFun J := (toDual ℝ ℝ^3).symm (J.2.comp spatialInjection)
  map_add' J K := by simp [add_comp]
  map_smul' c J := by simp [smul_comp]

/-- The sum of an assembled family splits into the base sum and `κ` times the corrector sum. -/
private theorem fieldSum_assemble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (κ : ℝ) (u c : ℕ → Domain → E) (z : Domain) :
    fieldSum (N+1) κ (assemble N u c) z=fieldSum N κ u z+κ • fieldSum N κ c z := by
  have h := congrArg (fun f : Domain → E ↦ f z) (evaluate_assemble N κ u c)
  simpa only [fieldSum, evaluate, Finset.sum_apply, Pi.smul_apply, Pi.add_apply] using h

/-- The pressure jet of a truncated pressure sum is the sum of the grade jets. -/
private theorem pressureJet_finite (N : ℕ) (κ : ℝ) (a : ℕ → Profile) (z : Domain)
    (hm : ∀ i ≤ N, DifferentiableAt ℝ (fun y ↦ (a i).meanPressure (z.1, y)) z.2)
    (hh : ∀ i ≤ N, DifferentiableAt ℝ (fun y ↦ (a i).highPressure (z.1, y)) z.2) :
    pressureJet (fieldSum (N+1) κ (assembledPressure N a)) z =
      evaluate N κ (fun i ↦ pressureJet (a i).meanPressure z)+
        κ • evaluate N κ (fun i ↦ pressureJet (a i).highPressure z) := by
  have hdiff : ∀ i ≤ N+1,
      DifferentiableAt ℝ (fun y ↦ assembledPressure N a i (z.1, y)) z.2 :=
    fun i _ ↦ spatialDifferentiable_assemble N i _ _ z hm hh
  rw [pressureJet_fieldSum (N+1) κ (assembledPressure N a) z hdiff]
  have he : (fun i ↦ pressureJet (assembledPressure N a i) z) =
      assemble N (fun i ↦ pressureJet (a i).meanPressure z)
        (fun i ↦ pressureJet (a i).highPressure z) :=
    funext (fun i ↦ pressureJet_assemble N i _ _ z hm hh)
  rw [he, evaluate_assemble]

/-- The covector of a truncated pressure is the finite sum of the covector grades. -/
theorem covector_finite (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0) (m : ℝ^3)
    (a : ℕ → Profile) (z : Domain)
    (hm : ∀ i ≤ N, DifferentiableAt ℝ (fun y ↦ (a i).meanPressure (z.1, y)) z.2)
    (hh : ∀ i ≤ N, DifferentiableAt ℝ (fun y ↦ (a i).highPressure (z.1, y)) z.2)
    (hangle : ∀ i ≤ N, (pressureJet (a i).meanPressure z).2 angleDirection = 0) :
    covector κ⁻¹ m (fieldSum (N+1) κ (assembledPressure N a)) z =
      fieldSum (N+1) κ (covectorGrades N m a) z := by
  have hz : fastPressure m (evaluate N κ (fun i ↦ pressureJet (a i).meanPressure z))=0 := by
    rw [map_evaluate]
    unfold evaluate
    apply sum_eq_zero
    intro i hi
    simp only [fastPressure, LinearMap.coe_mk, AddHom.coe_mk, hangle i
      (by have := mem_range.mp hi; omega), zero_smul, smul_zero]
  change gradientLinear (pressureJet (fieldSum (N+1) κ (assembledPressure N a)) z)+
    κ⁻¹ • fastPressure m (pressureJet (fieldSum (N+1) κ (assembledPressure N a)) z)=_
  rw [pressureJet_finite N κ a z hm hh, map_add, map_smul, map_add, map_smul, hz, zero_add,
    smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rw [covectorGrades, fieldSum_assemble]
  simp only [map_evaluate, fieldSum, evaluate_add, Pi.add_apply]
  change evaluate N κ (fun i ↦ pressureGradient (a i).meanPressure z)+
      κ • evaluate N κ (fun i ↦ pressureGradient (a i).highPressure z)+
      evaluate N κ (fun i ↦ angularPressure m (a i).highPressure z)=
    (evaluate N κ (fun i ↦ pressureGradient (a i).meanPressure z)+
      evaluate N κ (fun i ↦ angularPressure m (a i).highPressure z))+
      κ • evaluate N κ (fun i ↦ pressureGradient (a i).highPressure z)
  abel

/-- The gradient on the graph `θ = k ⟨m, x⟩` is the pressure covector. -/
private theorem gradient_graph_covector (k : ℝ) (m : ℝ^3) (p : ScalarField) (t : ℝ) (x : ℝ^3)
    (hp : DifferentiableAt ℝ (fun z ↦ p (t, z)) (graphMap k m x)) :
    ∇ (fun y ↦ p (t, (y, k*⟪m, y⟫_ℝ))) x = covector k m p (t, (x, k*⟪m, x⟫_ℝ)) := by
  have h := gradient_graph k m x hp
  simpa only [covector, angularPressure, Pi.add_apply, Pi.smul_apply,
    pressureGradient_eq_spatialDual, pressureJet_angle, smul_smul, spatialGradient,
        angularDerivative,
    graphMap_apply] using h

/-- The physical gradient through `Y` is `(DY)ᵀ` applied to the pressure covector. -/
theorem gradient_physical_covector (k : ℝ) (m : ℝ^3) (p : ScalarField) (t : ℝ)
    (Y : ℝ^3 → ℝ^3) (J : ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3)
    (hY : HasFDerivAt Y J x)
    (hp : DifferentiableAt ℝ (fun z ↦ p (t, z)) (graphMap k m (Y x))) :
    ∇ (fun y ↦ p (t, (Y y, k*⟪m, Y y⟫_ℝ))) x =
      J.adjoint (covector k m p (t, (Y x, k*⟪m, Y x⟫_ℝ))) := by
  have hg : DifferentiableAt ℝ (fun y ↦ p (t, (y, k*⟪m, y⟫_ℝ))) (Y x) :=
    hp.comp (Y x) (graphMap k m).differentiableAt
  have h := Euler.Lagrangian.gradient_pullback (fun y ↦ p (t, (y, k*⟪m, y⟫_ℝ))) Y J x hY hg
  rw [gradient_graph_covector k m p t (Y x) hp] at h
  exact h

end Euler.PacketPressure
