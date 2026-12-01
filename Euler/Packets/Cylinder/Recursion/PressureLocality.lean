/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Gradient.Basic

/-!
# Support and parity of the pressure gradient

The spatial pressure gradient is the Riesz vector of the spatial derivative. It vanishes outside
a closed set where the pressure vanishes, and it is odd when the pressure is even.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the support of the oscillatory coefficients and the parity of the pressures.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace Euler.PacketPointJets
  Euler.PacketProfileRecursion
open scoped Topology ContDiff

/-- The pressure gradient is the Riesz vector of the spatial derivative. -/
theorem pressureGradient_eq_spatialDual (p : ScalarField) (z : Domain) :
    pressureGradient p z = (toDual ℝ ℝ^3).symm
      ((fderiv ℝ (fun y ↦ p (z.1, y)) z.2).comp (inl ℝ ℝ^3 ℝ)) := by
  have h : (pressureJet p z).2.comp spatialInjection =
      (fderiv ℝ (fun y ↦ p (z.1, y)) z.2).comp (inl ℝ ℝ^3 ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [comp_apply, pressureJet_space, inl_apply]
  exact congrArg (toDual ℝ ℝ^3).symm h

/-- The pressure gradient vanishes outside the closed support of the pressure. -/
theorem pressureGradient_zero_outside (p : ScalarField) (t : ℝ)
    (S : Set ℝ^3) (hS : IsClosed S)
    (hp : ∀ x, x ∉ S → ∀ θ, p (t, (x, θ)) = 0) (x : ℝ^3) (hx : x ∉ S) (θ : ℝ) :
    pressureGradient p (t, (x, θ)) = 0 := by
  have hn : {y : LiftTangent | y.1 ∈ Sᶜ} ∈ 𝓝 (x, θ) :=
    (hS.isOpen_compl.preimage continuous_fst).mem_nhds hx
  have he : (fun y : LiftTangent ↦ p (t, y)) =ᶠ[𝓝 (x, θ)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hn] with y hy
    exact hp y.1 hy y.2
  have hd : fderiv ℝ (fun y : LiftTangent ↦ p (t, y)) (x, θ) = 0 := by
    simpa only [fderiv_const_apply] using he.fderiv_eq (𝕜 := ℝ)
  rw [pressureGradient_eq_spatialDual, hd, zero_comp, map_zero]

/-- The gradient of an even pressure is odd, with no smoothness assumption. -/
theorem pressureGradient_odd (p : ScalarField) (t : ℝ)
    (heven : ∀ x θ, p (t, (-x, -θ)) = p (t, (x, θ))) (x : ℝ^3) (θ : ℝ) :
    pressureGradient p (t, (-x, -θ)) = -pressureGradient p (t, (x, θ)) := by
  have heq : (fun y : LiftTangent ↦ p (t, -y)) = (fun y : LiftTangent ↦ p (t, y)) :=
    funext (fun y ↦ heven y.1 y.2)
  have h : fderiv ℝ (fun y : LiftTangent ↦ p (t, y)) (x, θ) =
      -fderiv ℝ (fun y : LiftTangent ↦ p (t, y)) (-(x, θ)) := by
    simpa only [neg_one_smul, heq] using
      (fderiv_comp_smul (𝕜 := ℝ) (f := fun y : LiftTangent ↦ p (t, y))
        (x := (x, θ)) (-1))
  have hneg : fderiv ℝ (fun y : LiftTangent ↦ p (t, y)) (-(x, θ)) =
      -fderiv ℝ (fun y : LiftTangent ↦ p (t, y)) (x, θ) := by
    simpa only [neg_neg] using congrArg Neg.neg h.symm
  rw [pressureGradient_eq_spatialDual, pressureGradient_eq_spatialDual]
  change (toDual ℝ ℝ^3).symm
    ((fderiv ℝ (fun y : LiftTangent ↦ p (t, y)) (-(x, θ))).comp (inl ℝ ℝ^3 ℝ)) = _
  rw [hneg, neg_comp, map_neg]

end Euler.PacketCylinderField
