/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Data.Constraints

/-!
# Mean inverse jets for the packet recursion

The packet recursion reads fields through their jets in time, space and angle. For the mean provider
outputs, the time component of the velocity jet is `B_t`, the pressure jet has no angle component,
and the slow pressure of the pressure jet is `F⁻ᵀ ∇q̄`.

## Main results

* `jet_equation`: the pointwise mean equation in jet form.
* `meanSolve_jet_equation`: the mean solver satisfies the jet equation on admissible inputs.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 8 and 9.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set InnerProductSpace ContinuousLinearMap Euler.MeanScalarPressure Euler.PacketPointJets
  Euler.PacketProfileRecursion
open scoped ContDiff Gradient

/-- The pressure jet is the ordinary spatial derivative at fixed time and angle. -/
theorem pressureJet_spatial_derivative (p : ScalarField) (t : ℝ) (x : ℝ^3) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : ℝ^3 × ℝ ↦ p (t,y)) (x,θ)) :
    (pressureJet p (t,(x,θ))).2.comp spatialInjection =
      fderiv ℝ (fun y : ℝ^3 ↦ p (t,(y,θ))) x := by
  have hi : HasFDerivAt (fun y : ℝ^3 ↦ (y,θ))
      ((ContinuousLinearMap.id ℝ ℝ^3).prod (0 : ℝ^3 →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const θ x)
  have hd := hp.hasFDerivAt.comp x hi
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, pressureJet_space]
  have he := congrArg (fun A : ℝ^3 →L[ℝ] ℝ ↦ A v) hd.fderiv
  simpa only [Function.comp_def, comp_apply, ContinuousLinearMap.prod_apply, id_apply,
    zero_apply] using he.symm

/-- The slow pressure read from the pressure jet is `F⁻ᵀ` applied to the spatial gradient. -/
private theorem slowPressure_pressureJet (FInv : ℝ^3 →L[ℝ] ℝ^3)
    (p : ScalarField) (t : ℝ) (x : ℝ^3) (θ : ℝ)
    (hp : DifferentiableAt ℝ (fun y : ℝ^3 × ℝ ↦ p (t,y)) (x,θ)) :
    slowPressure FInv (pressureJet p (t,(x,θ))) =
      FInv.adjoint (∇ (fun y ↦ p (t,(y,θ))) x) := by
  change FInv.adjoint ((toDual ℝ ℝ^3).symm ((pressureJet p (t,(x,θ))).2.comp spatialInjection)) =
      _
  rw [pressureJet_spatial_derivative p t x θ hp]
  rfl

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The time component of the velocity jet is the time derivative `B_t`. -/
private theorem slicedJet_time (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ))).2 timeDirection =
      G.vectorDerivative (t,(x,θ)) :=
  slicedJet_time_eq _ _ _ _ ((uniqueDiffOn_Icc D.T_pos) _ t.property)
    (G.vector_hasDerivWithinAt t x θ)

/-- The mean equation in jet form, as the grade recursion reads it. -/
theorem jet_equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ)))+
      slowPressure (D.inverseFrame (t,(x,θ))) (pressureJet G.scalar (t,(x,θ))) =
        raw (t,(x,θ)) := by
  change (slicedJet (Icc (0 : ℝ) D.T) G.vector (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (G.vector (t,(x,θ)))+_ = _
  rw [G.slicedJet_time, slowPressure_pressureJet _ G.scalar t x θ
    ((G.scalar_spatial_smooth t).differentiable (by simp) (x,θ))]
  exact G.equation t x θ

/-- The pressure jet has zero angle component. -/
theorem scalar_angle_jet (t : ℝ) (x : ℝ^3) (θ : ℝ) :
    (pressureJet G.scalar (t,(x,θ))).2 angleDirection = 0 := by
  rw [pressureJet_angle]
  have hs := (pressureScalar_spec D.T D.T_pos.le D.F D.F₁ D.opInv G.solution
    D.frameLower D.frameLower_pos D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t)).1
  have hfst : HasFDerivAt (Prod.fst : ℝ^3 × ℝ → ℝ^3)
      (ContinuousLinearMap.fst ℝ ℝ^3 ℝ) (x,θ) := hasFDerivAt_fst
  have hd := (hs.differentiable (by simp) x).hasFDerivAt.comp (x,θ) hfst
  change (fderiv ℝ (fun y : ℝ^3 × ℝ ↦
    pressureScalar D.T D.T_pos.le D.F D.F₁ D.opInv G.solution D.frameLower D.frameLower_pos
      D.frame_lower G.path G.pressureForcePath_orbit (D.clamp t) y.1) (x,θ)) (0,1) = 0
  have he := congrArg (fun A : (ℝ^3 × ℝ) →L[ℝ] ℝ ↦ A (0,1)) hd.fderiv
  simpa only [Function.comp_def, comp_apply, ContinuousLinearMap.coe_fst', map_zero] using he

end Forcing

/-- The mean solver satisfies the jet form of the mean equation on admissible forcing. -/
theorem meanSolve_jet_equation (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw))
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ))) (slicedJet (Icc (0 : ℝ) D.T) (meanSolve D raw).1 (t,(x,θ)))+
      slowPressure (D.inverseFrame (t,(x,θ))) (pressureJet (meanSolve D raw).2 (t,(x,θ))) =
        raw (t,(x,θ)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).jet_equation t x θ

end Euler.MeanPacketProvider
