/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Packets.Symmetry.Reflection

/-!
# Parity of the mean provider

For even source data and an odd forcing, the mean provider returns an odd velocity and an even
normalized pressure under `(x, θ) ↦ (-x, -θ)`. The pressure force representative is odd, and the
pressure normalization at the origin makes the scalar even.

## Main results

* `meanSolve_odd`: the mean solver velocity is odd.
* `meanSolve_even`: the mean solver pressure is even.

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

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanCoefficients Euler.MeanVariationalInverse Euler.MeanScalarPressure
  Euler.MeanSmoothRepresentative Euler.MeanTimeContinuousTranslation Euler.CanonicalGraphPotential
  Euler.VolterraConvolution Euler.PacketProfileRecursion
open scoped ContDiff

/-- Oddness of an L² class transfers to its unique smooth representative. -/
private theorem representative_odd_of_reflection (u : L2) (hs : SmoothOrbit u)
    (hu : reflection u = -u) (x : ℝ^3) : representative u hs (-x) = -representative u hs x := by
  have hae : (fun y ↦ representative u hs (-y)) =ᵐ[volume] (fun y ↦ -representative u hs y) := by
    filter_upwards [reflection_ae u, Lp.coeFn_neg u,
      measurePreserving_reflection.quasiMeasurePreserving.ae (representative_ae u hs),
      representative_ae u hs] with y h₁ h₂ h₃ h₄
    have he := congrArg (fun z : L2 ↦ z y) hu
    rw [h₁, h₂] at he
    simpa only [Pi.neg_apply, h₃, h₄] using he
  exact congrFun (Measure.eq_of_ae_eq hae
    ((representative_smooth u hs).continuous.comp continuous_neg)
    (representative_smooth u hs).continuous.neg) x

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)
  (hD : EvenData D)
  (hodd : ∀ (t : Icc (0 : ℝ) D.T) x, raw (t, (-x, 0)) = -raw (t, (x, 0)))

include hD hodd in
/-- The velocity path is odd under reflection. -/
private theorem velocityPath_reflection (t : Icc (0 : ℝ) D.T) :
    reflection (G.velocityPath t) = -(G.velocityPath t) := by
  have hv := congrArg (fun v : solenoidalSpace ↦ (v : L2))
    (G.coordinate_velocity_reflection hodd hD t)
  change reflection (G.solution.velocity t : L2) = -(G.solution.velocity t : L2) at hv
  have he : G.velocityPath t = D.opF t (G.solution.velocity t : L2) := by
    simpa only [StrongMeanEvolution.physicalPath, extendPath, projIcc_of_mem D.T_pos.le t.property]
      using G.solution.continuousVelocity_eq_physicalPath D.T_pos D.opF_time t
  rw [he]
  exact (multiplier_reflection_of_even (D.F.field t) (hD.frame t)
    (G.solution.velocity t : L2)).symm.trans
    ((congrArg (multiplier (D.F.field t)) hv).trans
      ((multiplier (D.F.field t)).map_neg (G.solution.velocity t : L2)))

include hD hodd in
/-- The provider velocity is odd at every time, including outside `[0, T]`. -/
theorem vector_odd (t : ℝ) (x : ℝ^3) (θ : ℝ) :
    G.vector (t,(-x,θ)) = -G.vector (t,(x,θ)) :=
  representative_odd_of_reflection (G.velocityPath (D.clamp t))
    (pathTranslation_evaluation_contDiff D.T G.velocityPath G.velocityPath_orbit (D.clamp t))
    (G.velocityPath_reflection hD hodd (D.clamp t)) x

include hD hodd in
/-- The time derivative of the provider velocity is odd on `[0, T]`. -/
private theorem vectorDerivative_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.vectorDerivative (t,(-x,θ)) = -G.vectorDerivative (t,(x,θ)) := by
  have h₁ := G.vector_hasDerivWithinAt t (-x) θ
  have h₂ := (G.vector_hasDerivWithinAt t x θ).neg
  have he : (fun r ↦ G.vector (r,(-x,θ))) = fun r ↦ -G.vector (r,(x,θ)) :=
    funext (fun r ↦ G.vector_odd hD hodd r x θ)
  rw [he] at h₁
  have hs := (uniqueDiffOn_Icc D.T_pos) (t : ℝ) t.property
  exact (h₁.derivWithin hs).symm.trans (h₂.derivWithin hs)

/-- The pressure force representative equals `f - B_t - M B` pointwise. -/
private theorem pressureRepresentative_equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    G.vectorDerivative (t,(x,θ))+D.M.field t x (G.vector (t,(x,θ)))+
      pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t x = raw (t,(x,θ)) := by
  have he := pathRepresentative_equation D.T G.velocityPath G.derivativePath G.pressureForcePath
    G.path
    G.velocityPath_orbit G.derivativePath_orbit G.pressureForcePath_orbit G.path_orbit D.M.field
    (G.solution.pressurePath_equation D.frameLower D.frameLower_pos D.frame_lower G.path
      D.T_pos D.opF_time D.opM D.opF₁_eq) t x
  rw [G.forcingRepresentative_eq t x θ] at he
  simpa only [vectorDerivative, vector, Data.clamp_coe] using he

include hD hodd in
/-- The pressure force representative is odd. -/
private theorem pressureRepresentative_odd (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t (-x) =
      -pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t x := by
  have hp := G.pressureRepresentative_equation t x 0
  have hn := G.pressureRepresentative_equation t (-x) 0
  rw [G.vectorDerivative_odd hD hodd, G.vector_odd hD hodd, hD.strain t x, map_neg, hodd t x] at hn
  have hn' : -(G.vectorDerivative (t,(x,0))+D.M.field t x (G.vector (t,(x,0))))+
      pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit t (-x) =
          -raw (t,(x,0)) := by
    simpa only [neg_add] using hn
  apply add_left_cancel (a := -(G.vectorDerivative (t,(x,0))+D.M.field t x (G.vector (t,(x,0)))))
  exact hn'.trans ((congrArg Neg.neg hp).symm.trans (neg_add _ _))

include hD hodd in
/-- The normalized pressure is even, because it is normalized to vanish at the origin. -/
theorem scalar_even (t : ℝ) (x : ℝ^3) (θ : ℝ) : G.scalar (t,(-x,θ)) = G.scalar (t,(x,θ)) := by
  let V : ℝ^3 → ℝ^3 := fun y ↦ (D.F.field (D.clamp t) y).adjoint
    (pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit (D.clamp t) y)
  have hV (y : ℝ^3) : V (-y) = -V y := by
    change (D.F.field (D.clamp t) (-y)).adjoint
      (pathRepresentative D.T G.pressureForcePath G.pressureForcePath_orbit (D.clamp t) (-y)) = _
    rw [hD.frame (D.clamp t) y, G.pressureRepresentative_odd hD hodd, map_neg]
  change radialPotential V (-x) = radialPotential V x
  simp only [radialPotential, smul_neg, hV, inner_neg_neg]

end Forcing

/-- For even data and odd forcing, the mean solver velocity is odd. -/
theorem meanSolve_odd (D : Data) (hD : EvenData D) (raw : VectorField)
    (h : Nonempty (Forcing D raw))
    (hodd : ∀ (t : Icc (0 : ℝ) D.T) x, raw (t, (-x, 0)) = -raw (t, (x, 0)))
    (t : ℝ) (x : ℝ^3) (θ : ℝ) :
    (meanSolve D raw).1 (t,(-x,-θ)) = -(meanSolve D raw).1 (t,(x,θ)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).vector_odd hD hodd t x (-θ)

/-- For even data and odd forcing, the mean solver pressure is even. -/
theorem meanSolve_even (D : Data) (hD : EvenData D) (raw : VectorField)
    (h : Nonempty (Forcing D raw))
    (hodd : ∀ (t : Icc (0 : ℝ) D.T) x, raw (t, (-x, 0)) = -raw (t, (x, 0)))
    (t : ℝ) (x : ℝ^3) (θ : ℝ) :
    (meanSolve D raw).2 (t,(-x,-θ)) = (meanSolve D raw).2 (t,(x,θ)) := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).scalar_even hD hodd t x (-θ)

end Euler.MeanPacketProvider
