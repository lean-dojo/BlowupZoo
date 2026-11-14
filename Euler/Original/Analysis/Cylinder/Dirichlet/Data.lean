/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Lp.OperatorField.Algebra
public import Euler.Analysis.Cylinder.Lp.FullTime
public import Euler.Original.Transverse.Fixed.Classical

/-!
# The fixed-endpoint history inverse on the cylinder

On the history interval `[0, T]` the paper seeks, at each point of ℝ³ × T, a displacement `ξ`
vanishing at both endpoints, with `η = F R⊥ ξ` stationary for the action `∫ (|η_t|² - H η · η) dt`
(§3.4, (3.27)). This is a Dirichlet problem in time, which gives the directory its name. Its data
are pointwise coefficient hypotheses: a lower frame bound, the two time derivatives of the
frame, its Jacobi equation `Q_tt = -H Q`, and the Hessian upper bound with the smallness
`K₊ T²/2 ≤ 1/2`. From them the coercive fixed-frame solver of `Euler.TransverseFixedEvolution` acts
on cylinder L². Pointwise tangency is encoded by the frame range, not by orthogonality to one vector
in L². No solution or operator inverse is part of the input data.

## Main definitions

* `Coefficients.hessian`: the pressure Hessian as a multiplication operator path
* `Coefficients.coordinateSolver`: the coercive fixed-endpoint solver on cylinder L², with each L²
  hypothesis derived from the pointwise fields
* `Coefficients.velocityLp`: the velocity `ξ_t` of the solution, as a time-L² field
* `Coefficients.velocityPath`: the velocity `ξ_t` as a continuous path
* `Coefficients.accelerationPath`: the acceleration `ξ_tt` as a continuous path, for continuous
  forcing
* `Coefficients.displacementPath`: the displacement `ξ` as a continuous path
* `Coefficients.physicalVelocity`: the physical velocity `A = Q ξ_t`
* `Coefficients.physicalDerivative`: the time derivative `A_t = Q_t ξ_t + Q ξ_tt` of the physical
  velocity

## Main results

* `Coefficients.frame_derivative`: the frame operator path has the derivative `frameDerivative`
  within `[0, T]`
* `Coefficients.frame_second_derivative`: the first derivative path has the derivative `frameSecond`
  within `[0, T]`
* `Coefficients.frame_equation`: the Jacobi equation `Q_tt = -H Q` on cylinder L²
* `Coefficients.hessian_upper`: Hessian upper bound `⟪H u, u⟫ ≤ K₊ ‖u‖²` on cylinder L²
* `Coefficients.velocity_hasDerivWithinAt`: the acceleration is the derivative of the velocity
  within `[0, T]`
* `Coefficients.displacement_hasDerivWithinAt`: the velocity is the derivative of the displacement
  within `[0, T]`
* `Coefficients.physicalVelocity_hasDerivWithinAt`: the physical derivative is the derivative of the
  physical velocity within `[0, T]`
* `Coefficients.projected_equation`: the projected equation `Qᵀ Q ξ_tt = Qᵀ (f - 2 Q_t ξ_t)`, (3.28)
  of the paper, as an identity of cylinder L² fields at every time

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace
  Euler.LpCylinderTranslation Euler.LpCylinderRectangular Euler.TimeLp Euler.VolterraConvolution
  Euler.TimeH1FrameTransport Euler.TransverseFixedSpaceInverse Euler.TransverseGramInverse
open scoped BoundedContinuousFunction

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise moving-frame data for the history problem on `[0, T]`: the frame `Q = F R⊥` with its
first two time derivatives, the pressure Hessian `H`, and the coercivity constants. -/
structure Coefficients (T : ℝ) (U E : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The history interval has positive length. -/
  time_pos : 0 < T
  /-- The frame `Q = F R⊥`, a path of bounded spatial operator fields. -/
  Q : C(Icc (0 : ℝ) T,ℝ^3 →ᵇ U →L[ℝ] E)
  /-- The first time derivative of the frame. -/
  Q₁ : C(Icc (0 : ℝ) T,ℝ^3 →ᵇ U →L[ℝ] E)
  /-- The second time derivative of the frame. -/
  Q₂ : C(Icc (0 : ℝ) T,ℝ^3 →ᵇ U →L[ℝ] E)
  /-- The pressure Hessian. -/
  H : C(Icc (0 : ℝ) T,ℝ^3 →ᵇ E →L[ℝ] E)
  /-- The lower frame constant. -/
  lower : ℝ
  /-- The lower frame constant is positive. -/
  lower_pos : 0 < lower
  /-- Lower frame bound `lower ‖v‖² ≤ ‖Q v‖²`. -/
  lower_bound : ∀ t x v, lower*‖v‖^2 ≤ ‖Q t x v‖^2
  /-- `Q₁` is the pointwise time derivative of `Q` within `[0, T]`. -/
  derivative : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath (Y := ℝ^3 →ᵇ U →L[ℝ] E) T time_pos.le Q s x)
      (extendPath (Y := ℝ^3 →ᵇ U →L[ℝ] E) T time_pos.le Q₁ t x) (Icc (0 : ℝ) T) t
  /-- `Q₂` is the pointwise time derivative of `Q₁` within `[0, T]`. -/
  second_derivative : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath (Y := ℝ^3 →ᵇ U →L[ℝ] E) T time_pos.le Q₁ s x)
      (extendPath (Y := ℝ^3 →ᵇ U →L[ℝ] E) T time_pos.le Q₂ t x) (Icc (0 : ℝ) T) t
  /-- The Jacobi equation `Q_tt = -H Q`. -/
  jacobi : ∀ t x v, Q₂ t x v = -(H t x (Q t x v))
  /-- The Hessian upper constant `K₊`. -/
  potential : ℝ
  /-- The Hessian upper constant is nonnegative. -/
  potential_nonneg : 0 ≤ potential
  /-- Hessian upper bound `⟪H v, v⟫ ≤ K₊ ‖v‖²`. -/
  potential_bound : ∀ t x v, ⟪H t x v,v⟫_ℝ ≤ potential*‖v‖^2
  /-- Smallness `K₊ T²/2 ≤ 1/2`, which makes the action coercive. -/
  small : potential*(T^2/2) ≤ 1/2

namespace Coefficients

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} (D : Coefficients T U E)

/-- The frame acting on cylinder L² by pointwise multiplication. -/
@[expose] def frame : C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := fullPathMap P D.Q
/-- The first time derivative of the frame as a multiplication operator path. -/
@[expose]
def frameDerivative : C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := fullPathMap P D.Q₁
/-- The second time derivative of the frame as a multiplication operator path. -/
def frameSecond : C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := fullPathMap P D.Q₂
/-- The pressure Hessian as a multiplication operator path. -/
@[expose] def hessian : C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := fullPathMap P D.H

omit [CompleteSpace U] [CompleteSpace E] in
/-- Lower frame bound on cylinder L². -/
theorem frame_lower (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.lower*‖u‖^2 ≤ ‖D.frame P t u‖^2 :=
  Euler.LpOperatorField.full_norm_sq_lower (liftMeasure P) (fieldLift P (D.Q t))
    D.lower D.lower_pos.le (fun x v ↦ D.lower_bound t x.1 v) u

omit [CompleteSpace U] in
/-- The frame operator path has the derivative `frameDerivative` within `[0, T]`. -/
theorem frame_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.frame P))
      (D.frameDerivative P t) (Icc (0 : ℝ) T) t :=
  fullPath_hasDerivWithinAt P T D.time_pos.le D.Q D.Q₁ D.derivative t

omit [CompleteSpace U] in
/-- The first derivative path has the derivative `frameSecond` within `[0, T]`. -/
theorem frame_second_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.frameDerivative P))
      (D.frameSecond P t) (Icc (0 : ℝ) T) t :=
  fullPath_hasDerivWithinAt P T D.time_pos.le D.Q₁ D.Q₂ D.second_derivative t

omit [CompleteSpace U] [CompleteSpace E] in
/-- The Jacobi equation `Q_tt = -H Q` on cylinder L². -/
theorem frame_equation (t : Icc (0 : ℝ) T) :
    D.frameSecond P t = -((D.hessian P t).comp (D.frame P t)) :=
  Euler.LpOperatorField.full_eq_neg_comp (liftMeasure P) (fieldLift P (D.Q₂ t))
    (fieldLift P (D.H t)) (fieldLift P (D.Q t)) (fun x v ↦ D.jacobi t x.1 v)

omit [CompleteSpace U] [CompleteSpace E] in
/-- Hessian upper bound `⟪H u, u⟫ ≤ K₊ ‖u‖²` on cylinder L². -/
theorem hessian_upper (t : Icc (0 : ℝ) T) (u : CylinderL2 P E) :
    ⟪D.hessian P t u,u⟫_ℝ ≤ D.potential*‖u‖^2 :=
  Euler.LpOperatorField.full_quadratic_upper (liftMeasure P) (fieldLift P (D.H t))
    D.potential (fun x v ↦ D.potential_bound t x.1 v) u

/-- The coercive fixed-endpoint solver on cylinder L², with each L² hypothesis derived from the
pointwise fields. -/
@[expose] def coordinateSolver : TimeLp T (CylinderL2 P E) →L[ℝ]
    zeroTraceDerivatives (U := CylinderL2 P U) T D.time_pos.le :=
  fixedFrameSolver T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

/-- The velocity `ξ_t` of the solution, as a time-L² field. -/
@[expose] def velocityLp : TimeLp T (CylinderL2 P E) →L[ℝ] TimeLp T (CylinderL2 P U) :=
  Euler.TransverseFixedEvolution.velocityLp T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

/-- The velocity `ξ_t` as a continuous path. -/
@[expose] def velocityPath : TimeLp T (CylinderL2 P E) →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  Euler.TransverseFixedEvolution.velocityPath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small

/-- The acceleration `ξ_tt` as a continuous path, for continuous forcing. -/
@[expose]
def accelerationPath (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  Euler.TransverseFixedEvolution.classicalAcceleration T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

/-- The displacement `ξ` as a continuous path. -/
@[expose] def displacementPath (f : TimeLp T (CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P U) :=
  Euler.TransverseFixedEvolution.displacementPath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

/-- The physical velocity `A = Q ξ_t`. -/
@[expose]
def physicalVelocity (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  Euler.TransverseFixedEvolution.physicalVelocityPath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

/-- The time derivative `A_t = Q_t ξ_t + Q ξ_tt` of the physical velocity. -/
@[expose]
def physicalDerivative (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) : C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  Euler.TransverseFixedEvolution.physicalDerivativePath T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small f

/-- The acceleration is the derivative of the velocity within `[0, T]`. -/
theorem velocity_hasDerivWithinAt (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.velocityPath P (pathLp T D.time_pos.le f)))
      (D.accelerationPath P f t) (Icc (0 : ℝ) T) t :=
  Euler.TransverseFixedEvolution.velocityPath_hasDerivWithinAt T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) (D.frame_second_derivative P) (D.frame_equation P) D.time_pos f t

/-- The velocity is the derivative of the displacement within `[0, T]`. -/
theorem displacement_hasDerivWithinAt (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.displacementPath P (pathLp T D.time_pos.le f)))
      (D.velocityPath P (pathLp T D.time_pos.le f) t) (Icc (0 : ℝ) T) t :=
  Euler.TransverseFixedEvolution.displacementPath_hasDerivWithinAt T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) (D.frame_second_derivative P) (D.frame_equation P) D.time_pos f t

/-- The physical derivative is the derivative of the physical velocity within `[0, T]`. -/
theorem physicalVelocity_hasDerivWithinAt (f : C(Icc (0 : ℝ) T, CylinderL2 P E))
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T D.time_pos.le (D.physicalVelocity P f))
      (D.physicalDerivative P f t) (Icc (0 : ℝ) T) t :=
  Euler.TransverseFixedEvolution.physicalVelocityPath_hasDerivWithinAt T D.time_pos.le
    (D.frame P) (D.frameDerivative P) (D.hessian P)
    D.lower D.lower_pos (D.frame_lower P) (D.frame_derivative P)
    D.potential D.potential_nonneg (D.hessian_upper P) D.small
    (D.frameSecond P) (D.frame_second_derivative P) (D.frame_equation P) D.time_pos f t

/-- The projected equation `Qᵀ Q ξ_tt = Qᵀ (f - 2 Q_t ξ_t)`, (3.28) of the paper, as an identity of
cylinder L² fields at every time. -/
theorem projected_equation (f : C(Icc (0 : ℝ) T, CylinderL2 P E)) (t : Icc (0 : ℝ) T) :
    gram (D.frame P t) (D.accelerationPath P f t) =
      (D.frame P t).adjoint (f t-(2 : ℝ) • D.frameDerivative P t
        (D.velocityPath P (pathLp T D.time_pos.le f) t)) :=
  Euler.ContinuousGramAcceleration.accelerationPath_equation T (D.frame P) (D.frameDerivative P)
    D.lower D.lower_pos (D.frame_lower P) (D.velocityPath P (pathLp T D.time_pos.le f)) f t

end Coefficients
end Euler.CylinderDirichlet
