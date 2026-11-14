/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Packets.Data.Constraints
public import Euler.Original.Mean.Fixed.Reflection
import Euler.Mean.Boundary.Reflection

/-!
# Reflection symmetry of the mean packet solve

Even source matrices and an odd forcing commute through the whole mean form, including its
localized initial boundary operator. Uniqueness of the inverse then makes the coordinate
velocity odd.

## Main definitions

* `EvenData`: evenness of the source coefficients.

## Main results

* `coordinateSolver_reflection`: for even data the coordinate solver commutes with reflection.
* `velocityLp_reflection`: for even data and odd forcing the L² velocity is odd.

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
  Euler.MeanCoefficients EulerMeanBoundary Euler.MeanVariationalInverse Euler.MeanSourceFixedInverse
  Euler.MeanFixedReflection Euler.MeanTimeReflection Euler.MeanScalarPressure Euler.TimeLp
  Euler.PacketProfileRecursion
open scoped NNReal ContDiff

/-- The source coefficients `F`, `F_t`, `H`, `M(0)` and `M` are even in space. -/
structure EvenData (D : Data) : Prop where
  /-- `F` is even. -/
  frame : ∀ t x, D.F.field t (-x) = D.F.field t x
  /-- `F_t` is even. -/
  frame_derivative : ∀ t x, D.F₁.field t (-x) = D.F₁.field t x
  /-- The pressure Hessian `H` is even. -/
  curvature : ∀ t x, D.H.field t (-x) = D.H.field t x
  /-- `M(0)` is even. -/
  initial_strain : ∀ x, D.M0.field (-x) = D.M0.field x
  /-- The velocity gradient `M` is even. -/
  strain : ∀ t x, D.M.field t (-x) = D.M.field t x

/-- Pointwise multiplication by an even matrix field commutes with reflection. -/
theorem multiplier_reflection_of_even (A : Field) (hA : ∀ x, A (-x) = A x) :
    ReflectionInvariant (multiplier A) := by
  intro u
  apply Lp.ext
  filter_upwards [multiplier_ae A (reflection u), reflection_ae u,
    reflection_ae (multiplier A u),
    measurePreserving_reflection.quasiMeasurePreserving.ae (multiplier_ae A u)] with x hm hr hmr hrm
  rw [hm, hr, hmr, hrm, hA x]

namespace Data

variable (D : Data)

/-- The map from forcing to coordinate velocity `z_t`, as a bounded linear operator. -/
@[expose] def coordinateSolver : TimeLp D.T L2 →L[ℝ] TimeLp D.T solenoidalSpace :=
  sourceCoordinateSolver D.T D.T_pos.le D.ℓ D.ℓ_pos D.F D.F₁ D.H D.M0 D.opInv
    D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg D.L_lower D.r_nonneg D.r_le_quarter
    D.exterior_lower D.core_lower D.opInv_left D.opF_time D.K D.K_nonneg D.opInv_initial
    D.curvature_upper D.small

/-- For even data the coordinate solver commutes with reflection. -/
private theorem coordinateSolver_reflection (hD : EvenData D) (f : TimeLp D.T L2) :
    timeSolenoidalReflection D.T (D.coordinateSolver f) =
      D.coordinateSolver (timeReflection D.T f) := by
  exact coerciveSolution_reflection D.T D.T_pos.le D.opF D.opF₁ D.opH
    (multiplier D.M0.field) (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos)) D.L
    (fun t ↦ multiplier_reflection_of_even (D.F.field t) (hD.frame t))
    (fun t ↦ multiplier_reflection_of_even (D.F₁.field t) (hD.frame_derivative t))
    (fun t ↦ multiplier_reflection_of_even (D.H.field t) (hD.curvature t))
    (multiplier_reflection_of_even D.M0.field hD.initial_strain)
    (fun u ↦ (scaledBoundaryOperator_reflection D.ℓ D.ℓ_pos u).symm)
    (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)
    (sourceFixedCoercivity_pos D.T D.T_pos.le D.F D.F₁ D.opInv)
    (sourceFixedForm_coercive D.T D.T_pos.le D.ℓ D.ℓ_pos D.F D.F₁ D.H D.M0 D.opInv
      D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg D.L_lower D.r_nonneg D.r_le_quarter
      D.exterior_lower D.core_lower D.opInv_left D.opF_time D.K D.K_nonneg D.opInv_initial
      D.curvature_upper D.small) f

end Data

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- The L² velocity is the coordinate solver applied to the forcing. -/
theorem velocityLp_eq_coordinateSolver : G.solution.velocityLp = D.coordinateSolver G.lp :=
  Euler.MeanSourceSpatialRegularity.velocity_eq_sourceCoordinates D.T D.T_pos.le D.ℓ D.ℓ_pos
    D.F D.F₁ D.H D.M0 D.opInv D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg D.L_lower
    D.r_nonneg D.r_le_quarter D.exterior_lower D.core_lower D.opInv_left D.opF_time D.opInv_right
    D.K D.K_nonneg D.opInv_initial D.curvature_upper D.small G.lp G.solution

variable (hodd : ∀ (t : Icc (0 : ℝ) D.T) x, raw (t, (-x, 0)) = -raw (t, (x, 0)))

include hodd in
/-- The forcing path is odd under reflection. -/
private theorem path_reflection (t : Icc (0 : ℝ) D.T) : reflection (G.path t) = -(G.path t) := by
  apply Lp.ext
  filter_upwards [reflection_ae (G.path t),
    measurePreserving_reflection.quasiMeasurePreserving.ae
      (pathRepresentative_ae D.T G.path G.path_orbit t),
    pathRepresentative_ae D.T G.path G.path_orbit t, Lp.coeFn_neg (G.path t)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, G.forcingRepresentative_eq t (-x) 0, hodd t x, h₄]
  change -raw (t,(x,0)) = -(G.path t x)
  rw [h₃, G.forcingRepresentative_eq t x 0]

include hodd in
/-- The forcing class is odd under reflection. -/
private theorem lp_reflection : timeReflection D.T G.lp = -G.lp := by
  apply Lp.ext
  filter_upwards [timeReflection_ae D.T G.lp, G.lp_rep, Lp.coeFn_neg G.lp] with t h₁ h₂ h₃
  rw [h₁, h₂]
  change reflection (G.path (projIcc 0 D.T D.T_pos.le t)) = _
  rw [G.path_reflection hodd]
  exact (congrArg Neg.neg h₂).symm.trans h₃.symm

include hodd in
/-- For even data the L² velocity is odd under reflection. -/
private theorem velocityLp_reflection (hD : EvenData D) :
    timeSolenoidalReflection D.T G.solution.velocityLp = -G.solution.velocityLp :=
  (congrArg (timeSolenoidalReflection D.T) G.velocityLp_eq_coordinateSolver).trans
    ((D.coordinateSolver_reflection hD G.lp).trans
      ((congrArg D.coordinateSolver (G.lp_reflection hodd)).trans
        ((D.coordinateSolver.map_neg G.lp).trans
          (congrArg Neg.neg G.velocityLp_eq_coordinateSolver).symm)))

include hodd in
/-- For even data and odd forcing the coordinate velocity is odd at every time. -/
theorem coordinate_velocity_reflection (hD : EvenData D) (t : Icc (0 : ℝ) D.T) :
    solenoidalReflection (G.solution.velocity t) = -G.solution.velocity t := by
  have hae : (fun r ↦ solenoidalReflection (G.solution.velocity r)) =ᵐ[timeMeasure D.T]
      (fun r ↦ -G.solution.velocity r) := by
    filter_upwards [timeSolenoidalReflection_ae D.T G.solution.velocityLp,
      G.solution.velocity_ae, Lp.coeFn_neg G.solution.velocityLp] with r h₁ h₂ h₃
    have he :=
        congrArg (fun z : TimeLp D.T solenoidalSpace ↦ z r) (G.velocityLp_reflection hodd hD)
    exact (congrArg solenoidalReflection h₂).symm.trans
      (h₁.symm.trans (he.trans (h₃.trans (congrArg Neg.neg h₂))))
  have hc : ContinuousOn G.solution.velocity (Icc (0 : ℝ) D.T) := by
    simpa only [uIcc_of_le D.T_pos.le] using G.solution.velocity_ac.continuousOn
  exact Measure.eqOn_Icc_of_ae_eq volume D.T_pos.ne hae
    (solenoidalReflection.continuous.comp_continuousOn hc) hc.neg t.property

end Forcing

end Euler.MeanPacketProvider
