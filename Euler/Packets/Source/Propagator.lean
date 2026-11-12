/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.CoefficientBounds
public import Euler.Transverse.Source.ForwardCoefficient
public import Euler.Analysis.Lp.Supported.ConstructedEvolution
import Euler.Transverse.Strong.NormalResidual

/-!
# The source coordinate propagator

Claim 4 of Proposition 4.1 bounds solutions of the tangent equation (4.1) by a scalar profile `g`.
The source packet works with the coordinate propagator of the fundamental solution in the frame
`F R`. Multiplying a coordinate solution by the frame gives a physical tangent solution of (4.1),
orthogonal to the transported normal. A physical growth bound with constant `C` then bounds the
coordinate propagator by `‖F⁻¹‖ C ‖F‖ g(t)/g(s)`. When `det F = 1` the cofactor bound turns this
into `3F³C g(t)/g(s)`, keeping the ratio `g(t)/g(s)` unchanged.

## Main definitions

* `propagator`: the coordinate propagator from time `s` to time `t`.
* `physical`: the frame applied to the coordinate solution.
* `PhysicalGrowth`: the growth property of Claim 4 of Proposition 4.1 on a label set.

## Main results

* `physical_hasDerivWithinAt`, `physical_tangent`: the physical solution solves (4.1) and is
  orthogonal to the transported normal.
* `propagator_bound_of_physical`: the propagator bound from a physical growth bound.
* `propagator_bound_of_deformation`: the same bound when `det F = 1`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1: Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketSourcePropagator

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TransversePacketProvider
  Euler.SourceForwardCoefficient Euler.LinearFundamentalExistence
  Euler.LpSupportedConstructedEvolution Euler.VolterraConvolution Euler.TransverseGramInverse
  Euler.TransverseNormalResidual Euler.PacketCofactor Euler.PacketPiola
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedSpace ℝ U := inferInstance
private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

variable (D : Data U)

/-- The fundamental solution of the source generator on the source interval. -/
abbrev fundamental :
    Euler.LinearFundamentalExistence.FundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
      (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower) :=
  fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le
    (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)

/-- The coordinate propagator from time `s` to time `t` at label `x`. -/
@[expose] def propagator (t s : Icc (0 : ℝ) D.T) (x : ℝ^3) : U →L[ℝ] U :=
  ((fundamental D).forward t x).comp ((fundamental D).backward s x)

/-- The coordinate solution started from `v` at time `s`, extended to all times by clamping. -/
@[expose] def coordinate (s : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) (t : ℝ) : U :=
  extendPath (Y := ℝ^3 →ᵇ U →L[ℝ] U) D.T D.T_pos.le (fundamental D).forward t x
    ((fundamental D).backward s x v)

/-- The physical tangent vector: the frame applied to the coordinate solution. -/
@[expose] def physical (s : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) (t : ℝ) : ℝ^3 :=
  extendPath D.T D.T_pos.le D.frame.field t x (coordinate D s x v t)

/-- The right-hand side `-Mw + 2(m·Mw/|m|²) m` of the tangent equation (4.1). -/
@[expose] def physicalRhs (t : Icc (0 : ℝ) D.T) (x w : ℝ^3) : ℝ^3 :=
  -(D.M.field t x) w+
    (2*⟪D.normal.field t x, (D.M.field t x) w⟫_ℝ/‖D.normal.field t x‖^2) • D.normal.field t x

/-- On the interval, the coordinate solution is the propagator applied to `v`. -/
@[simp] private theorem coordinate_at (s t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    coordinate D s x v t = propagator D t s x v := by
  simp only [coordinate, propagator, extendPath, projIcc_of_mem D.T_pos.le t.property, comp_apply]

/-- On the interval, the physical solution is the frame applied to the propagated vector. -/
@[simp] theorem physical_at (s t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    physical D s x v t = D.frame.field t x (propagator D t s x v) := by
  simp only [physical, coordinate_at, extendPath, projIcc_of_mem D.T_pos.le t.property]

/-- The propagator from a time to itself is the identity. -/
@[simp] theorem propagator_self (s : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    propagator D s s x v = v := by
  have h := congrArg (fun A : ℝ^3 →ᵇ U →L[ℝ] U ↦ A x v) ((fundamental D).forward_backward s)
  exact h

/-- The physical solution is orthogonal to the transported normal. -/
theorem physical_tangent (s t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    ⟪D.normal.field t x, physical D s x v t⟫_ℝ = 0 := by
  rw [physical_at]
  exact D.frame_tangent t x _

/-- The coordinate solution solves the source generator equation. -/
private theorem coordinate_hasDerivWithinAt (s t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    HasDerivWithinAt (coordinate D s x v)
      (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower t x
        (coordinate D s x v t)) (Icc (0 : ℝ) D.T) t := by
  have hd := fundamental_pointwise_derivative D.T D.T_pos.le
    (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)
    t t.property x
  have ha := hd.clm_apply (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) D.T)
    ((fundamental D).backward s x v))
  simp only [extendPath, projIcc_of_mem D.T_pos.le t.property, map_zero, add_zero, comp_apply] at ha
  convert ha using 1
  · rfl
  · simp only [coordinate, extendPath, projIcc_of_mem D.T_pos.le t.property]

/-- The physical solution solves the tangent equation (4.1). -/
theorem physical_hasDerivWithinAt (s t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    HasDerivWithinAt (physical D s x v) (physicalRhs D t x (physical D s x v t))
      (Icc (0 : ℝ) D.T) t := by
  let a := coordinate D s x v t
  let b :=
      sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower t x a
  have hd : HasDerivWithinAt (physical D s x v)
      (D.frameDerivative.field t x a+D.frame.field t x b) (Icc (0 : ℝ) D.T) t := by
    have hp := (D.frame_derivative t t.property x).clm_apply (coordinate_hasDerivWithinAt D s t x v)
    simp only [extendPath, projIcc_of_mem D.T_pos.le t.property] at hp
    convert hp using 1
    all_goals rfl
  have hnormal : D.normal.field t x ≠ 0 := by
    intro hz
    have hn := D.normal_lower t x
    rw [hz, norm_zero, zero_pow (by omega : 2 ≠ 0)] at hn
    exact (not_le_of_gt D.normalLower_pos) hn
  have he : gram (D.frame.field t x) b =
      (D.frame.field t x).adjoint (0-(2 : ℝ) • D.frameDerivative.field t x a) := by
    change gram (D.frame.field t x) ((-2 : ℝ) •
      gramInverse (D.frame.field t x) D.frameLower D.frameLower_pos (D.frame_lower t x)
        ((D.frame.field t x).adjoint (D.frameDerivative.field t x a))) = _
    rw [map_smul, gram_gramInverse_apply, map_sub, map_zero, map_smul]
    module
  have hb := physical_velocity_balance (D.frame.field t x) (D.frameDerivative.field t x)
    (D.M.field t x) (D.normal.field t x) hnormal (D.frame_tangent t x) (D.frame_range t x)
    (D.frame_strain t x) a b 0 he
  have hv : physical D s x v t = D.frame.field t x a := by
    simp only [physical, extendPath, projIcc_of_mem D.T_pos.le t.property, a]
  apply hd.congr_deriv
  rw [physicalRhs, hv]
  simp only [inner_zero_right, zero_sub, neg_div, neg_smul] at hb
  linear_combination (norm := module) hb

/-- The growth property of Claim 4 of Proposition 4.1 on a label set `S`: every solution of the
tangent equation (4.1) that starts orthogonal to the normal satisfies `‖w t‖ ≤ C g(t)/g(s) ‖w s‖`
for `s ≤ t`. -/
@[expose] def PhysicalGrowth (S : Set ℝ^3) (g : Icc (0 : ℝ) D.T → ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ S, ∀ w : ℝ → ℝ^3,
    (∀ t : Icc (0 : ℝ) D.T, HasDerivWithinAt w (physicalRhs D t x (w t)) (Icc (0 : ℝ) D.T) t) →
    ⟪D.normal.field ⟨0, le_rfl, D.T_pos.le⟩ x, w 0⟫_ℝ = 0 →
    ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ‖w t‖ ≤ C*g t/g s*‖w s‖

/-- A physical growth bound gives `‖propagator t s‖ ≤ I C F g(t)/g(s)`, where `F` bounds the frame
and `I` bounds its inverse. No extremum of `g` is used. -/
private theorem propagator_bound_of_physical (S : Set ℝ^3)
    (g : Icc (0 : ℝ) D.T → ℝ) (hg : ∀ t, 0 < g t)
    (C F I : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F) (hI : 0 ≤ I)
    (hphysical : PhysicalGrowth D S g C)
    (hframe : ∀ t x, x ∈ S → ‖D.F.field t x‖ ≤ F)
    (hinverse : ∀ t x, x ∈ S → ‖D.FInv.field t x‖ ≤ I)
    (t s : Icc (0 : ℝ) D.T) (hst : s ≤ t) (x : ℝ^3) (hx : x ∈ S) :
    ‖propagator D t s x‖ ≤ (I*C*F)*g t/g s := by
  have hr : 0 ≤ C*g t/g s := div_nonneg (mul_nonneg hC (hg t).le) (hg s).le
  apply (propagator D t s x).opNorm_le_bound
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hI hC) hF) (hg t).le) (hg s).le)
  intro v
  have hp := hphysical x hx (physical D s x v) (fun r ↦ physical_hasDerivWithinAt D s r x v)
    (physical_tangent D s ⟨0, le_rfl, D.T_pos.le⟩ x v) t s hst
  have hf : ‖physical D s x v s‖ ≤ F*‖v‖ := by
    rw [physical_at, propagator_self]
    change ‖D.F.field s x (D.R v : ℝ^3)‖ ≤ _
    have hRv : ‖(D.R v : ℝ^3)‖ = ‖v‖ := D.R.norm_map v
    exact ((D.F.field s x).le_of_opNorm_le (hframe s x hx) _).trans_eq
      (congrArg (fun r ↦ F*r) hRv)
  have hi : ‖propagator D t s x v‖ ≤ I*‖physical D s x v t‖ := by
    calc
      _ = ‖(D.R (propagator D t s x v) : ℝ^3)‖ := (D.R.norm_map _).symm
      _ = ‖D.FInv.field t x (physical D s x v t)‖ := by
        rw [physical_at]
        exact (congrArg norm (D.inverse_left t x (D.R (propagator D t s x v) : ℝ^3))).symm
      _ ≤ I*‖physical D s x v t‖ := (D.FInv.field t x).le_of_opNorm_le (hinverse t x hx) _
  calc
    _ ≤ I*‖physical D s x v t‖ := hi
    _ ≤ I*(C*g t/g s*‖physical D s x v s‖) := mul_le_mul_of_nonneg_left hp hI
    _ ≤ I*(C*g t/g s*(F*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hr) hI
    _ = ((I*C*F)*g t/g s)*‖v‖ := by ring

/-- When `det F = 1`, the cofactor bound `‖F⁻¹‖ ≤ 3F²` turns the physical growth bound into
`‖propagator t s‖ ≤ 3F³C g(t)/g(s)`. -/
theorem propagator_bound_of_deformation (S : Set ℝ^3)
    (g : Icc (0 : ℝ) D.T → ℝ) (hg : ∀ t, 0 < g t)
    (C F : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hphysical : PhysicalGrowth D S g C)
    (hdet : ∀ t x, x ∈ S → (operatorMatrix (D.F.field t x)).det = 1)
    (hframe : ∀ t x, x ∈ S → ‖D.F.field t x‖ ≤ F)
    (t s : Icc (0 : ℝ) D.T) (hst : s ≤ t) (x : ℝ^3) (hx : x ∈ S) :
    ‖propagator D t s x‖ ≤ (3*F^3*C)*g t/g s := by
  have hi (r : Icc (0 : ℝ) D.T) (y : ℝ^3) (hy : y ∈ S) : ‖D.FInv.field r y‖ ≤ 3*F^2 := by
    rw [inverse_eq_adjugate (D.F.field r y) (D.FInv.field r y) (hdet r y hy) (D.inverse_left r y)]
    exact (adjugate_norm _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hframe r y hy) 2) (by norm_num))
  have h := propagator_bound_of_physical D S g hg C F (3*F^2) hC hF (by positivity)
    hphysical hframe hi t s hst x hx
  convert h using 1
  ring

end Euler.PacketSourcePropagator
