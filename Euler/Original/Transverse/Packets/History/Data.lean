/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Data.Basic
public import Euler.Original.Analysis.Cylinder.Dirichlet.Data
import Euler.Analysis.Bounded.Field.Calculus

/-!
# Hessian data for the history inverse

The extra inputs are the Jacobi identity `F_tt = −HF` and an upper bound on the Hessian `H`. The
Dirichlet inverse of (3.27) on the full cylinder, its time derivatives and its endpoint
conditions come from the coercive solve. No solution is an input.

## Main definitions

* `HistoryData`: the Hessian `H` with the Jacobi law and its upper bound.
* `HistoryData.frameSecond`: the second time derivative `−HF` of the frame.
* `HistoryData.coefficients`: the Dirichlet inverse coefficients built from the data.

## Main results

* `HistoryData.frameSecond_derivative`: the frame derivative has `frameSecond` as time derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap InnerProductSpace Euler.TransverseSourceCoefficientPath
  Euler.BoundedFieldCalculus Euler.VolterraConvolution
open scoped BoundedContinuousFunction ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The Hessian `H` of the history inverse: the frame satisfies the Jacobi law `F_tt = −HF`, the
quadratic form of `H` is bounded above by `potential`, and `potential * T² / 2 ≤ 1 / 2`. -/
structure HistoryData (D : Data U) where
  /-- The Hessian, a smooth time field of operators on `ℝ^3`. -/
  H : SmoothTimeField (Icc (0 : ℝ) D.T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The extended deformation derivative satisfies the Jacobi equation F₁′ = -H F within [0,T],
  including its endpoints. -/
  jacobi : ∀ t ∈ Icc (0 : ℝ) D.T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath D.T D.T_pos.le D.F₁.field s x)
      (-((extendPath D.T D.T_pos.le H.field t x).comp
        (extendPath D.T D.T_pos.le D.F.field t x))) (Icc (0 : ℝ) D.T) t
  /-- The upper bound on the quadratic form of the Hessian. -/
  potential : ℝ
  /-- The upper bound on the Hessian quadratic form is nonnegative. -/
  potential_nonneg : 0 ≤ potential
  /-- The history Hessian quadratic form is bounded above by potential*‖v‖² at all times and
  points. -/
  potential_bound : ∀ t x v, ⟪H.field t x v,v⟫_ℝ ≤ potential*‖v‖^2
  /-- The history potential loss potential*T²/2 is at most 1/2. -/
  small : potential*(D.T^2/2) ≤ 1/2

namespace HistoryData

variable {D : Data U} (B : HistoryData D)

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ U →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ U →L[ℝ] ℝ^3) := inferInstance

/-- The second frame derivative is the prescribed Hessian product. -/
def frameSecond : C(Icc (0 : ℝ) D.T,ℝ^3 →ᵇ U →L[ℝ] ℝ^3) :=
  -pathCompositionMap B.H.field D.frame.field

/-- The second time derivative of the frame is `−H` applied to the frame. -/
@[simp] theorem frameSecond_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    B.frameSecond t x v = -(B.H.field t x (D.frame.field t x v)) := by rfl

/-- The extended frame derivative has `frameSecond` as its time derivative. -/
theorem frameSecond_derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt
      (fun s ↦
        extendPath (Y := ℝ^3 →ᵇ U →L[ℝ] ℝ^3) D.T D.T_pos.le D.frameDerivative.field s x)
      (extendPath (Y := ℝ^3 →ᵇ U →L[ℝ] ℝ^3) D.T D.T_pos.le B.frameSecond t x)
      (Icc (0 : ℝ) D.T) t := by
  have hd := (referenceRestriction D.m₀ D.R).hasFDerivAt.comp_hasDerivWithinAt t (B.jacobi t ht x)
  exact hd.congr_deriv (by rfl)

/-- The Dirichlet inverse coefficients on the cylinder `L²` space, with uniform coercivity from
the lower frame bound. -/
@[expose] def coefficients : Euler.CylinderDirichlet.Coefficients D.T U ℝ^3 where
  time_pos := D.T_pos
  Q := D.frame.field
  Q₁ := D.frameDerivative.field
  Q₂ := B.frameSecond
  H := B.H.field
  lower := D.frameLower
  lower_pos := D.frameLower_pos
  lower_bound := D.frame_lower
  derivative := D.frame_derivative
  second_derivative := B.frameSecond_derivative
  jacobi := B.frameSecond_apply
  potential := B.potential
  potential_nonneg := B.potential_nonneg
  potential_bound := B.potential_bound
  small := B.small

end HistoryData

end Euler.TransversePacketProvider
