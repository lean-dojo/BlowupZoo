/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Frame.Bounded.Geometry
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Deformation data for the transverse packet provider

The inputs are the deformation `F`, its inverse and the time identity `F_t = MF`. The frame
`FR⊥`, the normal `m = F⁻ᵀm₀`, both coercivity constants and the rest of the geometry used by
the inverse of §3.4 are derived from them.

## Main definitions

* `Data`: the deformation, its inverse, the strain and the reference normal.
* `Data.frame`, `Data.frameDerivative`, `Data.normal`: the frame `FR⊥`, its time derivative
  and the moving normal `m`.
* `Data.frameLower`, `Data.normalLower`: the coercivity constants of the frame and the normal.

## Main results

* `Data.frame_lower`: uniform coercivity of the frame.
* `Data.normal_lower`: the moving normal is bounded below.
* `Data.frame_tangent`, `Data.frame_range`: the frame maps onto the plane orthogonal to `m`.
* `Data.frame_strain`: the frame derivative is `M` composed with the frame.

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

open Set ContinuousLinearMap InnerProductSpace Euler.TransverseFrameCoordinates
  Euler.TransverseBoundedFrame Euler.VolterraConvolution
open scoped BoundedContinuousFunction ContDiff

/-- Source data for the transverse inverse: the time length, a compact spatial support, the
deformation and its inverse with their bounds, the strain `M` and the reference normal `m₀`. -/
structure Data (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  /-- The time length. -/
  T : ℝ
  /-- The transverse packet lifespan is strictly positive. -/
  T_pos : 0 < T
  /-- The compact spatial support. -/
  support : Set ℝ^3
  /-- The packet spatial support is compact. -/
  support_compact : IsCompact support
  /-- The reference normal. -/
  m₀ : ℝ^3
  /-- The reference phase normal has norm one. -/
  m₀_unit : ‖m₀‖ = 1
  /-- The isometry from the coordinate space onto the plane orthogonal to `m₀`. -/
  R : U ≃ₗᵢ[ℝ] referencePlane m₀
  /-- The deformation. -/
  F : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The time derivative of the deformation. -/
  F₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The inverse of the deformation. -/
  FInv : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The strain, with `F_t = MF`. -/
  M : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The supplied inverse deformation cancels the deformation on the left at every time and
  point. -/
  inverse_left : ∀ t x v, FInv.field t x (F.field t x v) = v
  /-- The supplied inverse deformation cancels the deformation on the right at every time and
  point. -/
  inverse_right : ∀ t x v, F.field t x (FInv.field t x v) = v
  /-- The extended deformation has within time derivative F₁ throughout [0,T], including both
  endpoints. -/
  frame_time : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath T T_pos.le F.field s x)
      (extendPath T T_pos.le F₁.field t x) (Icc (0 : ℝ) T) t
  /-- The deformation derivative satisfies F₁ = M F pointwise on the closed lifespan. -/
  strain_equation : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v)

namespace Data

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

/-- The support set is measurable. -/
theorem support_measurable : MeasurableSet D.support :=
  D.support_compact.isClosed.measurableSet

/-- The transverse frame `FR⊥`, which maps reference-plane coordinates onto `m⊥`. -/
abbrev frame := coefficient D.m₀ D.R D.F
/-- The time derivative of the transverse frame. -/
abbrev frameDerivative := coefficient D.m₀ D.R D.F₁
/-- The moving normal `m = F⁻ᵀm₀`. -/
abbrev normal := normalCoefficient D.m₀ D.FInv

/-- The upper bound `1 + ‖F⁻¹‖` on the inverse deformation. -/
@[expose] def inverseBound : ℝ := 1+‖D.FInv.field‖
/-- The upper bound `1 + ‖F‖` on the deformation. -/
@[expose] def frameBound : ℝ := 1+‖D.F.field‖
/-- The coercivity constant of the frame, the inverse square of `inverseBound`. -/
@[expose] def frameLower : ℝ := D.inverseBound⁻¹^2
/-- The lower bound on `‖m‖²`, the inverse square of `frameBound`. -/
@[expose] def normalLower : ℝ := D.frameBound⁻¹^2

/-- The inverse bound is positive. -/
theorem inverseBound_pos : 0 < D.inverseBound := by cas

/-- The frame bound is positive. -/
theorem frameBound_pos : 0 < D.frameBound := by cas

/-- The lower frame bound is positive. -/
theorem frameLower_pos : 0 < D.frameLower :=
  pow_pos (inv_pos.mpr D.inverseBound_pos) 2

/-- The lower normal bound is positive. -/
theorem normalLower_pos : 0 < D.normalLower :=
  pow_pos (inv_pos.mpr D.frameBound_pos) 2

/-- The inverse deformation is bounded by `inverseBound`. -/
theorem inverse_norm (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖D.FInv.field t x‖ ≤ D.inverseBound := by
  exact ((D.FInv.field t).norm_coe_le_norm x).trans
    ((D.FInv.field.norm_coe_le_norm t).trans (by unfold inverseBound; linarith))

/-- The deformation is bounded by `frameBound`. -/
theorem frame_norm (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖D.F.field t x‖ ≤ D.frameBound := by
  exact ((D.F.field t).norm_coe_le_norm x).trans
    ((D.F.field.norm_coe_le_norm t).trans (by unfold frameBound; linarith))

/-- The frame is uniformly coercive with constant `frameLower`, from the bound on the inverse
deformation. -/
theorem frame_lower (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    D.frameLower*‖v‖^2 ≤ ‖D.frame.field t x v‖^2 :=
  coefficient_lower D.m₀ D.R D.F (fun t x ↦ D.FInv.field t x)
    D.inverseBound D.inverseBound_pos D.inverse_left D.inverse_norm t x v

/-- The moving normal satisfies `normalLower ≤ ‖m‖²`, so the scalar pressure inverse is
nondegenerate. -/
theorem normal_lower (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    D.normalLower ≤ ‖D.normal.field t x‖^2 :=
  normalCoefficient_lower D.m₀ D.F D.FInv D.m₀_unit D.inverse_left
    D.frameBound D.frameBound_pos D.frame_norm t x

/-- The frame takes values orthogonal to the normal. -/
theorem frame_tangent (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (v : U) :
    ⟪D.normal.field t x,D.frame.field t x v⟫_ℝ = 0 :=
  coefficient_tangent D.m₀ D.R D.F D.FInv D.inverse_left t x v

/-- Every vector orthogonal to the normal lies in the range of the frame. -/
theorem frame_range (t : Icc (0 : ℝ) D.T) (x η : ℝ^3)
    (hη : ⟪D.normal.field t x, η⟫_ℝ = 0) : ∃ v, D.frame.field t x v = η :=
  coefficient_range D.m₀ D.R D.F D.FInv D.inverse_right t x η hη

/-- The frame derivative is the strain composed with the frame. -/
theorem frame_strain (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    D.frameDerivative.field t x = (D.M.field t x).comp (D.frame.field t x) :=
  coefficient_strain D.m₀ D.R D.F D.F₁ D.M D.strain_equation t x

/-- The extended frame path has the frame derivative as its time derivative. -/
theorem frame_derivative (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ extendPath D.T D.T_pos.le D.frame.field s x)
      (extendPath D.T D.T_pos.le D.frameDerivative.field t x) (Icc (0 : ℝ) D.T) t :=
  coefficient_hasDerivWithinAt D.m₀ D.R D.T D.T_pos.le D.F D.F₁ D.frame_time t x

end Data

end Euler.TransversePacketProvider
