/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Source.Strong.Inverse
public import Euler.Mean.Source.SpatialRegularity
public import Euler.Mean.Source.FixedInverse
import Euler.Analysis.Time.Lp.Linearity
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Source data for the mean packet provider

The mean equation (3.19) of §3.3 is solved in §3.5 with coefficients coming from the parent flow.
This record holds only those coefficients, the frame `F`, its inverse, `F_t`, `F_tt`, the velocity
gradient `M` and the pressure Hessian `H`, together with the pointwise inequalities and time
identities of §3.2. The solver and the strong evolution are the variational inverse constructed
earlier, not fields of the record.

## Main definitions

* `Data`: the coefficient data of the mean equation.
* `solver`: the weak mean inverse built from the data.
* `evolution`: the strong mean evolution built from the data.

## Main results

* `frame_lower`: coercivity `c ‖v‖² ≤ ‖F v‖²` on solenoidal fields.
* `sourceForm_eq_momentum`: the form (3.21) of the data equals its momentum form, which contains
  neither `H` nor `M(0)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2, 3.3 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1 to 1.4, 8, 9 and 13.1.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanCoefficients EulerMeanBoundary EulerMeanHarmonic Euler.MeanSourceInverse
  Euler.MeanVariationalInverse Euler.LiftedPressure Euler.TimeLp Euler.VolterraConvolution
open scoped ContDiff NNReal

/-- The coefficients of the mean equation from the parent flow, with the quadratic-form bounds and
the smallness condition (3.11) of §3.2. -/
structure Data where
  /-- The time horizon, written `S` in the paper. -/
  T : ℝ
  /-- The time horizon is positive. -/
  T_pos : 0 < T
  /-- The localization scale `ℓ`; the initial boundary operator is localized to `|ℓ x| ≤ 2`. -/
  ℓ : ℝ
  /-- The localization scale is positive. -/
  ℓ_pos : 0 < ℓ
  /-- The localization scale is at most one. -/
  ℓ_le_one : ℓ ≤ 1
  /-- The deformation gradient `F` of the parent flow on `[0, T]`. -/
  F : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The time derivative `F_t` of the deformation gradient. -/
  F₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The second time derivative `F_tt` of the deformation gradient. -/
  F₂ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The velocity gradient `M = ∇u` of the parent flow, in label coordinates. -/
  M : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The pressure Hessian `H = ∇²p` of the parent flow, in label coordinates. -/
  H : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3)
  /-- The pointwise inverse `F⁻¹` of the deformation gradient. -/
  FInv : C(Icc (0 : ℝ) T,Field)
  /-- The initial velocity gradient `M(0)`. -/
  M0 : BoundedSmoothField (ℝ^3 →L[ℝ] ℝ^3)
  /-- The exterior bound: `sym M(0) ≥ -Be I` where `|ℓ x| ≥ r`. -/
  Be : ℝ
  /-- The core bound: `sym M(0) ≥ -Bc I` where `|ℓ x| < r`. -/
  Bc : ℝ
  /-- The coefficient of the initial boundary operator in the variational form (3.21). -/
  L : ℝ
  /-- The radius of the core region `|ℓ x| < r`. -/
  r : ℝ
  /-- The upper bound `H ≤ K I` on the pressure Hessian, written `K₊` in the paper. -/
  K : ℝ
  /-- The exterior bound is nonnegative. -/
  Be_nonneg : 0 ≤ Be
  /-- The core bound is nonnegative. -/
  Bc_nonneg : 0 ≤ Bc
  /-- The boundary coefficient dominates the core bound, `L ≥ C₁ Bc` in (3.11). -/
  L_lower : boundaryLocalizationC1*Bc ≤ L
  /-- The core radius is nonnegative. -/
  r_nonneg : 0 ≤ r
  /-- The core radius is at most `1/4`. -/
  r_le_quarter : r ≤ 1/4
  /-- The Hessian bound is nonnegative. -/
  K_nonneg : 0 ≤ K
  /-- Lower bound of the quadratic form of `M(0)` outside the core. -/
  exterior_lower : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : ℝ^3, -Be*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ
  /-- Lower bound of the quadratic form of `M(0)` inside the core. -/
  core_lower : ∀ x, ‖ℓ • x‖ < r → ∀ v : ℝ^3, -Bc*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ
  /-- `FInv` is a left inverse of `F` at every time and point. -/
  inverse_left : ∀ t x v, FInv t x (F.field t x v) = v
  /-- `FInv` is a right inverse of `F` at every time and point. -/
  inverse_right : ∀ t x v, F.field t x (FInv t x v) = v
  /-- `F(0) = I`, stated through the inverse. -/
  inverse_initial : ∀ x v, FInv ⟨0, le_rfl, T_pos.le⟩ x v = v
  /-- `F_t(0) = M(0)`. -/
  derivative_initial : ∀ x, F₁.field ⟨0, le_rfl, T_pos.le⟩ x = M0.field x
  /-- `F_t` is the time derivative of `F` within `[0, T]`. -/
  frame_time : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath (Y := Field) T T_pos.le F.field s x)
      (extendPath (Y := Field) T T_pos.le F₁.field t x) (Icc (0 : ℝ) T) t
  /-- `F_tt` is the time derivative of `F_t` within `[0, T]`. -/
  derivative_time : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
    HasDerivWithinAt (fun s ↦ extendPath (Y := Field) T T_pos.le F₁.field s x)
      (extendPath (Y := Field) T T_pos.le F₂.field t x) (Icc (0 : ℝ) T) t
  /-- The deformation equation `F_tt = -H F` of (3.6). -/
  second_equation : ∀ t x v, F₂.field t x v = -(H.field t x (F.field t x v))
  /-- The deformation equation `F_t = M F` of (3.6). -/
  strain_equation : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v)
  /-- The Hessian bound `⟨H v, v⟩ ≤ K |v|²`. -/
  curvature_upper : ∀ t x v, ⟪H.field t x v,v⟫_ℝ ≤ K*‖v‖^2
  /-- The smallness condition `K T²/2 + Be T + C₂ Bc r³ T ≤ 1/2` of (3.11). -/
  small : K*(T^2/2)+Be*T+boundaryLocalizationC2*Bc*r^3*T ≤ 1/2

namespace Data

variable (D : Data)

/-- The frame `F` as a path of L² multipliers. -/
abbrev opF := operatorPath D.T D.F.field
/-- The frame derivative `F_t` as a path of L² multipliers. -/
abbrev opF₁ := operatorPath D.T D.F₁.field
/-- The second frame derivative `F_tt` as a path of L² multipliers. -/
abbrev opF₂ := operatorPath D.T D.F₂.field
/-- The velocity gradient `M` as a path of L² multipliers. -/
abbrev opM := operatorPath D.T D.M.field
/-- The pressure Hessian `H` as a path of L² multipliers. -/
abbrev opH := operatorPath D.T D.H.field
/-- The inverse frame `F⁻¹` as a path of L² multipliers. -/
abbrev opInv := operatorPath D.T D.FInv

/-- `F⁻¹ F = 1` on L² at every time. -/
theorem opInv_left : ∀ t v, D.opInv t (D.opF t v) = v :=
  operatorPath_inverse D.T D.FInv D.F.field D.inverse_left

/-- `F F⁻¹ = 1` on L² at every time. -/
theorem opInv_right : ∀ t v, D.opF t (D.opInv t v) = v :=
  operatorPath_inverse D.T D.F.field D.FInv D.inverse_right

/-- The inverse frame is the identity at time zero. -/
theorem opInv_initial : D.opInv ⟨0, le_rfl, D.T_pos.le⟩ = ContinuousLinearMap.id ℝ L2 :=
  operatorPath_identity_at D.T D.FInv ⟨0, le_rfl, D.T_pos.le⟩ D.inverse_initial

/-- The frame multiplier path has derivative `F_t` within `[0, T]`. -/
theorem opF_time : ∀ t : Icc (0 : ℝ) D.T,
    HasDerivWithinAt (extendPath D.T D.T_pos.le D.opF) (D.opF₁ t) (Icc (0 : ℝ) D.T) t :=
  operatorPath_hasDerivWithinAt D.T D.T_pos.le D.F.field D.F₁.field D.frame_time

/-- The multiplier path of `F_t` has derivative `F_tt` within `[0, T]`. -/
private theorem opF₁_time : ∀ t : Icc (0 : ℝ) D.T,
    HasDerivWithinAt (extendPath D.T D.T_pos.le D.opF₁) (D.opF₂ t) (Icc (0 : ℝ) D.T) t :=
  operatorPath_hasDerivWithinAt D.T D.T_pos.le D.F₁.field D.F₂.field D.derivative_time

/-- At time zero, `F_t` is the initial velocity gradient `M(0)`. -/
private theorem opF₁_initial : D.opF₁ ⟨0, le_rfl, D.T_pos.le⟩ =
    coefficientOperator D.M0.field D.M0.field.continuous.aestronglyMeasurable
      ‖D.M0.field‖₊ D.M0.field.norm_coe_le_norm :=
  operatorPath_initial_coefficient D.T D.T_pos.le D.F₁.field D.M0.field
    D.derivative_initial ‖D.M0.field‖₊ D.M0.field.norm_coe_le_norm

/-- `F_tt = -H F` as operator paths. -/
private theorem opF₂_eq : ∀ t, D.opF₂ t = -(D.opH t).comp (D.opF t) := by
  intro t
  apply ContinuousLinearMap.ext
  intro v
  exact operatorPath_neg_comp D.T D.H.field D.F.field D.F₂.field D.second_equation t v

/-- `F_t = M F` as operator paths. -/
theorem opF₁_eq : ∀ t v, D.opF₁ t v = D.opM t (D.opF t v) :=
  operatorPath_comp D.T D.M.field D.F.field D.F₁.field D.strain_equation

/-- The quadratic form of the pressure Hessian `H` is bounded above by `K |v|²` on L². -/
theorem inner_opH_le : ∀ t v, ⟪D.opH t v,v⟫_ℝ ≤ D.K*‖v‖^2 :=
  operatorPath_quadratic_upper D.T D.H.field D.K D.curvature_upper

/-- **The form (3.21) without `H` and `M(0)`.** By the deformation equations (3.6), `F(0) = I`
and `F_t(0) = M(0)`, the mean form of the data is its momentum form
`∫ (F z_t · (F b)_t - F_t z_t · F b) dt + L ⟨𝒜 z(0), b(0)⟩`. So the Gevrey bounds of Lemma 3.2(a)
need bounds on `F` and `F_t` only. -/
theorem sourceForm_eq_momentum :
    Euler.MeanSourceFixedInverse.sourceFixedForm D.T D.T_pos.le D.ℓ D.ℓ_pos D.F D.F₁ D.H D.M0
        D.L =
      Euler.MeanFixedSpaceInverse.meanMomentumOperator D.T D.T_pos.le D.opF D.opF₁
        (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos)) D.L := by
  have hid : D.opF ⟨0, le_rfl, D.T_pos.le⟩ = ContinuousLinearMap.id ℝ L2 := by
    apply ContinuousLinearMap.ext
    intro v
    have h := D.opInv_right ⟨0, le_rfl, D.T_pos.le⟩ v
    have e := congrArg (fun G : L2 →L[ℝ] L2 ↦ D.opF ⟨0, le_rfl, D.T_pos.le⟩ (G v))
      D.opInv_initial
    exact e.symm.trans h
  have h0 : D.opF₁ ⟨0, le_rfl, D.T_pos.le⟩ =
      (multiplier D.M0.field).comp (D.opF ⟨0, le_rfl, D.T_pos.le⟩) :=
    D.opF₁_initial.trans
      ((ContinuousLinearMap.comp_id (multiplier D.M0.field)).symm.trans
        (congrArg (fun G : L2 →L[ℝ] L2 ↦ (multiplier D.M0.field).comp G) hid.symm))
  exact Euler.MeanFixedSpaceInverse.fixedMeanOperator_eq_momentum D.T D.T_pos.le D.opF D.opF₁
    D.opH (multiplier D.M0.field) (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos)) D.L D.opF₂
    D.opF_time D.opF₁_time D.opF₂_eq h0

/-- The weak mean inverse of §3.3 for these coefficients, with the harmonic boundary estimate
(3.23) supplied. -/
@[expose] def solver : TimeLp D.T L2 →L[ℝ] meanDerivatives D.T D.T_pos.le D.opInv :=
  sourceMeanSolver D.T D.T_pos.le D.ℓ D.ℓ_pos D.M0.field D.M0.field.continuous.aestronglyMeasurable
    ‖D.M0.field‖₊ D.M0.field.norm_coe_le_norm D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg
    D.L_lower D.r_nonneg D.r_le_quarter D.exterior_lower D.core_lower
    D.opInv D.opH D.K D.K_nonneg D.opInv_initial D.inner_opH_le D.small

/-- The strong mean evolution of (3.24) and (3.25) for the forcing `f`. -/
@[expose] def evolution (f : TimeLp D.T L2) :
    StrongMeanEvolution D.T D.T_pos.le D.opInv D.opF D.opF₁
      (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos)) D.L (D.solver f) f :=
  Classical.choice (show Nonempty
      (StrongMeanEvolution D.T D.T_pos.le D.opInv D.opF D.opF₁
        (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos)) D.L (D.solver f) f) from by
    exact sourceMeanSolver_strong D.T D.T_pos.le D.ℓ D.ℓ_pos
      D.M0.field D.M0.field.continuous.aestronglyMeasurable ‖D.M0.field‖₊
        D.M0.field.norm_coe_le_norm
      D.Be D.Bc D.L D.r D.Be_nonneg D.Bc_nonneg D.L_lower D.r_nonneg D.r_le_quarter
      D.exterior_lower D.core_lower D.opInv D.opF D.opF₁ D.opF₂ D.opH D.K D.K_nonneg
      D.opInv_initial D.inner_opH_le D.small D.opF_time D.opF₁_time
      D.opInv_left D.opInv_right D.opF₁_initial D.opF₂_eq f)

/-- The lower bound of the solenoidal Gram form `‖F v‖²`, built from the inverse frame. -/
abbrev frameLower : ℝ := meanFrameCoercivity D.T D.opInv

/-- The frame lower bound is positive. -/
theorem frameLower_pos : 0 < D.frameLower := meanFrameCoercivity_pos D.T D.opInv

/-- Coercivity of the frame on solenoidal fields: `c ‖v‖² ≤ ‖F v‖²`. -/
theorem frame_lower : ∀ t v, D.frameLower*‖v‖^2 ≤ ‖solenoidalFrame D.T D.opF t v‖^2 :=
  solenoidalFrame_lower D.T D.opInv D.opF D.opInv_left

end Data

end Euler.MeanPacketProvider
