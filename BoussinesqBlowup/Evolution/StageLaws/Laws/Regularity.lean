/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave

public import BoussinesqBlowup.Evolution.Tower
import BoussinesqBlowup.ReducedSystem.Dressed.OverTiltFlow
import BoussinesqBlowup.TowerEstimates.Reduced
import BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The steering laws of a stage and their regularity

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `PhaseData`: The data that the over-tilt and hold laws of a stage read: the tilt size, the slow
  clock rate, the manoeuvre start, the crossing time and slope, the hump length and the clamping
  floors and ceiling.
* `PhaseBox`: A box of admissible phase data: intervals for the tilt size, the slow rate, the
  crossing slope and the hump length, the horizon `Tera`, the clamping constants and a bound on the
  crossing time.
* `PhaseBox.Valid`: The sign and order conditions that make a phase box usable: positive lower ends,
  tilt at most `1`, hump length at least `ReducedSystem.u0`, ordered intervals and room for the
  crossing after the horizon.
* `PhaseData.InBox`: The phase data lies in the box: tilt size, slow rate, crossing slope and hump
  length in their intervals, manoeuvre start in `[0, Tera]`, crossing time in `[0, TcrossHi]`, and
  the same clamping constants.
* `dPu`: The derivative of the flat over-tilt control in its slow-time argument.
* `dPC`: The derivative of the flat over-tilt control in its coefficient argument.
* `dHold`: The derivative of the hold control in its coefficient argument.
* `pNorm`: Placeholder layer parameters for the child in the frame of a stage, which keep only its
  exponent: `βnext` when `0 < βnext ≤ 1/80` and `1/80` otherwise, with log-gain `Λ = 0` and
  `steer = aPrev = 1`.
* `lawW_reg_aux_bl_sub`: Bounded Lipschitz functions are closed under subtraction.
* `lawW_reg_aux_bl_neg`: Negation keeps a bound and a Lipschitz constant.
* `bound_lipschitz_mul`: If `f` and `g` are bounded by `Bf` and `Bg` and Lipschitz with constants
  `Lf` and `Lg` on `S`, then `f * g` is bounded by `Bf * Bg` and Lipschitz with constant
  `Bf * Lg + Bg * Lf`.
* `lawW_reg_aux_bl_mul`: Bounded Lipschitz functions are closed under multiplication.
* `lawW_reg_aux_bl_inner`: The inner product of two bounded Lipschitz vector functions is bounded
  and Lipschitz.
* `lawW_reg_aux_bl_clm`: A bounded Lipschitz family of linear maps applied to a bounded Lipschitz
  vector is bounded and Lipschitz.
* `lawW_reg_aux_bl_max_const`: The maximum of a bounded Lipschitz function with a constant is
  bounded and Lipschitz.
* `lawW_reg_aux_bl_inv`: The inverse of a Lipschitz function bounded below by `lam > 0` is bounded
  and Lipschitz.
* `lawW_reg_aux_frameE2_lip`: The frame vector `e₂(ψ)` is `2`-Lipschitz in `ψ`.
* `flatOverTiltControl_contDiffOn5`: The flat over-tilt control is smooth in all five arguments
  where `ψ₀`, `cos ψ₀`, the hump length and the coefficient do not vanish.
* `flatOverTiltControl_deriv_slices5`: The partial derivatives of the flat over-tilt control in the
  slow time and in the coefficient are slices of its five-variable derivative.
* `flatOverTiltControl_box_bounds_aux`: A `C^1` function on an open set is bounded and Lipschitz on
  any compact convex subset.
* `flatOverTiltControl_box_bounds_aux_open`: The set where `ψ₀`, `cos ψ₀`, the hump length and the
  coefficient are nonzero is open.
* `flatOverTiltControl_box_bounds`: On a compact box of parameters, the flat over-tilt control and
  its two partial derivatives are bounded by `B` and Lipschitz with constant `L` in the slow time
  and the coefficient.
* `holdControl_contDiffOn2`: The hold control is smooth where `ψ₀` and the coefficient do not
  vanish.
* `holdControl_box_bounds`: On a compact box, the derivative of the hold control in the coefficient
  is bounded and Lipschitz.
* `historyOf_reads_aux_linVec_jet`: The linear part of the jet of `g` is its gradient at the origin.
* `Crossed`: The over-tilt of child `k` first reaches `1` at slow time `sv > 0`: it is below `1`
  before `sv` and equal to `1` at `sv`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer ReducedSystem

/-- The data that the over-tilt and hold laws of a stage read: the tilt size, the slow clock rate,
the manoeuvre start, the crossing time and slope, the hump length and the clamping floors and
ceiling. -/
structure PhaseData where
  /-- The tilt size `ψ₀` of the child. -/
  psi0 : ℝ
  /-- The slow clock rate `ϖ`. -/
  varpi : ℝ
  /-- The start of the manoeuvre. -/
  manStart : ℝ
  /-- The crossing time in real time. -/
  tCross : ℝ
  /-- The slope of the over-tilt at the crossing. -/
  sigv : ℝ
  /-- The hump length `D`. -/
  D : ℝ
  /-- The floor of the clamped coefficient. -/
  Cfloor : ℝ
  /-- The ceiling of the clamped coefficient. -/
  Chi : ℝ
  /-- The floor of the level used in the denominators. -/
  levFloor : ℝ

/-- A box of admissible phase data: intervals for the tilt size, the slow rate, the crossing slope
and the hump length, the horizon `Tera`, the clamping constants and a bound on the crossing time. -/
structure PhaseBox where
  /-- Lower end of the tilt size interval. -/
  psiLo : ℝ
  /-- Upper end of the tilt size interval. -/
  psiHi : ℝ
  /-- Lower end of the slow rate interval. -/
  varpiLo : ℝ
  /-- Upper end of the slow rate interval. -/
  varpiHi : ℝ
  /-- The horizon of the stage. -/
  Tera : ℝ
  /-- Lower end of the crossing slope interval. -/
  sigLo : ℝ
  /-- Upper end of the crossing slope interval. -/
  sigHi : ℝ
  /-- Lower end of the hump length interval. -/
  Dlo : ℝ
  /-- Upper end of the hump length interval. -/
  Dhi : ℝ
  /-- The floor of the clamped coefficient. -/
  Cfloor : ℝ
  /-- The ceiling of the clamped coefficient. -/
  Chi : ℝ
  /-- The floor of the level. -/
  levFloor : ℝ
  /-- An upper bound on the crossing time. -/
  TcrossHi : ℝ

/-- The sign and order conditions that make a phase box usable: positive lower ends, tilt at most
`1`, hump length at least `ReducedSystem.u0`, ordered intervals and room for the crossing after the
horizon. -/
structure PhaseBox.Valid (B : PhaseBox) : Prop where
  /-- The tilt size is bounded below by a positive number. -/
  psi : 0 < B.psiLo
  /-- The tilt size is at most `1`. -/
  psiHi : B.psiHi ≤ 1
  /-- The slow rate is bounded below by a positive number. -/
  varpi : 0 < B.varpiLo
  /-- The hump length is bounded below by a positive number. -/
  D : 0 < B.Dlo
  /-- The hump length is at least `ReducedSystem.u0`. -/
  Du0 : ReducedSystem.u0 ≤ B.Dlo
  /-- The coefficient floor is positive. -/
  C : 0 < B.Cfloor
  /-- The coefficient floor is below the ceiling. -/
  CC : B.Cfloor ≤ B.Chi
  /-- The level floor is positive. -/
  lev : 0 < B.levFloor
  /-- The horizon is nonnegative. -/
  T : 0 ≤ B.Tera
  /-- The slope interval is ordered. -/
  sig : B.sigLo ≤ B.sigHi
  /-- The slow rate interval is ordered. -/
  varpiLoHi : B.varpiLo ≤ B.varpiHi
  /-- The crossing bound leaves room `1 / ϖ_lo` after the horizon. -/
  Tx : B.Tera + 1 / B.varpiLo ≤ B.TcrossHi

/-- The phase data lies in the box: tilt size, slow rate, crossing slope and hump length in their
intervals, manoeuvre start in `[0, Tera]`, crossing time in `[0, TcrossHi]`, and the same clamping
constants. -/
structure PhaseData.InBox (pd : PhaseData) (B : PhaseBox) : Prop where
  /-- The tilt size is in its interval. -/
  psi : B.psiLo ≤ pd.psi0 ∧ pd.psi0 ≤ B.psiHi
  /-- The slow rate is in its interval. -/
  varpi : B.varpiLo ≤ pd.varpi ∧ pd.varpi ≤ B.varpiHi
  /-- The manoeuvre starts in `[0, Tera]`. -/
  man : pd.manStart ∈ Icc 0 B.Tera
  /-- The crossing time is in `[0, TcrossHi]`. -/
  cross : pd.tCross ∈ Icc 0 B.TcrossHi
  /-- The crossing slope is in its interval. -/
  sig : B.sigLo ≤ pd.sigv ∧ pd.sigv ≤ B.sigHi
  /-- The hump length is in its interval. -/
  D : B.Dlo ≤ pd.D ∧ pd.D ≤ B.Dhi
  /-- The coefficient floor is the box's. -/
  Cfloor : pd.Cfloor = B.Cfloor
  /-- The coefficient ceiling is the box's. -/
  Chi : pd.Chi = B.Chi
  /-- The level floor is the box's. -/
  lev : pd.levFloor = B.levFloor

/-- The derivative of the flat over-tilt control in its slow-time argument. -/
@[expose] def dPu (pd : PhaseData) (u C : ℝ) : ℝ :=
  deriv (fun u' ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) u

/-- The derivative of the flat over-tilt control in its coefficient argument. -/
@[expose] def dPC (pd : PhaseData) (u C : ℝ) : ℝ :=
  deriv (fun C' ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u C') C

/-- The derivative of the hold control in its coefficient argument. -/
@[expose] def dHold (pd : PhaseData) (C : ℝ) : ℝ := deriv (fun C' ↦ holdControl pd.psi0 C') C

/-- Placeholder layer parameters for the child in the frame of a stage, which keep only its
exponent: `βnext` when `0 < βnext ≤ 1/80` and `1/80` otherwise, with log-gain `Λ = 0` and
`steer = aPrev = 1`. -/
@[expose] def pNorm (βnext : ℝ) : LayerParams :=
  if h : 0 < βnext ∧ βnext ≤ 1 / 80 then ⟨βnext, 0, 1, 1, h.1, h.2, one_pos⟩
  else ⟨1 / 80, 0, 1, 1, by norm_num, le_rfl, one_pos⟩

/-- Bounded Lipschitz functions are closed under subtraction. -/
theorem lawW_reg_aux_bl_sub {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (h0 : 0 ≤ Bf ∧ 0 ≤ Lf ∧ 0 ≤ Bg ∧ 0 ≤ Lg)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |f w - g w| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |(f w - g w) - (f w' - g w')| ≤ L * ‖w - w'‖ := by
  refine ⟨Bf + Bg, Lf + Lg, by linarith, by linarith,
    fun w hw ↦ (abs_sub _ _).trans (add_le_add (hfB w hw) (hgB w hw)), fun w hw w' hw' ↦ ?_⟩
  calc |(f w - g w) - (f w' - g w')| = |(f w - f w') - (g w - g w')| := by ring_nf
    _ ≤ |f w - f w'| + |g w - g w'| := abs_sub _ _
    _ ≤ Lf * ‖w - w'‖ + Lg * ‖w - w'‖ := add_le_add (hfL w hw w' hw') (hgL w hw w' hw')
    _ = (Lf + Lg) * ‖w - w'‖ := by ring

/-- Negation keeps a bound and a Lipschitz constant. -/
theorem lawW_reg_aux_bl_neg {α : Type*} [NormedAddCommGroup α] {S : Set α} {f : α → ℝ} {Bf Lf : ℝ}
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    (∀ w ∈ S, |-f w| ≤ Bf) ∧ ∀ w ∈ S, ∀ w' ∈ S, |(-f w) - (-f w')| ≤ Lf * ‖w - w'‖ :=
  ⟨fun w hw ↦ by rw [abs_neg]; exact hfB w hw,
    fun w hw w' hw' ↦ by
      rw [show (-f w) - (-f w') = -(f w - f w') by ring, abs_neg]; exact hfL w hw w' hw'⟩

/-- If `f` and `g` are bounded by `Bf` and `Bg` and Lipschitz with constants `Lf` and `Lg` on `S`,
then `f * g` is bounded by `Bf * Bg` and Lipschitz with constant `Bf * Lg + Bg * Lf`. -/
theorem bound_lipschitz_mul {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (hBf : 0 ≤ Bf)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    (∀ w ∈ S, |f w * g w| ≤ Bf * Bg) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |f w * g w - f w' * g w'| ≤ (Bf * Lg + Bg * Lf) * ‖w - w'‖ := by
  refine ⟨fun w hw ↦ by rw [abs_mul]; exact mul_le_mul (hfB w hw) (hgB w hw) (abs_nonneg _) hBf,
    fun w hw w' hw' ↦ ?_⟩
  have hLf : 0 ≤ Lf * ‖w - w'‖ := (abs_nonneg _).trans (hfL w hw w' hw')
  have h : f w * g w - f w' * g w' = f w * (g w - g w') + (f w - f w') * g w' := by ring
  rw [h]
  calc |f w * (g w - g w') + (f w - f w') * g w'| ≤ |f w| * |g w - g w'| + |f w -
        f w'| * |g w'| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ Bf * (Lg * ‖w - w'‖) + Lf * ‖w - w'‖ * Bg :=
        add_le_add (mul_le_mul (hfB w hw) (hgL w hw w' hw') (abs_nonneg _) hBf)
          (mul_le_mul (hfL w hw w' hw') (hgB w' hw') (abs_nonneg _) hLf)
    _ = (Bf * Lg + Bg * Lf) * ‖w - w'‖ := by ring

/-- Bounded Lipschitz functions are closed under multiplication. -/
theorem lawW_reg_aux_bl_mul {α : Type*} [NormedAddCommGroup α] {S : Set α} {f g : α → ℝ}
    {Bf Lf Bg Lg : ℝ}
    (h0 : 0 ≤ Bf ∧ 0 ≤ Lf ∧ 0 ≤ Bg ∧ 0 ≤ Lg)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖)
    (hgB : ∀ w ∈ S, |g w| ≤ Bg) (hgL : ∀ w ∈ S, ∀ w' ∈ S, |g w - g w'| ≤ Lg * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |f w * g w| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |f w * g w - f w' * g w'| ≤ L * ‖w - w'‖ := by
  obtain ⟨hBf, hLf, hBg, hLg⟩ := h0
  exact ⟨Bf * Bg, Bf * Lg + Bg * Lf, by positivity, by positivity,
      bound_lipschitz_mul hBf hfB hfL hgB hgL⟩

/-- The inner product of two bounded Lipschitz vector functions is bounded and Lipschitz. -/
theorem lawW_reg_aux_bl_inner {α : Type*} [NormedAddCommGroup α] {γ : Type*} [NormedAddCommGroup γ]
    [InnerProductSpace ℝ γ] {S : Set α} {u v : α → γ} {Bu Lu Bv Lv : ℝ}
    (h0 : 0 ≤ Bu ∧ 0 ≤ Lu ∧ 0 ≤ Bv ∧ 0 ≤ Lv)
    (huB : ∀ w ∈ S, ‖u w‖ ≤ Bu) (huL : ∀ w ∈ S, ∀ w' ∈ S, ‖u w - u w'‖ ≤ Lu * ‖w - w'‖)
    (hvB : ∀ w ∈ S, ‖v w‖ ≤ Bv) (hvL : ∀ w ∈ S, ∀ w' ∈ S, ‖v w - v w'‖ ≤ Lv * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |inner ℝ (u w) (v w)| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |inner ℝ (u w) (v w) - inner ℝ (u w') (v w')| ≤ L * ‖w - w'‖ := by
  obtain ⟨hBu, hLu, hBv, hLv⟩ := h0
  refine ⟨Bu * Bv, Bu * Lv + Bv * Lu, by positivity, by positivity,
    fun w hw ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (huB w hw) (hvB w hw) (norm_nonneg _) hBu),
    fun w hw w' hw' ↦ ?_⟩
  have h : inner ℝ (u w) (v w) - inner ℝ (u w') (v w') =
      inner ℝ (u w) (v w - v w') + inner ℝ (u w - u w') (v w') := by
    rw [inner_sub_right, inner_sub_left]; ring
  rw [h]
  calc |inner ℝ (u w) (v w - v w') + inner ℝ (u w - u w') (v w')|
      ≤ ‖u w‖ * ‖v w - v w'‖ + ‖u w - u w'‖ * ‖v w'‖ :=
        (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
          (abs_real_inner_le_norm _ _))
    _ ≤ Bu * (Lv * ‖w - w'‖) + Lu * ‖w - w'‖ * Bv :=
        add_le_add (mul_le_mul (huB w hw) (hvL w hw w' hw') (norm_nonneg _) hBu)
          (mul_le_mul (huL w hw w' hw') (hvB w' hw') (norm_nonneg _) (by positivity))
    _ = (Bu * Lv + Bv * Lu) * ‖w - w'‖ := by ring

/-- A bounded Lipschitz family of linear maps applied to a bounded Lipschitz vector is bounded and
Lipschitz. -/
theorem lawW_reg_aux_bl_clm {α : Type*} [NormedAddCommGroup α] {γ : Type*} [NormedAddCommGroup γ]
    [NormedSpace ℝ γ]
    {S : Set α} {A : α → (γ →L[ℝ] γ)} {v : α → γ} {BA LA Bv Lv : ℝ}
    (h0 : 0 ≤ BA ∧ 0 ≤ LA ∧ 0 ≤ Bv ∧ 0 ≤ Lv)
    (hAB : ∀ w ∈ S, ‖A w‖ ≤ BA) (hAL : ∀ w ∈ S, ∀ w' ∈ S, ‖A w - A w'‖ ≤ LA * ‖w - w'‖)
    (hvB : ∀ w ∈ S, ‖v w‖ ≤ Bv) (hvL : ∀ w ∈ S, ∀ w' ∈ S, ‖v w - v w'‖ ≤ Lv * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, ‖A w (v w)‖ ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, ‖A w (v w) - A w' (v w')‖ ≤ L * ‖w - w'‖ := by
  obtain ⟨hBA, hLA, hBv, hLv⟩ := h0
  refine ⟨BA * Bv, BA * Lv + Bv * LA, by positivity, by positivity,
    fun w hw ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hAB w hw) (hvB w hw) (norm_nonneg _) hBA),
    fun w hw w' hw' ↦ ?_⟩
  have h : A w (v w) - A w' (v w') = A w (v w - v w') + (A w - A w') (v w') := by norm_num
  rw [h]
  calc ‖A w (v w - v w') + (A w - A w') (v w')‖ ≤ ‖A w‖ * ‖v w - v w'‖ + ‖A w - A w'‖ * ‖v w'‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
          (ContinuousLinearMap.le_opNorm _ _))
    _ ≤ BA * (Lv * ‖w - w'‖) + LA * ‖w - w'‖ * Bv :=
        add_le_add (mul_le_mul (hAB w hw) (hvL w hw w' hw') (norm_nonneg _) hBA)
          (mul_le_mul (hAL w hw w' hw') (hvB w' hw') (norm_nonneg _) (by positivity))
    _ = (BA * Lv + Bv * LA) * ‖w - w'‖ := by ring

/-- The maximum of a bounded Lipschitz function with a constant is bounded and Lipschitz. -/
theorem lawW_reg_aux_bl_max_const {α : Type*} [NormedAddCommGroup α] {S : Set α} {f : α → ℝ}
    {Bf Lf : ℝ} (c : ℝ)
    (h0 : 0 ≤ Bf ∧ 0 ≤ Lf)
    (hfB : ∀ w ∈ S, |f w| ≤ Bf) (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |max (f w) c| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |max (f w) c - max (f w') c| ≤ L * ‖w - w'‖ := by
  refine ⟨Bf + |c|, Lf, by linarith [abs_nonneg c, h0.1], h0.2, fun w hw ↦ ?_,
    fun w hw w' hw' ↦ (abs_max_sub_max_le_abs _ _ _).trans (hfL w hw w' hw')⟩
  rcases le_total (f w) c with h | h
  · rw [max_eq_right h]; linarith [abs_nonneg (f w), hfB w hw]
  · rw [max_eq_left h]; linarith [abs_nonneg c, hfB w hw]

/-- The inverse of a Lipschitz function bounded below by `lam > 0` is bounded and Lipschitz. -/
theorem lawW_reg_aux_bl_inv {α : Type*} [NormedAddCommGroup α] {S : Set α} {f : α → ℝ} {Lf lam : ℝ}
    (hlam : 0 < lam)
    (hLf : 0 ≤ Lf) (hfl : ∀ w ∈ S, lam ≤ f w)
    (hfL : ∀ w ∈ S, ∀ w' ∈ S, |f w - f w'| ≤ Lf * ‖w - w'‖) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ S, |(f w)⁻¹| ≤ B) ∧
      ∀ w ∈ S, ∀ w' ∈ S, |(f w)⁻¹ - (f w')⁻¹| ≤ L * ‖w - w'‖ := by
  refine ⟨lam⁻¹, Lf / lam ^ 2, by positivity, by positivity, fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩
  · have hf : 0 < f w := hlam.trans_le (hfl w hw)
    rw [abs_of_pos (inv_pos.2 hf)]; exact inv_anti₀ hlam (hfl w hw)
  · have hf : 0 < f w := hlam.trans_le (hfl w hw)
    have hf' : 0 < f w' := hlam.trans_le (hfl w' hw')
    rw [inv_sub_inv hf.ne' hf'.ne', abs_div, abs_mul, abs_of_pos hf, abs_of_pos hf', abs_sub_comm,
      div_le_iff₀ (mul_pos hf hf')]
    calc |f w - f w'| ≤ Lf * ‖w - w'‖ := hfL w hw w' hw'
      _ = Lf / lam ^ 2 * ‖w - w'‖ * (lam * lam) := by field_simp
      _ ≤ Lf / lam ^ 2 * ‖w - w'‖ * (f w * f w') :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hfl w hw) (hfl w' hw') hlam.le hf.le)
            (by positivity)

/-- The frame vector `e₂(ψ)` is `2`-Lipschitz in `ψ`. -/
theorem lawW_reg_aux_frameE2_lip (a b : ℝ) : ‖frameE2 a - frameE2 b‖ ≤ 2 * |a - b| := by
  refine (BoussinesqBlowup.norm_le_abs_add_abs _).trans ?_
  have h1 : |Real.sin a - Real.sin b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  have h2 : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  simp only [Fin.isValue, frameE2, e, neg_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one,
      not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero, sub_neg_eq_add, one_ne_zero,
      neg_zero, zero_add, ge_iff_le]
  rw [show |-Real.sin a + Real.sin b| = |Real.sin a - Real.sin b| by rw [← abs_neg]; ring_nf]
  linarith

/-- The flat over-tilt control is smooth in all five arguments where `ψ₀`, `cos ψ₀`, the hump length
and the coefficient do not vanish. -/
theorem flatOverTiltControl_contDiffOn5 :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
  have hψ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        contDiff_fst.contDiffOn
  have hσ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hD : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hu : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have hC : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2.2)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have htan : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ Real.tan w.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    fun w hw ↦ ((Real.contDiffAt_tan.2 hw.2.1).comp_contDiffWithinAt w (hψ w hw)).mono
      (subset_refl _)
  have hS : ∀ {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ},
      ContDiffOn ℝ ∞ g
        {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} →
      ContDiffOn ℝ ∞ (fun w ↦ flatStep (g w))
        {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    fun hg ↦ flatStep_contDiff.comp_contDiffOn hg
  have hb : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ bProfile w.2.1 w.2.2.1 w.2.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
    unfold bProfile
    exact (hσ.mul hu).mul ((contDiffOn_const.sub (hu.div hD fun w hw ↦ hw.2.2.1)).pow 2)
  have hh : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦ flatHump w.2.1 w.2.2.1 w.2.2.2.1)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
    unfold flatHump
    exact hb.mul (contDiffOn_const.sub (hS (((hu.sub hD).add contDiffOn_const).div_const _)))
  have hβ : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatBeta w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} := by
    unfold flatBeta
    exact ((((hC.mul htan).div hψ fun w hw ↦ hw.1)).mul
        (contDiffOn_const.sub (hS (hu.div_const _)))).add
      ((contDiffOn_const.add hh).mul (hS (hu.div_const _)))
  unfold flatOverTiltControl
  exact (contDiff_arctan.comp_contDiffOn ((hψ.mul hβ).div hC fun w hw ↦ hw.2.2.2)).div hψ
      fun w hw ↦ hw.1

/-- The partial derivatives of the flat over-tilt control in the slow time and in the coefficient
are slices of its five-variable derivative. -/
theorem flatOverTiltControl_deriv_slices5 {ψ₀ σv D u C : ℝ} (hψ : ψ₀ ≠ 0)
    (hcos : Real.cos ψ₀ ≠ 0) (hD : D ≠ 0)
    (hC : C ≠ 0) :
    deriv (fun u' ↦ flatOverTiltControl ψ₀ σv D u' C) u =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
        (ψ₀, σv, D, u, C) (0, 0, 0, 1, 0) ∧
    deriv (fun C' ↦ flatOverTiltControl ψ₀ σv D u C') C =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
        flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
        (ψ₀, σv, D, u, C) (0, 0, 0, 0, 1) := by
  have hΩ :
      IsOpen {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      ((isOpen_ne_fun (Real.continuous_cos.comp continuous_fst) continuous_const).inter
        ((isOpen_ne_fun (continuous_fst.comp (continuous_snd.comp continuous_snd))
          continuous_const).inter
          (isOpen_ne_fun (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
            continuous_const)))
  have hw : ((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        ⟨hψ, hcos, hD, hC⟩
  have hfd := ((flatOverTiltControl_contDiffOn5.differentiableOn (by simp)) _ hw).differentiableAt
    (hΩ.mem_nhds hw) |>.hasFDerivAt
  refine ⟨?_, ?_⟩
  · have ha : HasDerivAt (fun u' : ℝ ↦ ((ψ₀, σv, D, u', C) : ℝ × ℝ × ℝ × ℝ × ℝ))
        ((0, 0, 0, 1, 0) : ℝ × ℝ × ℝ × ℝ × ℝ) u :=
      (hasDerivAt_const u ψ₀).prodMk ((hasDerivAt_const u σv).prodMk ((hasDerivAt_const u D).prodMk
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u C))))
    exact (hfd.comp_hasDerivAt u ha).deriv
  · have ha : HasDerivAt (fun C' : ℝ ↦ ((ψ₀, σv, D, u, C') : ℝ × ℝ × ℝ × ℝ × ℝ))
        ((0, 0, 0, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ) C :=
      (hasDerivAt_const C ψ₀).prodMk ((hasDerivAt_const C σv).prodMk ((hasDerivAt_const C D).prodMk
        ((hasDerivAt_const C u).prodMk (hasDerivAt_id C))))
    exact (hfd.comp_hasDerivAt C ha).deriv

/-- A `C^1` function on an open set is bounded and Lipschitz on any compact convex subset. -/
theorem flatOverTiltControl_box_bounds_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {Ω K : Set E}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) (hK : IsCompact K) (hKc : Convex ℝ K) (hKΩ : K ⊆ Ω) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ w ∈ K, |F w| ≤ B) ∧ ∀ w ∈ K, ∀ w' ∈ K, |F w - F w'| ≤
      L * ‖w - w'‖ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKΩ)
  obtain ⟨L, hL⟩ :=
    hK.exists_bound_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hKΩ)
  refine ⟨max B 0, max L 0, le_max_right _ _, le_max_right _ _, fun w hw ↦ ?_, fun w hw w' hw' ↦ ?_⟩
  · have h := hB w hw; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  · have hf : ∀ x ∈ K, HasFDerivWithinAt F (fderiv ℝ F x) K x := fun x hx ↦
      (((hF.differentiableOn one_ne_zero) x (hKΩ hx)).differentiableAt
        (hΩ.mem_nhds (hKΩ hx))).hasFDerivAt
        |>.hasFDerivWithinAt
    have h := hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le hf
      (fun x hx ↦ (hL x hx).trans (le_max_left L 0)) hw' hw
    rw [Real.norm_eq_abs] at h
    exact h

/-- The set where `ψ₀`, `cos ψ₀`, the hump length and the coefficient are nonzero is open. -/
theorem flatOverTiltControl_box_bounds_aux_open :
    IsOpen {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun (Real.continuous_cos.comp continuous_fst) continuous_const).inter
      ((isOpen_ne_fun (continuous_fst.comp (continuous_snd.comp continuous_snd))
        continuous_const).inter
        (isOpen_ne_fun (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
          continuous_const)))

/-- Two parameter points that differ only in slow time and coefficient are at distance at most
`|u - u'| + |C - C'|`. -/
private theorem flatOverTiltControl_box_bounds_aux_norm (ψ₀ σv D u u' C C' : ℝ) :
    ‖((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) - (ψ₀, σv, D, u', C')‖ ≤ |u - u'| + |C - C'| := by
  norm_num

/-- On a compact box of parameters, the flat over-tilt control and its two partial derivatives are
bounded by `B` and Lipschitz with constant `L` in the slow time and the coefficient. -/
theorem flatOverTiltControl_box_bounds (ψlo ψhi σlo σhi Dlo Dhi ulo uhi Clo Chi : ℝ)
    (hψlo : 0 < ψlo) (hψhi : ψhi ≤ 1)
    (hDlo : 0 < Dlo) (hClo : 0 < Clo) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ ψ₀ ∈ Icc ψlo ψhi, ∀ σv ∈ Icc σlo σhi, ∀ D ∈ Icc Dlo Dhi,
      ∀ u ∈ Icc ulo uhi, ∀ u' ∈ Icc ulo uhi, ∀ C ∈ Icc Clo Chi, ∀ C' ∈ Icc Clo Chi,
      (|flatOverTiltControl ψ₀ σv D u C| ≤ B ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D x C) u| ≤ B ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D u x) C| ≤ B) ∧
      (|flatOverTiltControl ψ₀ σv D u C - flatOverTiltControl ψ₀ σv D u' C'| ≤
            L * (|u - u'| + |C - C'|) ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D x C) u -
            deriv (fun x ↦ flatOverTiltControl ψ₀ σv D x C') u'| ≤
          L * (|u - u'| + |C - C'|) ∧
        |deriv (fun x ↦ flatOverTiltControl ψ₀ σv D u x) C -
            deriv (fun x ↦ flatOverTiltControl ψ₀ σv D u' x) C'| ≤
          L * (|u - u'| + |C - C'|)) := by
  have hΩ := flatOverTiltControl_box_bounds_aux_open
  have hG := flatOverTiltControl_contDiffOn5
  have hK :
      IsCompact (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hKc :
      Convex ℝ (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod
      ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))))
  have hcos : ∀ x ∈ Icc ψlo ψhi, Real.cos x ≠ 0 := fun x hx ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, hx.1],
      by linarith [Real.pi_gt_three, hx.2]⟩).ne'
  have hKΩ : Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) ⊆
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        fun w hw ↦
    ⟨(hψlo.trans_le hw.1.1).ne', hcos w.1 hw.1, (hDlo.trans_le hw.2.2.1.1).ne',
      (hClo.trans_le hw.2.2.2.2.1).ne'⟩
  have hGu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 1, 0) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hGC : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 0, 1) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  obtain ⟨B₀, L₀, hB₀0, hL₀0, hB₀, hL₀⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hG.of_le (by simp)) hK hKc hKΩ
  obtain ⟨B₁, L₁, _, hL₁0, hB₁, hL₁⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGu.of_le (by simp)) hK hKc hKΩ
  obtain ⟨B₂, L₂, _, hL₂0, hB₂, hL₂⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGC.of_le (by simp)) hK hKc hKΩ
  refine ⟨max B₀ (max B₁ B₂), max L₀ (max L₁ L₂), by positivity, by positivity, ?_⟩
  intro ψ₀ hψ σv hσ D hD u hu u' hu' C hC C' hC'
  have hw : ((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD, hu, hC⟩
  have hw' : ((ψ₀, σv, D, u', C') : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD, hu', hC'⟩
  have hψne : ψ₀ ≠ 0 := (hψlo.trans_le hψ.1).ne'
  have hDne : D ≠ 0 := (hDlo.trans_le hD.1).ne'
  have hCne : C ≠ 0 := (hClo.trans_le hC.1).ne'
  have hC'ne : C' ≠ 0 := (hClo.trans_le hC'.1).ne'
  obtain ⟨su, sC⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u) hψne (hcos ψ₀ hψ) hDne hCne
  obtain ⟨su', sC'⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u') hψne (hcos ψ₀ hψ) hDne hC'ne
  have hn := flatOverTiltControl_box_bounds_aux_norm ψ₀ σv D u u' C C'
  have hsum : 0 ≤ |u - u'| + |C - C'| := by positivity
  refine ⟨⟨(hB₀ _ hw).trans (le_max_left _ _), ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [su]; exact (hB₁ _ hw).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [sC]; exact (hB₂ _ hw).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hL₀ _ hw _ hw').trans ((mul_le_mul_of_nonneg_left hn hL₀0).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum))
  · rw [su, su']
    exact (hL₁ _ hw _ hw').trans ((mul_le_mul_of_nonneg_left hn hL₁0).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hsum))
  · rw [sC, sC']
    exact (hL₂ _ hw _ hw').trans ((mul_le_mul_of_nonneg_left hn hL₂0).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hsum))

/-- The hold control is smooth where `ψ₀` and the coefficient do not vanish. -/
theorem holdControl_contDiffOn2 :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ holdControl w.1 w.2) {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} := by
  unfold holdControl
  exact (contDiff_arctan.comp_contDiffOn (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn
    fun _ ↦ And.right)).div contDiff_fst.contDiffOn fun w hw ↦ hw.1

/-- The derivative of the hold control in the coefficient is a slice of its two-variable derivative.
-/
private theorem holdControl_deriv_slice {ψ₀ C : ℝ} (hψ : ψ₀ ≠ 0) (hC : C ≠ 0) :
    deriv (fun C' ↦ holdControl ψ₀ C') C =
      fderiv ℝ (fun w : ℝ × ℝ ↦ holdControl w.1 w.2) (ψ₀, C) (0, 1) := by
  have hΩ : IsOpen {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hw : ((ψ₀, C) : ℝ × ℝ) ∈ {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} := ⟨hψ, hC⟩
  have hfd := ((holdControl_contDiffOn2.differentiableOn (by simp)) _ hw).differentiableAt
      (hΩ.mem_nhds hw)
    |>.hasFDerivAt
  have ha : HasDerivAt (fun C' : ℝ ↦ ((ψ₀, C') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) C :=
    (hasDerivAt_const C ψ₀).prodMk (hasDerivAt_id C)
  exact (hfd.comp_hasDerivAt C ha).deriv

/-- On a compact box, the derivative of the hold control in the coefficient is bounded and
Lipschitz. -/
theorem holdControl_box_bounds (ψlo ψhi Clo Chi : ℝ) (hψlo : 0 < ψlo) (hClo : 0 < Clo) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ ψ₀ ∈ Icc ψlo ψhi, ∀ C ∈ Icc Clo Chi, ∀ C' ∈ Icc Clo Chi,
      |deriv (fun x ↦ holdControl ψ₀ x) C| ≤ B ∧
      |deriv (fun x ↦ holdControl ψ₀ x) C - deriv (fun x ↦ holdControl ψ₀ x) C'| ≤
          L * |C - C'| := by
  have hΩ : IsOpen {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hG := holdControl_contDiffOn2
  have hK : IsCompact (Icc ψlo ψhi ×ˢ Icc Clo Chi) := isCompact_Icc.prod isCompact_Icc
  have hKc : Convex ℝ (Icc ψlo ψhi ×ˢ Icc Clo Chi) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hKΩ : Icc ψlo ψhi ×ˢ Icc Clo Chi ⊆ {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} := fun w hw ↦
    ⟨(hψlo.trans_le hw.1.1).ne', (hClo.trans_le hw.2.1).ne'⟩
  have hGC : ContDiffOn ℝ ∞ (fun w ↦
      fderiv ℝ (fun w : ℝ × ℝ ↦ holdControl w.1 w.2) w ((0, 1) : ℝ × ℝ))
      {w : ℝ × ℝ | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
        (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  obtain ⟨B, L, hB0, hL0, hB, hL⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGC.of_le (by simp)) hK hKc hKΩ
  refine ⟨B, L, hB0, hL0, fun ψ₀ hψ C hC C' hC' ↦ ?_⟩
  have hψne : ψ₀ ≠ 0 := (hψlo.trans_le hψ.1).ne'
  have hCne : C ≠ 0 := (hClo.trans_le hC.1).ne'
  have hC'ne : C' ≠ 0 := (hClo.trans_le hC'.1).ne'
  rw [holdControl_deriv_slice hψne hCne, holdControl_deriv_slice hψne hC'ne]
  refine ⟨hB _ ⟨hψ, hC⟩, (hL _ ⟨hψ, hC⟩ _ ⟨hψ, hC'⟩).trans (mul_le_mul_of_nonneg_left ?_ hL0)⟩
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_le_iff]
  exact ⟨abs_nonneg _, le_rfl⟩

/-- The linear part of the jet of `g` is its gradient at the origin. -/
theorem historyOf_reads_aux_linVec_jet {M : ℕ} (hM : 1 ≤ M) (g : R2 → ℝ) :
    Analysis.Poly.linVec (Analysis.jet M g) = (pd 0 g 0) • e 0 + (pd 1 g 0) • e 1 := by
  ext i
  fin_cases i <;>
    simp [Analysis.Poly.linVec, Analysis.Poly.coeff, Analysis.jet, Analysis.mixedPartial,
      iteratedPartialDeriv_word,
      PDE.partialDeriv, pd, e, hM]

/-- The over-tilt of child `k` first reaches `1` at slow time `sv > 0`: it is below `1` before `sv`
and equal to `1` at `sv`. -/
@[expose]
def Crossed {κ : ℝ} {Pr : Profiles} (T'' : Tower.TowerData κ Pr) (k : ℕ) (sv : ℝ) : Prop :=
  0 < sv ∧
    (∀ s ∈ Ico 0 sv, overTilt (T''.psi0 (k + 1)) (flatControl s)
      (T''.childC k (T''.ofSlow k s)) < 1) ∧
    overTilt (T''.psi0 (k + 1)) (flatControl sv) (T''.childC k (T''.ofSlow k sv)) = 1

end Tower
end Evolution
end BoussinesqBlowup
