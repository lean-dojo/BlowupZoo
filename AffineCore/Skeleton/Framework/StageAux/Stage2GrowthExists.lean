/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Protocol.Protocol
import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.FieldData
import AffineCore.Framework.ODE.Hitting
public import AffineCore.Skeleton.Framework.Regularity
import AffineCore.Skeleton.Framework.StageAux.Stage2Growth
import AffineCore.Skeleton.Framework.StageAux.Stage2Blend
import AffineCore.Skeleton.Framework.StageAux.RunGlue
import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Topology.Sheaves.Init

/-!
# The explicit growth of the second stage

During the growth of the second stage the first layer stands still and the second layer solves the
constant-coefficient system `Theta' = a Omega`, `Omega' = b Theta`. Started on the growing mode
`Omega = u Theta` with `a u = γ` and `u γ = b`, the solution is the explicit `quietCurve`: the
angle, the flow maps and the first layer are frozen, and
`Theta_1 = amp = Theta_1(x0) e^{γ (t - tin)}`.

`ExistsData` lists the conditions on the initial state that make this work, and under them
`solvesOn_from_x0`, `virtualGrowth_eq`, `family_eq` and `traj_eq` identify the growth solution,
every member of the landing family and the trajectory on `[tin, t1]` with the quiet curve.
`ta_eq_of_fit` computes the hit time exactly, `ta = tin + L / γ` for a target `e^L` times the seed,
when that time fits below the horizon.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage2GrowthExists

open Protocol Protocol.StageSetup

/-- The growing amplitude `Theta_1(x0) e^{γ (t - tin)}`. -/
@[expose] def amp (x0 : StageState 2) (γ tin t : ℝ) : ℝ := x0.Theta 1 * Real.exp (γ * (t - tin))

/-- The explicit candidate solution: the initial state with the angle, both flow maps and the first
layer frozen, and the second layer at `Theta = amp`, `Omega = u · amp`. -/
@[expose] def quietCurve (x0 : StageState 2) (u γ tin t : ℝ) : StageState 2 :=
  StageState.mk x0.psi ![x0.layer 0, Layer.mk (x0.M 1) (amp x0 γ tin t) (u * amp x0 γ tin t)]

/-- At `t = tin` the amplitude is the initial `Theta_1`. -/
private theorem amp_self (x0 : StageState 2) (γ tin : ℝ) : amp x0 γ tin tin = x0.Theta 1 := by cas

/-- The quiet curve keeps the initial stirring angle. -/
theorem quietCurve_psi (x0 : StageState 2) (u γ tin t : ℝ) :
    (quietCurve x0 u γ tin t).psi = x0.psi :=
  by rfl

/-- The quiet curve keeps the initial first flow map. -/
theorem quietCurve_M_zero (x0 : StageState 2) (u γ tin t : ℝ) :
    (quietCurve x0 u γ tin t).M 0 = x0.M 0 := by rfl

/-- The quiet curve keeps the initial `Omega_0`. -/
theorem quietCurve_Omega_zero (x0 : StageState 2) (u γ tin t : ℝ) :
    (quietCurve x0 u γ tin t).Omega 0 = x0.Omega 0 := by rfl

/-- The quiet curve keeps the initial second flow map. -/
theorem quietCurve_M_one (x0 : StageState 2) (u γ tin t : ℝ) :
    (quietCurve x0 u γ tin t).M 1 = x0.M 1 := by rfl

/-- On the quiet curve `Theta_1 = amp`. -/
private theorem quietCurve_Theta_one (x0 : StageState 2) (u γ tin t : ℝ) :
    (quietCurve x0 u γ tin t).Theta 1 = amp x0 γ tin t := rfl

/-- On the quiet curve `Omega_1 = u · amp`. -/
private theorem quietCurve_Omega_one (x0 : StageState 2) (u γ tin t : ℝ) :
    (quietCurve x0 u γ tin t).Omega 1 = u * amp x0 γ tin t := rfl

/-- Two-layer states with the same angle and the same `M i`, `Theta i` and `Omega i` for each layer
are equal. -/
private theorem stageState_eq {x y : StageState 2} (hψ : x.psi = y.psi) (hM : ∀ i, x.M i = y.M i)
    (hΘ : ∀ i, x.Theta i = y.Theta i) (hΩ : ∀ i, x.Omega i = y.Omega i) : x = y :=
  Prod.ext hψ (funext fun i ↦ Prod.ext (hM i) (Prod.ext (hΘ i) (hΩ i)))

/-- If the initial state lies on the mode, `Omega_1 = u Theta_1`, the quiet curve starts at it. -/
theorem quietCurve_self {x0 : StageState 2} {u : ℝ} (hslope : x0.Omega 1 = u * x0.Theta 1)
    (γ tin : ℝ) : quietCurve x0 u γ tin tin = x0 := by
  refine stageState_eq rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
    (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
  · rw [quietCurve_Theta_one, amp_self]
  · rw [quietCurve_Omega_one, amp_self, hslope]

/-- The quiet curve keeps every flow map at its initial value. -/
private theorem quietCurve_M (x0 : StageState 2) (u γ tin t : ℝ) (i : Fin 2) :
    (quietCurve x0 u γ tin t).M i = x0.M i :=
  (Fin.forall_fin_two.2 ⟨rfl, rfl⟩ : ∀ i : Fin 2, (quietCurve x0 u γ tin t).M i = x0.M i) i

/-- The covectors along the quiet curve are the initial ones. -/
theorem zeta_quietCurve (P : Planting 2) (x0 : StageState 2) (u γ tin t : ℝ) (i : Fin 2) :
    Readings.zeta P (quietCurve x0 u γ tin t) i = Readings.zeta P x0 i := by
  unfold Readings.zeta
  rw [quietCurve_M]

/-- The coefficients `b_i` along the quiet curve are the initial ones. -/
theorem bcoef_quietCurve (P : Planting 2) (x0 : StageState 2) (u γ tin t : ℝ) (i : Fin 2) :
    Readings.bcoef P (quietCurve x0 u γ tin t) i = Readings.bcoef P x0 i := by
  unfold Readings.bcoef
  rw [zeta_quietCurve]

/-- At any time `s`, the coefficient `a_1` evaluated on the quiet curve equals its value at the
initial state. -/
theorem acoef_one_quietCurve (eta : ℝ → ℝ) (P : Planting 2) (x0 : StageState 2) (u γ tin t s : ℝ) :
    Readings.acoef eta P s (quietCurve x0 u γ tin t) 1 = Readings.acoef eta P s x0 1 := by rfl

/-- The coefficient `a_1` depends on time only through the ramp of the first layer: equal ramps at
`t` and `t'` give equal values. -/
theorem acoef_one_of_ramp_eq (eta : ℝ → ℝ) (P : Planting 2) (x : StageState 2) {t t' : ℝ}
    (h : Readings.ramp eta P t 0 = Readings.ramp eta P t' 0) :
    Readings.acoef eta P t x 1 = Readings.acoef eta P t' x 1 := by
  unfold Readings.acoef
  have h2 : (1 : Fin 2).val + 1 = 2 := rfl
  rw [h2, Stage2Growth.Gbelow_two, Stage2Growth.Gbelow_two, h]

/-- If the initial state lies in the open set `Uopen th P`, so does every point of the quiet
curve. -/
private theorem quietCurve_mem_Uopen {th : StageField.Thresholds} {P : Planting 2}
    {x0 : StageState 2} (hx0 : x0 ∈ StageField.Uopen th P) (u γ tin t : ℝ) :
    quietCurve x0 u γ tin t ∈ StageField.Uopen th P := by
  intro i
  rw [zeta_quietCurve, quietCurve_M]
  exact hx0 i

/-- The amplitude has derivative `γ · amp`. -/
private theorem hasDerivAt_amp (x0 : StageState 2) (γ tin t : ℝ) :
    HasDerivAt (amp x0 γ tin) (γ * amp x0 γ tin t) t := by cas

/-- The derivative of the quiet curve: zero in the angle, the flow maps and the first layer, and
`(γ amp, u γ amp)` in the second layer. -/
private theorem hasDerivAt_quietCurve (x0 : StageState 2) (u γ tin t : ℝ) :
    HasDerivAt (quietCurve x0 u γ tin)
      (StageState.mk 0 ![Layer.mk 0 0 0,
        Layer.mk 0 (γ * amp x0 γ tin t) (u * (γ * amp x0 γ tin t))]) t := by
  have hθ := hasDerivAt_amp x0 γ tin t
  unfold quietCurve StageState.mk Layer.mk
  refine (hasDerivAt_const t x0.psi).prodMk (hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp only [Matrix.cons_val_zero]
    exact hasDerivAt_const t _
  · simp only [Matrix.cons_val_one]
    exact (hasDerivAt_const t (x0.M 1)).prodMk (hθ.prodMk (hθ.const_mul u))

/-- With the first layer landed and still, the ramp at `t` equal to the ramp at `tin`, `a_1 u = γ`
and `u γ = b_1`, the quiet curve solves the growth field at `t`. -/
private theorem hasDerivAt_quietCurve_field (pr : SteerProfiles) {P : Planting 2}
    {x0 : StageState 2} {u γ tin t : ℝ} (hl : (Readings.zeta P x0 0) 0 = 0) (hΩ : x0.Omega 0 = 0)
    (hramp : Readings.ramp pr.eta P t 0 = Readings.ramp pr.eta P tin 0)
    (hau : Readings.acoef pr.eta P tin x0 1 * u = γ) (huγ : u * γ = Readings.bcoef P x0 1) :
    HasDerivAt (quietCurve x0 u γ tin)
      (StageField.growthField pr P t (quietCurve x0 u γ tin t)) t := by
  refine (hasDerivAt_quietCurve x0 u γ tin t).congr_deriv ?_
  have hb0 : Readings.bcoef P x0 0 = 0 := by
    unfold Readings.bcoef
    rw [hl, mul_zero]
  refine stageState_eq ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Stage2Growth.growthField_psi]
    rfl
  · rw [Stage2Growth.growthField_M_zero]
    rfl
  · rw [Stage2Growth.growthField_M_one, quietCurve_Omega_zero, hΩ, mul_zero,
      show (0 : ℝ) • Mat2.outer (Mat2.perp (Readings.ehat P (quietCurve x0 u γ tin t) 0))
          (Readings.ehat P (quietCurve x0 u γ tin t) 0) = 0 from zero_smul ℝ (_ : Mat2),
      ContinuousLinearMap.zero_comp]
    rfl
  · rw [Stage2Growth.growthField_Theta, quietCurve_Omega_zero, hΩ, mul_zero]
    rfl
  · rw [Stage2Growth.growthField_Theta, quietCurve_Omega_one, acoef_one_quietCurve,
      acoef_one_of_ramp_eq pr.eta P x0 hramp]
    change γ * amp x0 γ tin t = _
    rw [← hau]
    ring
  · rw [Stage2Growth.growthField_Omega, bcoef_quietCurve, hb0, zero_mul]
    rfl
  · rw [Stage2Growth.growthField_Omega, bcoef_quietCurve, quietCurve_Theta_one, ← huγ]
    change u * (γ * amp x0 γ tin t) = _
    ring

/-- The quiet curve is continuous. -/
private theorem continuous_quietCurve (x0 : StageState 2) (u γ tin : ℝ) :
    Continuous (quietCurve x0 u γ tin) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_quietCurve x0 u γ tin t).continuousAt

/-- Under the conditions of `hasDerivAt_quietCurve_field` for every `t ≥ tin`, with the initial
state in `Uopen th P`, the quiet curve solves the growth field in `Uopen th P` on every interval
`[a, b]` with `tin ≤ a`. -/
private theorem solvesOn_quietCurve (pr : SteerProfiles) {th : StageField.Thresholds}
    {P : Planting 2}
    {x0 : StageState 2} {u γ tin : ℝ} (hl : (Readings.zeta P x0 0) 0 = 0) (hΩ : x0.Omega 0 = 0)
    (hramp : ∀ t : ℝ, tin ≤ t → Readings.ramp pr.eta P t 0 = Readings.ramp pr.eta P tin 0)
    (hau : Readings.acoef pr.eta P tin x0 1 * u = γ) (huγ : u * γ = Readings.bcoef P x0 1)
    (hx0 : x0 ∈ StageField.Uopen th P) {a : ℝ} (ha : tin ≤ a) (b : ℝ) :
    ODE.SolvesOn (StageField.growthField pr P) (StageField.Uopen th P) a b
      (quietCurve x0 u γ tin) where
  cont := (continuous_quietCurve x0 u γ tin).continuousOn
  derivAt := fun t ht ↦ hasDerivAt_quietCurve_field pr hl hΩ (hramp t (ha.trans ht.1.le)) hau huγ
  mem := fun t _ ↦ quietCurve_mem_Uopen hx0 u γ tin t

/-- The data that make the second growth explicit for a slope `u` and a rate `γ`: the first layer is
landed and still at the start, its ramp is `1` from `tin` on, the second layer starts on the mode
`Omega_1 = u Theta_1`, `a_1 u = γ`, `u γ = b_1`, and the initial state lies in the set `U th`. -/
structure ExistsData (pr : SteerProfiles) (th : StageField.Thresholds)
    (S : StageSetup 1) (u γ : ℝ) :
    Prop where

  /-- The first covector is vertical at the start. -/
  landed : (Readings.zeta S.P S.x0 0) 0 = 0

  /-- The first layer starts with zero vorticity amplitude. -/
  Omega_zero : S.x0.Omega 0 = 0

  /-- The ramp of the first layer equals `1` from `tin` on. -/
  ramp_one : ∀ t : ℝ, S.tin ≤ t → Readings.ramp pr.eta S.P t 0 = 1

  /-- The second layer starts on the mode `Omega_1 = u Theta_1`. -/
  slope : S.x0.Omega 1 = u * S.x0.Theta 1

  /-- `a_1 u = γ` at the start. -/
  a_mul_u : Readings.acoef pr.eta S.P S.tin S.x0 1 * u = γ

  /-- `u γ = b_1` at the start. -/
  u_mul_gam : u * γ = Readings.bcoef S.P S.x0 1

  /-- The initial state lies in the set `U th` of the stage. -/
  x0_mem : S.x0 ∈ S.U th

/-- For `a > 0` and `b ≥ 0` the slope `u = sqrt(b / a)` and the rate `γ = sqrt(a b)` satisfy
`a u = γ` and `u γ = b`. -/
theorem slope_rate_of_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * Real.sqrt (b / a) = Real.sqrt (a * b) ∧ Real.sqrt (b / a) * Real.sqrt (a * b) = b := by
  have h1 : a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    congr 1
    field_simp
  refine ⟨h1, ?_⟩
  rw [← h1, ← mul_assoc, mul_comm (Real.sqrt (b / a)) a, mul_assoc, ← sq,
      Real.sq_sqrt (div_nonneg hb ha.le),
    mul_div_cancel₀ _ ha.ne']

/-- Under `ExistsData` the ramp of the first layer at any `t ≥ tin` equals its value at `tin`. -/
theorem ExistsData.ramp_eq {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) : ∀ t : ℝ, S.tin ≤ t →
      Readings.ramp pr.eta S.P t 0 = Readings.ramp pr.eta S.P S.tin 0 :=
  fun t ht ↦ by rw [h.ramp_one t ht, h.ramp_one S.tin le_rfl]

/-- Under `ExistsData` the quiet curve solves the growth field in `U th` on `[tin, b]` for every
`b`. -/
private theorem solvesOn_from_x0 {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) (b : ℝ) :
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin b (quietCurve S.x0 u γ S.tin) :=
  solvesOn_quietCurve pr h.landed h.Omega_zero h.ramp_eq h.a_mul_u h.u_mul_gam h.x0_mem le_rfl b

/-- Under `ExistsData` the growth field has a solution from `x0` on `[tin, T]` for every
`T ≥ tin`. -/
private theorem solvable_growth {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) {T : ℝ} (hT : S.tin ≤ T) :
    ODE.Solvable (StageField.growthField pr S.P) (S.U th) S.tin S.x0 T :=
  ⟨hT, _, solvesOn_from_x0 h T, quietCurve_self h.slope γ S.tin⟩

/-- Under `ExistsData` and regular inputs, the growth solution of the stage setup is the quiet curve
on `[tin, T]`. -/
theorem virtualGrowth_eq {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) {T : ℝ} :
    ∀ t ∈ Icc S.tin T, S.virtualGrowth pr th t = quietCurve S.x0 u γ S.tin t :=
  ODE.flow_eqOn (RunGlue.uniqueSolutions_growthField H S.tin T) (solvesOn_from_x0 h T)
    (quietCurve_self h.slope γ S.tin)

/-- Under `ExistsData` and regular inputs, the growth solution of the stage setup solves the growth
field on `[tin, T]`. -/
theorem virtualGrowth_solvesOn {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 1}
    {u γ : ℝ} (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) {T : ℝ} (hT : S.tin ≤ T) :
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin T (S.virtualGrowth pr th) :=
  ODE.flow_solvesOn (RunGlue.uniqueSolutions_growthField H S.tin T) (solvable_growth h hT)

/-- Under `ExistsData` and regular inputs, the growth amplitude at `t ≥ tin` is
`-Theta_1(x0) e^{γ (t - tin)}`. -/
theorem growthAmp_eq {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) {t : ℝ} (ht : S.tin ≤ t) :
    S.growthAmp pr th t = -(S.x0.Theta 1 * Real.exp (γ * (t - S.tin))) := by
  unfold growthAmp Readings.Pamp
  rw [virtualGrowth_eq h H (T := t) t ⟨ht, le_rfl⟩]
  rfl

/-- On the quiet curve the pre-steer field agrees with the growth field. -/
private theorem preField_quietCurve {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1} {u γ : ℝ} (h : ExistsData pr th S u γ) (t : ℝ) :
    S.preField pr th t (quietCurve S.x0 u γ S.tin t) =
      StageField.growthField pr S.P t (quietCurve S.x0 u γ S.tin t) := by
  unfold preField StageField.field StageField.growthField
  apply Regularity.fieldWith_congr
  rw [Stage2Blend.control_two, Stage2Growth.growthControl_two_eq_zero,
      quietCurve_Omega_zero, h.Omega_zero,
    Stage1Controls.Zdot_eq_zero pr S.clock (S.frozenWith pr th 0 0 0) rfl rfl t]
  ring

/-- For every kick `l` and `t ≤ t1`, the stage field at `l` agrees with the growth field on the
quiet curve. -/
theorem fieldAt_quietCurve {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 1}
    {u γ : ℝ} (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) (l : ℝ) {t : ℝ}
    (ht : t ≤ S.t1 pr th) :
    S.fieldAt pr th l t (quietCurve S.x0 u γ S.tin t) =
      StageField.growthField pr S.P t (quietCurve S.x0 u γ S.tin t) := by
  rw [agree_free_of H l t _ ht, preField_quietCurve h]

/-- Under `ExistsData` and regular inputs, the quiet curve solves the stage field at every kick `l`
on `[tin, t1]`. -/
private theorem solvesOn_fieldAt {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) (l : ℝ) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.t1 pr th) (quietCurve S.x0 u γ S.tin) :=
  (solvesOn_from_x0 h (S.t1 pr th)).congr_field fun _ ht ↦ (fieldAt_quietCurve h H l ht.2.le).symm

/-- Under `ExistsData` and regular inputs, every member of the landing family equals the quiet curve
on `[tin, t1]`. -/
private theorem family_eq {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 1}
    {u γ : ℝ} (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) (l : ℝ) :
    ∀ t ∈ Icc S.tin (S.t1 pr th), S.family pr th l t = quietCurve S.x0 u γ S.tin t :=
  ODE.flow_eqOn (RunGlue.uniqueSolutions_fieldAt H l S.tin (S.t1 pr th)) (solvesOn_fieldAt h H l)
    (quietCurve_self h.slope γ S.tin)

/-- Under `ExistsData` and regular inputs, the stage trajectory equals the quiet curve on
`[tin, t1]`. -/
theorem traj_eq {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) :
    ∀ t ∈ Icc S.tin (S.t1 pr th), S.traj pr th t = quietCurve S.x0 u γ S.tin t :=
  family_eq h H (S.lam pr th)

/-- For a negative seed and `γ > 0`, `t ↦ -(seed e^{γ (t - a)})` is strictly increasing. -/
theorem strictMono_neg_mul_exp {seed γ a : ℝ} (hseed : seed < 0) (hγ : 0 < γ) :
    StrictMono (fun t ↦ -(seed * Real.exp (γ * (t - a)))) := by
  intro t₁ t₂ ht
  have h1 : Real.exp (γ * (t₁ - a)) < Real.exp (γ * (t₂ - a)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith

/-- Under `ExistsData` and regular inputs, the growth amplitude is continuous on `[tin, T]`. -/
private theorem growthAmp_continuousOn {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1} {u γ : ℝ} (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) {T : ℝ} :
    ContinuousOn (S.growthAmp pr th) (Icc S.tin T) := by
  have hc : Continuous (fun t ↦ -(S.x0.Theta 1 * Real.exp (γ * (t - S.tin)))) := by fun_prop
  exact hc.continuousOn.congr fun t ht ↦ growthAmp_eq h H ht.1

/-- Under `ExistsData` and regular inputs, with a negative seed `Theta_1(x0)` and `γ > 0`, the
growth amplitude is strictly increasing on `[tin, T]`. -/
private theorem growthAmp_strictMonoOn {pr : SteerProfiles} {th : StageField.Thresholds}
    {S : StageSetup 1}
    {u γ : ℝ} (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) (hseed : S.x0.Theta 1 < 0)
    (hγ : 0 < γ) {T : ℝ} : StrictMonoOn (S.growthAmp pr th) (Icc S.tin T) :=
  ((strictMono_neg_mul_exp (a := S.tin) hseed hγ).strictMonoOn _).congr
    fun _ ht ↦ (growthAmp_eq h H ht.1).symm

/-- The hit time of the second growth. With a negative seed, `γ > 0`, a target `e^L (-Theta_1(x0))`
with `L > 0` and `tin + L / γ ≤ thor`, the hit time is `ta = tin + L / γ`, the amplitude equals the
target there and stays below it on `[tin, ta)`. -/
theorem ta_eq_of_fit {pr : SteerProfiles} {th : StageField.Thresholds} {S : StageSetup 1} {u γ : ℝ}
    (h : ExistsData pr th S u γ) (H : RegularInputs pr th S) (hseed : S.x0.Theta 1 < 0) (hγ : 0 < γ)
    {L : ℝ} (hL : 0 < L) (htarget : S.inp.target = Real.exp L * -S.x0.Theta 1)
    (hfit : S.tin + L / γ ≤ S.thor) :
    S.ta pr th = S.tin + L / γ ∧ S.growthAmp pr th (S.ta pr th) = S.inp.target ∧
      ∀ t ∈ Ico S.tin (S.ta pr th), S.growthAmp pr th t < S.inp.target := by
  have hLγ : 0 < L / γ := div_pos hL hγ
  have hle : S.tin ≤ S.tin + L / γ := by linarith
  have hhit : S.growthAmp pr th (S.tin + L / γ) = S.inp.target := by
    rw [growthAmp_eq h H hle, htarget, add_sub_cancel_left, mul_div_cancel₀ _ hγ.ne']
    ring
  have hbefore : ∀ t ∈ Ico S.tin (S.tin + L / γ), S.growthAmp pr th t < S.inp.target := by
    intro t ht
    rw [← hhit]
    exact growthAmp_strictMonoOn h H hseed hγ ⟨ht.1, ht.2.le⟩ ⟨hle, le_rfl⟩ ht.2
  have hstart : S.growthAmp pr th S.tin < S.inp.target := hbefore S.tin ⟨le_rfl, by linarith⟩
  have hta : S.ta pr th = S.tin + L / γ :=
    ODE.hitTime_eq_of_first_hit (growthAmp_continuousOn h H) hstart ⟨hle, hfit⟩ hhit hbefore
  refine ⟨hta, ?_, ?_⟩
  · rw [hta]; exact hhit
  · rw [hta]; exact hbefore

end Stage2GrowthExists
end StageAux
end Skeleton
end AffineCore
