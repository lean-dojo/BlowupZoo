/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Protocol
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.PlantFacts
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# The fields of the first stage

With one layer there is nothing below it: the growth control and the feedback vanish, the strain
below is the rotation `psidot R`, and the gradient below is `-A0 baseDir`. During growth the angle
and the flow map are frozen and the amplitudes follow `Theta' = acoef Omega`, `Omega' = bcoef Theta`
with constant coefficients `acoef = A0 sin s / N`, `bcoef = N sin s`, so `ustar = N / sqrt A0`. The
steer control reduces to `-Zdot / ζ_1`, and with zero frozen data the stage field is the growth
field.
-/

public section

noncomputable section

open Set Finset
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Controls

/-- In the first stage the growth control is zero. -/
private theorem growthControl_eq_zero (pr : SteerProfiles) (P : Planting 1) (t : ℝ)
    (x : StageState 1) :
    StageField.growthControl pr P t x = 0 := by rfl

/-- In the first stage the feedback indexed by `1` is zero. -/
theorem feedback_one_eq_zero (eta : ℝ → ℝ) (P : Planting 1) (t : ℝ) (x : StageState 1) :
    Readings.feedback eta P t x 1 = 0 := by
  simp [Readings.feedback, Readings.feedbackIdx]

/-- With `z1 = 0` and `lam = 0`, the prescribed horizontal covector is identically zero. -/
private theorem Zsteer_eq_zero (pr : SteerProfiles) (c : StageClock) (F : StageFrozen)
    (hz : F.z1 = 0) (hl : F.lam = 0) : StageField.Zsteer pr c F = fun _ ↦ 0 := by
  funext t
  simp [StageField.Zsteer, hz, hl]

/-- With `z1 = 0` and `lam = 0`, its rate is zero. -/
theorem Zdot_eq_zero (pr : SteerProfiles) (c : StageClock) (F : StageFrozen) (hz : F.z1 = 0)
    (hl : F.lam = 0) (t : ℝ) : StageField.Zdot pr c F t = 0 := by
  unfold StageField.Zdot
  rw [Zsteer_eq_zero pr c F hz hl, deriv_const]

/-- In the first stage with zero frozen data, the control is zero. -/
theorem control_eq_zero (pr : SteerProfiles) (P : Planting 1) (c : StageClock) (F : StageFrozen)
    (hz : F.z1 = 0) (hl : F.lam = 0) (t : ℝ) (x : StageState 1) :
    StageField.control pr P c F t x = 0 := by
  unfold StageField.control
  rw [feedback_one_eq_zero, Zdot_eq_zero pr c F hz hl, Nat.sub_self, Readings.feedback_zero]
  simp

/-- Stage fields with pointwise equal controls are equal. -/
theorem fieldWith_congr {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) {u v : ℝ → StageState m → ℝ}
    (h : ∀ t x, u t x = v t x) : StageField.fieldWith eta P u = StageField.fieldWith eta P v := by
  have : u = v := funext fun t ↦ funext fun x ↦ h t x
  rw [this]

/-- In the first stage with zero frozen data, the stage field is the growth field. -/
private theorem field_eq_growthField (pr : SteerProfiles) (P : Planting 1) (c : StageClock)
    (F : StageFrozen)
    (hz : F.z1 = 0) (hl : F.lam = 0) : StageField.field pr P c F = StageField.growthField pr P := by
  unfold StageField.field StageField.growthField
  exact fieldWith_congr pr.eta P fun t x ↦ by
    rw [control_eq_zero pr P c F hz hl, growthControl_eq_zero]

/-- In the first stage, the field without kick is the growth field. -/
theorem preField_eq_growthField (pr : SteerProfiles) (th : StageField.Thresholds)
    (S : Protocol.StageSetup 0) : S.preField pr th = StageField.growthField pr S.P :=
  field_eq_growthField pr S.P S.clock (S.frozenWith pr th 0 0 0) rfl rfl

/-- In the first stage, the run without kick is the virtual growth run. -/
theorem preSteer_eq_virtualGrowth (pr : SteerProfiles) (th : StageField.Thresholds)
    (S : Protocol.StageSetup 0) : S.preSteer pr th = S.virtualGrowth pr th := by
  unfold Protocol.StageSetup.preSteer Protocol.StageSetup.virtualGrowth
  rw [preField_eq_growthField]

/-- In the first stage, the vertical component of the newest covector is that of layer `0`. -/
theorem topZeta2_one (P : Planting 1) (x : StageState 1) :
    StageField.topZeta2 P x = (Readings.zeta P x 0) 1 := by rfl

/-- In the first stage the control is `-Zdot / ζ_1`. -/
theorem control_one_eq (pr : SteerProfiles) (P : Planting 1) (c : StageClock) (F : StageFrozen)
    (t : ℝ) (x : StageState 1) :
    StageField.control pr P c F t x = -(StageField.Zdot pr c F t / (Readings.zeta P x 0) 1) := by
  unfold StageField.control
  rw [feedback_one_eq_zero, Nat.sub_self, Readings.feedback_zero, topZeta2_one]
  ring

/-- The strain below the first layer is `psidot R`. -/
theorem Dbelow_one (eta : ℝ → ℝ) (P : Planting 1) (t : ℝ) (x : StageState 1) (psidot : ℝ) :
    Readings.Dbelow eta P t x psidot 1 = psidot • Mat2.rotGen := by
  simp [Readings.Dbelow]

/-- The gradient below the first layer is `-A0 baseDir`. -/
theorem Gbelow_one (eta : ℝ → ℝ) (P : Planting 1) (t : ℝ) (x : StageState 1) :
    Readings.Gbelow eta P t x 1 = -(P.A0 • Readings.baseDir x) := by
  simp [Readings.Gbelow]

/-- During growth in the first stage, the angle and the flow map do not move. -/
theorem growthField_psi_M (pr : SteerProfiles) (P : Planting 1) (t : ℝ) (x : StageState 1) :
    (StageField.growthField pr P t x).psi = 0 ∧ (StageField.growthField pr P t x).M 0 = 0 := by
  have h0 := growthControl_eq_zero pr P t x
  refine ⟨?_, ?_⟩
  · rw [StageField.growthField, StageField.fieldWith_psi, h0]
  · rw [StageField.growthField, StageField.fieldWith_M, h0]
    have : ((0 : Fin 1) : ℕ) + 1 = 1 := rfl
    rw [this, Dbelow_one]
    apply ContinuousLinearMap.ext
    intro v
    simp

/-- During growth in the first stage, `Theta' = acoef Omega` and `Omega' = bcoef Theta`. -/
theorem growthField_Theta_Omega (pr : SteerProfiles) (P : Planting 1) (t : ℝ) (x : StageState 1) :
    (StageField.growthField pr P t x).Theta 0 = Readings.acoef pr.eta P t x 0 * x.Omega 0 ∧
      (StageField.growthField pr P t x).Omega 0 = Readings.bcoef P x 0 * x.Theta 0 :=
  ⟨rfl, rfl⟩

/-- With the identity flow map and direction `unitAt s`, the covector is `unitAt s`. -/
theorem zeta_eq_unitAt {P : Planting 1} {x : StageState 1} {s : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = ContinuousLinearMap.id ℝ R2) : Readings.zeta P x 0 = Mat2.unitAt s := by
  rw [Readings.zeta, hM, hp, Mat2.cotrans_id_apply]

/-- That covector has length `1`. -/
private theorem norm_zeta_eq_one {P : Planting 1} {x : StageState 1} {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = ContinuousLinearMap.id ℝ R2) : ‖Readings.zeta P x 0‖ = 1 := by
  rw [zeta_eq_unitAt hp hM, Stage1Basics.norm_unitAt]

/-- With `psi = 0` the base direction is `e 1`. -/
private theorem baseDir_of_psi_zero {x : StageState 1} (hψ : x.psi = 0) :
    Readings.baseDir x = e 1 := by
  rw [Readings.baseDir_eq, hψ, neg_zero]
  apply Mat2.ext_coord
  · rw [(Mat2.unitAt_coord 0).1, Real.sin_zero, Mat2.e_apply]; simp
  · rw [(Mat2.unitAt_coord 0).2, Real.cos_zero, Mat2.e_apply]; simp

/-- At the planting of the first stage, `acoef = A0 sin s / N`. -/
theorem acoef_eq {eta : ℝ → ℝ} {P : Planting 1} {x : StageState 1} {s : ℝ} (t : ℝ)
    (hp : P.p 0 = Mat2.unitAt s) (hψ : x.psi = 0) (hM : x.M 0 = ContinuousLinearMap.id ℝ R2) :
    Readings.acoef eta P t x 0 = P.A0 * Real.sin s / P.Nlay 0 := by
  have hz := zeta_eq_unitAt hp hM
  have hn := norm_zeta_eq_one hp hM
  have hG : Readings.Gbelow eta P t x (((0 : Fin 1) : ℕ) + 1) = -(P.A0 • e 1) := by
    rw [show ((0 : Fin 1) : ℕ) + 1 = 1 from rfl, Gbelow_one, baseDir_of_psi_zero hψ]
  rw [Readings.acoef, hG, hn, hz, inner_coord, (Mat2.perp_coord _).1, (Mat2.perp_coord _).2,
    (Mat2.unitAt_coord s).1, (Mat2.unitAt_coord s).2]
  simp [Mat2.e_apply]
  ring

/-- At the planting of the first stage, `bcoef = N sin s`. -/
theorem bcoef_eq {P : Planting 1} {x : StageState 1} {s : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = ContinuousLinearMap.id ℝ R2) : Readings.bcoef P x 0 = P.Nlay 0 * Real.sin s := by
  rw [Readings.bcoef, zeta_eq_unitAt hp hM, (Mat2.unitAt_coord s).1]

/-- At the planting of the first stage, `acoef · bcoef = A0 sin^2 s`. -/
theorem acoef_mul_bcoef {eta : ℝ → ℝ} {P : Planting 1} {x : StageState 1} {s : ℝ} (t : ℝ)
    (hp : P.p 0 = Mat2.unitAt s) (hψ : x.psi = 0) (hM : x.M 0 = ContinuousLinearMap.id ℝ R2)
    (hN : P.Nlay 0 ≠ 0) :
    Readings.acoef eta P t x 0 * Readings.bcoef P x 0 = P.A0 * Real.sin s ^ 2 := by
  rw [acoef_eq t hp hψ hM, bcoef_eq hp hM]
  field_simp

/-- At the planting of the first stage, `ustar = N / sqrt A0`. -/
theorem ustar_eq {eta : ℝ → ℝ} {P : Planting 1} {x : StageState 1} {s : ℝ} (t : ℝ)
    (hp : P.p 0 = Mat2.unitAt s) (hψ : x.psi = 0) (hM : x.M 0 = ContinuousLinearMap.id ℝ R2)
    (hA : 0 < P.A0) (hN : 0 ≤ P.Nlay 0) (hs : Real.sin s ≠ 0) :
    Readings.ustar eta P t x 0 = P.Nlay 0 / Real.sqrt P.A0 := by
  rw [Readings.ustar, acoef_eq t hp hψ hM, bcoef_eq hp hM]
  rcases eq_or_lt_of_le hN with hN0 | hNpos
  · rw [← hN0]; simp
  · have : P.Nlay 0 * Real.sin s / (P.A0 * Real.sin s / P.Nlay 0) = P.Nlay 0 ^ 2 / P.A0 := by
      field_simp
    rw [this, Real.sqrt_div' _ hA.le, Real.sqrt_sq hN]

end Stage1Controls
end StageAux
end Skeleton
end AffineCore
