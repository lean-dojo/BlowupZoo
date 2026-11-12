/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Controls
import AffineCore.Framework.ODE.Stage1Basics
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
import Mathlib.Topology.Sheaves.Init

/-!
# Angles of the first stage

In the first stage the state has one layer whose flow map is a rotation `rot θ` and whose planting
direction is `unitAt s`. Its covector is then the unit vector `unitAt (s - θ)`, so `rho = 0`, and
the coefficients are `bcoef = N sin (s - θ)` and `acoef = A0 sin (s - θ + psi) / N`. When `θ = psi`
this gives `acoef = A0 sin s / N`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Angles

/-- The covector is `unitAt (s - θ)`. -/
theorem zeta_eq {P : Planting 1} {x : StageState 1} {s θ : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) : Readings.zeta P x 0 = Mat2.unitAt (s - θ) := by
  rw [Readings.zeta, hM, hp, Stage1Basics.cotrans_rot, Stage1Basics.rot_unitAt]

/-- The covector has length `1`. -/
theorem norm_zeta {P : Planting 1} {x : StageState 1} {s θ : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) : ‖Readings.zeta P x 0‖ = 1 := by
  rw [zeta_eq hp hM, Stage1Basics.norm_unitAt]

/-- `rho = 0`. -/
theorem rho_eq_zero {P : Planting 1} {x : StageState 1} {s θ : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) : Readings.rho P x 0 = 0 := by
  rw [Readings.rho, norm_zeta hp hM, Real.log_one]

/-- The unit covector is `unitAt (s - θ)`. -/
private theorem ehat_eq {P : Planting 1} {x : StageState 1} {s θ : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) : Readings.ehat P x 0 = Mat2.unitAt (s - θ) := by
  rw [Readings.ehat, Mat2.unitVec, norm_zeta hp hM, zeta_eq hp hM, div_one, one_smul]

/-- The unit covector has coordinates `(sin (s - θ), cos (s - θ))`. -/
theorem ehat_coord {P : Planting 1} {x : StageState 1} {s θ : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) :
    (Readings.ehat P x 0) 0 = Real.sin (s - θ) ∧ (Readings.ehat P x 0) 1 = Real.cos (s - θ) := by
  rw [ehat_eq hp hM]
  exact Mat2.unitAt_coord (s - θ)

/-- The covector has coordinates `(sin (s - θ), cos (s - θ))`. -/
theorem zeta_coord {P : Planting 1} {x : StageState 1} {s θ : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) :
    (Readings.zeta P x 0) 0 = Real.sin (s - θ) ∧ (Readings.zeta P x 0) 1 = Real.cos (s - θ) := by
  rw [zeta_eq hp hM]
  exact Mat2.unitAt_coord (s - θ)

/-- `bcoef = N sin (s - θ)`. -/
private theorem bcoef_eq_rot {P : Planting 1} {x : StageState 1} {s θ : ℝ}
    (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) : Readings.bcoef P x 0 = P.Nlay 0 * Real.sin (s - θ) := by
  rw [Readings.bcoef, (zeta_coord hp hM).1]

/-- `acoef = A0 sin (s - θ + psi) / N`. -/
private theorem acoef_eq_rot {eta : ℝ → ℝ} {P : Planting 1} {x : StageState 1} {s θ : ℝ} (t : ℝ)
    (hp : P.p 0 = Mat2.unitAt s) (hM : x.M 0 = Mat2.rot θ) :
    Readings.acoef eta P t x 0 = P.A0 * Real.sin (s - θ + x.psi) / P.Nlay 0 := by
  have hz := zeta_eq hp hM
  have hn := norm_zeta hp hM
  have hG : Readings.Gbelow eta P t x (((0 : Fin 1) : ℕ) + 1) = -(P.A0 • Mat2.unitAt (-x.psi)) := by
    rw [show ((0 : Fin 1) : ℕ) + 1 = 1 from rfl, Stage1Controls.Gbelow_one, Readings.baseDir_eq]
  obtain ⟨u0, u1⟩ := Mat2.unitAt_coord (s - θ)
  obtain ⟨b0, b1⟩ := Mat2.unitAt_coord (-x.psi)
  rw [Readings.acoef, hG, hn, hz, inner_coord, (Mat2.perp_coord _).1,
      (Mat2.perp_coord _).2, u0, u1,
    PiLp.neg_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, b0, b1,
    Real.sin_neg, Real.cos_neg, Real.sin_add]
  ring

/-- With `θ = psi`, `acoef = A0 sin s / N` and `bcoef = N sin (s - psi)`. -/
theorem acoef_bcoef_of_rot_psi {eta : ℝ → ℝ} {P : Planting 1} {x : StageState 1} {s : ℝ} (t : ℝ)
    (hp : P.p 0 = Mat2.unitAt s) (hM : x.M 0 = Mat2.rot x.psi) :
    Readings.acoef eta P t x 0 = P.A0 * Real.sin s / P.Nlay 0 ∧
      Readings.bcoef P x 0 = P.Nlay 0 * Real.sin (s - x.psi) := by
  refine ⟨?_, bcoef_eq_rot hp hM⟩
  rw [acoef_eq_rot t hp hM, sub_add_cancel]

/-- For `|s - θ| ≤ π/2`, `arcsin (ehat 0) + θ = s`. -/
theorem arcsin_ehat_add {P : Planting 1} {x : StageState 1} {s θ : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot θ) (hb : |s - θ| ≤ Real.pi / 2) :
    Real.arcsin ((Readings.ehat P x 0) 0) + θ = s := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  rw [(ehat_coord hp hM).1, Real.arcsin_sin hl hr]
  ring

/-- With `θ = psi`, the covector is `unitAt (s - psi)` and its tilt plus `psi` is `s` when
`|s - psi| ≤ π/2`. -/
theorem zeta_eq_of_rot_psi {P : Planting 1} {x : StageState 1} {s : ℝ} (hp : P.p 0 = Mat2.unitAt s)
    (hM : x.M 0 = Mat2.rot x.psi) :
    Readings.zeta P x 0 = Mat2.unitAt (s - x.psi) ∧
      (|s - x.psi| ≤ Real.pi / 2 → Real.arcsin ((Readings.ehat P x 0) 0) + x.psi = s) :=
  ⟨zeta_eq hp hM, fun hb ↦ arcsin_ehat_add hp hM hb⟩

end Stage1Angles
end StageAux
end Skeleton
end AffineCore
