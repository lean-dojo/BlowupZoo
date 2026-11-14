/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Readings
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Init

/-!
# Tilt angles of the layer covectors

Elementary facts about the unit direction `ehat` of a layer covector `ζ = zeta P x i` and its tilt
angle `arcsin (ehat 0)`, measured from the vertical. When `ζ 1 > 0` the direction is `unitAt` of the
tilt (`ehat_eq_unitAt_arcsin`), the horizontal component is at most `|ζ|` times the tilt, and the
vertical component is at least `|ζ| cos φbar` once the tilt is at most `φbar`. The growth, blend and
steer windows use these to pass between the coordinates of `ζ` and its polar form.
-/

public section

noncomputable section

open BoussinesqBlowup

namespace AffineCore.Skeleton.StageAux
namespace Angles

open Readings

/-- The horizontal coordinate `ehat P x i 0` of the unit direction of a layer covector lies in
`[-1, 1]` (also when `ζ = 0`, where `ehat` is zero). -/
theorem abs_ehat_one_le_one {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) :
    |ehat P x i 0| ≤ 1 := by
  unfold ehat Mat2.unitVec
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
  by_cases h : ‖zeta P x i‖ = 0
  · rw [h]; simp
  · have hn : 0 < ‖zeta P x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    rw [abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hn, mul_one]
    have := normSq_coord (zeta P x i)
    have h0 : (zeta P x i 0) ^ 2 ≤ ‖zeta P x i‖ ^ 2 := by rw [this]; nlinarith
    exact abs_le.2 (abs_le_of_sq_le_sq' h0 (norm_nonneg _))

/-- The horizontal coordinate of the covector is its length times that of its unit direction:
`ζ 0 = ‖ζ‖ * ehat 0`. -/
theorem zeta_one_eq_norm_mul_ehat_one {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) :
    zeta P x i 0 = ‖zeta P x i‖ * ehat P x i 0 := by
  unfold ehat Mat2.unitVec
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases h : ‖zeta P x i‖ = 0
  · have hz : zeta P x i = 0 := norm_eq_zero.1 h
    simp [hz]
  · field_simp

/-- If `ζ 1 > 0` and the tilt `|arcsin (ehat 0)|` is at most `φbar ≤ π`, then the vertical
coordinate satisfies `‖ζ‖ cos φbar ≤ ζ 1`. -/
theorem norm_mul_cos_le_zeta_two {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m)
    {φbar : ℝ} (h2 : 0 < zeta P x i 1) (hφ : |Real.arcsin (ehat P x i 0)| ≤ φbar)
    (hφbar : φbar ≤ Real.pi) :
    ‖zeta P x i‖ * Real.cos φbar ≤ zeta P x i 1 := by
  set z := zeta P x i
  have hn : 0 < ‖z‖ := by
    have h := normSq_coord z
    have : 0 < ‖z‖ ^ 2 := by rw [h]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [← h0] at this; simp at this)
  have he0 : ehat P x i 0 = z 0 / ‖z‖ := by
    unfold ehat Mat2.unitVec
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  have hcos : Real.cos (Real.arcsin (ehat P x i 0)) = z 1 / ‖z‖ := by
    rw [Real.cos_arcsin, he0]
    have hsq : 1 - (z 0 / ‖z‖) ^ 2 = (z 1 / ‖z‖) ^ 2 := by
      have h := normSq_coord z
      field_simp
      linarith
    rw [hsq, Real.sqrt_sq (div_nonneg h2.le hn.le)]
  have hmono : Real.cos φbar ≤ Real.cos (Real.arcsin (ehat P x i 0)) := by
    rw [← Real.cos_abs (Real.arcsin (ehat P x i 0))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφbar hφ
  calc ‖z‖ * Real.cos φbar ≤ ‖z‖ * Real.cos (Real.arcsin (ehat P x i 0)) :=
        mul_le_mul_of_nonneg_left hmono hn.le
    _ = z 1 := by rw [hcos]; field_simp

/-- The horizontal coordinate of the covector is at most its length times its tilt:
`|ζ 0| ≤ ‖ζ‖ |arcsin (ehat 0)|`. -/
theorem abs_zeta_one_le_norm_mul_abs_tilt {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) :
    |zeta P x i 0| ≤ ‖zeta P x i‖ * |Real.arcsin (ehat P x i 0)| := by
  rw [zeta_one_eq_norm_mul_ehat_one, abs_mul, abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_ehat_one_le_one P x i)
  have hsin : Real.sin (Real.arcsin (ehat P x i 0)) = ehat P x i 0 := Real.sin_arcsin hlo hhi
  calc |ehat P x i 0| = |Real.sin (Real.arcsin (ehat P x i 0))| := by rw [hsin]
    _ ≤ |Real.arcsin (ehat P x i 0)| := Real.abs_sin_le_abs

/-- When `zeta i` has positive second coordinate, its unit direction `ehat i` is `unitAt` of the
arcsine of the first coordinate of `ehat i`. -/
theorem ehat_eq_unitAt_arcsin {m : ℕ} (P : Planting m) (y : StageState m) (i : Fin m)
    (hζ2 : 0 < Readings.zeta P y i 1) :
    Readings.ehat P y i = Mat2.unitAt (Real.arcsin (Readings.ehat P y i 0)) := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hn : 0 < ‖Readings.zeta P y i‖ := norm_pos_iff.2 hζ
  have he0 : Readings.ehat P y i 0 = Readings.zeta P y i 0 / ‖Readings.zeta P y i‖ := by
    change ((1 / ‖Readings.zeta P y i‖) • Readings.zeta P y i) 0 = _
    rw [PiLp.smul_apply, smul_eq_mul]; ring
  have he1 : Readings.ehat P y i 1 = Readings.zeta P y i 1 / ‖Readings.zeta P y i‖ := by
    change ((1 / ‖Readings.zeta P y i‖) • Readings.zeta P y i) 1 = _
    rw [PiLp.smul_apply, smul_eq_mul]; ring
  have hsq := normSq_coord (Readings.zeta P y i)
  have hunit : Readings.ehat P y i 0 ^ 2 + Readings.ehat P y i 1 ^ 2 = 1 := by
    rw [he0, he1, div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hn.ne')]
  have he1pos : 0 < Readings.ehat P y i 1 := by rw [he1]; exact div_pos hζ2 hn
  have hb : -1 ≤ Readings.ehat P y i 0 ∧ Readings.ehat P y i 0 ≤ 1 := by
    constructor <;> nlinarith [hunit, sq_nonneg (Readings.ehat P y i 1)]
  apply Mat2.ext_coord
  · rw [(Mat2.unitAt_coord _).1, Real.sin_arcsin hb.1 hb.2]
  · rw [(Mat2.unitAt_coord _).2, Real.cos_arcsin]
    have : 1 - Readings.ehat P y i 0 ^ 2 = Readings.ehat P y i 1 ^ 2 := by linarith
    rw [this, Real.sqrt_sq he1pos.le]

end Angles
end AffineCore.Skeleton.StageAux
