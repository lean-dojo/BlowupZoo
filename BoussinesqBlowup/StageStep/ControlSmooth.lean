/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

public import BoussinesqBlowup.TowerData.RunClass
import BoussinesqBlowup.TowerData.Base
import BoussinesqBlowup.StageStep.Landing.Prefix.LeverTilt
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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

/-!
# The hold phase follows the window law

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `hold_is_window_law_aux_vertical`: If the tilt `τ` satisfies both `tan τ = ψ0 / C` with the tilt
  coordinate `C` of `ξ` relative to `ζ` and `tan τ = -ζ_0 / ζ_1`, then `ξ` is vertical, `ξ_0 = 0`.
* `hold_is_window_law_aux_strue`: For a vertical `ξ` and a gradient `D` with `(D e_0)_1 = 0`, the
  rotation rate of `ξ` under `D - d J` is `-d`.
* `hold_is_window_law_aux_pe_lt`: For `0 < ψ0 ≤ 0.01` the angle `ψ0` times the realised flat
  over-tilt control is below `π / 2`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- If the tilt `τ` satisfies both `tan τ = ψ0 / C` with the tilt coordinate `C` of `ξ` relative to
`ζ` and `tan τ = -ζ_0 / ζ_1`, then `ξ` is vertical, `ξ_0 = 0`. -/
theorem hold_is_window_law_aux_vertical (ξ ζ : R2) (ψ₀ τ : ℝ) (hψ₀ : ψ₀ ≠ 0)
    (hQ : 0 < inner ℝ (perp ξ) ζ)
    (hC : 0 < ψ₀ * inner ℝ ξ ((‖ζ‖)⁻¹ • ζ) / inner ℝ (perp ξ) ((‖ζ‖)⁻¹ • ζ))
    (htan : Real.tan τ = ψ₀ / (ψ₀ * inner ℝ ξ ((‖ζ‖)⁻¹ • ζ) / inner ℝ (perp ξ) ((‖ζ‖)⁻¹ • ζ)))
    (htau : Real.tan τ = -(ζ 0) / ζ 1) :
    ξ 0 = 0 := by
  have hin := inner_coord
  obtain ⟨hp0, hp1⟩ := frame2D_facts_aux_perp_coord ξ
  have hsm : ∀ i, ((‖ζ‖)⁻¹ • ζ) i = (‖ζ‖)⁻¹ * ζ i := fun i ↦ by simp
  simp only [hin, hp0, hp1, hsm] at hQ hC htan
  set a := ζ 0
  set b := ζ 1
  set x0 := ξ 0
  set x1 := ξ 1 with hx1
  have hC' : ψ₀ * (x0 * ((‖ζ‖)⁻¹ * a) + x1 * ((‖ζ‖)⁻¹ * b)) /
      (-x1 * ((‖ζ‖)⁻¹ * a) + x0 * ((‖ζ‖)⁻¹ * b)) =
      ψ₀ * (x0 * a + x1 * b) / (-x1 * a + x0 * b) := by grind
  rw [hC'] at hC htan
  have hQne : (-x1 * a + x0 * b) ≠ 0 := hQ.ne'
  have hP : x0 * a + x1 * b ≠ 0 := by grind
  have hratio : ψ₀ / (ψ₀ * (x0 * a + x1 * b) / (-x1 * a + x0 * b)) =
      (-x1 * a + x0 * b) / (x0 * a + x1 * b) := by
    field_simp
  rw [hratio] at htan
  rw [htan] at htau
  by_cases hb0 : b = 0
  · exfalso
    rw [hb0, div_zero, div_eq_zero_iff] at htau
    rw [hb0] at hQ hP
    rcases htau with h | h
    · linarith
    · exact hP h
  have hcross : (-x1 * a + x0 * b) * b = -a * (x0 * a + x1 * b) := (div_eq_div_iff hP hb0).1 htau
  have hsq : x0 * (a ^ 2 + b ^ 2) = 0 := by nlinarith
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  exact (mul_eq_zero.1 hsq).resolve_right hpos.ne'

/-- For a vertical `ξ` and a gradient `D` with `(D e_0)_1 = 0`, the rotation rate of `ξ` under
`D - d J` is `-d`. -/
theorem hold_is_window_law_aux_strue (ξ : R2) (D : R2 →L[ℝ] R2) (d : ℝ)
    (h0 : ξ 0 = 0) (h1 : ξ 1 ≠ 0)
    (hD : (D (e 0)) 1 = 0) :
    -(inner ℝ ξ (D (perp ξ) - d • perp (perp ξ))) / ‖ξ‖ ^ 2 = -d := by
  have hin := inner_coord
  have hp : perp ξ = (-(ξ 1)) • e 0 := by
    unfold perp; rw [h0, zero_smul, add_zero]
  have hpp : perp (perp ξ) = (-(ξ 1)) • e 1 := by
    obtain ⟨q0, q1⟩ := frame2D_facts_aux_perp_coord ξ
    change (-(perp ξ 1)) • e 0 + (perp ξ 0) • e 1 = _
    rw [q0, q1, h0, neg_zero, zero_smul, zero_add]
  have hnorm : ‖ξ‖ ^ 2 = ξ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hin, h0]; ring
  rw [hpp, hp, map_smul, hnorm, hin]
  have e10 : (e 1 : R2) 0 = 0 := by simp [BoussinesqBlowup.e]
  have e11 : (e 1 : R2) 1 = 1 := by simp [BoussinesqBlowup.e]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, hD, e10, e11]
  field_simp
  ring

/-- For `0 < ψ0 ≤ 0.01` the angle `ψ0` times the realised flat over-tilt control is below `π / 2`.
-/
theorem hold_is_window_law_aux_pe_lt (ψ₀ σv D sv : ℝ) (C : ℝ → ℝ) (hψ₀ : 0 < ψ₀)
    (hψ₀' : ψ₀ ≤ 0.01) (s : ℝ) :
    |ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv D sv C s| < Real.pi / 2 := by
  have hpi : (0.01 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have harc : ∀ y : ℝ, |ψ₀ * (Real.arctan y / ψ₀)| < Real.pi / 2 := by
    intro y
    rw [mul_div_cancel₀ _ hψ₀.ne']
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  unfold ReducedSystem.flatRealizedControl
  split_ifs with h1 h2
  · obtain ⟨h0, h1'⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux s
    unfold flatControl
    rw [abs_of_nonneg (mul_nonneg hψ₀.le h0)]
    calc ψ₀ * flatStep s ≤ ψ₀ * 1 := mul_le_mul_of_nonneg_left h1' hψ₀.le
      _ < Real.pi / 2 := by linarith
  · unfold ReducedSystem.flatOverTiltControl; exact harc _
  · unfold holdControl; exact harc _

end Tower
end BoussinesqBlowup
