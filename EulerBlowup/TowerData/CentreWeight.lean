/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.TowerData.State
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# The centre weights

Facts about the smooth switch `chiK` and the centre weights `cwt` of `TowerData`. The weight of a
layer born in stage `k` is 0 while the slow clock of stage `k` is at most `8/5`, in particular up to
the manoeuvre start, and 1 from slow time `37/20` on (`chiK_eq_zero_of_slow_le`,
`chiK_eq_one_of_slow_ge`, `chiK_eq_zero_of_le_manStart`). The weights are smooth in time with `j`-th
derivative at most `C_j |4 ϖ_k|^j` (`chiK_iteratedDeriv_le`, `cwt_iteratedDeriv_le`), which the time
regularity of the centre motion uses. The congruence lemmas say that the weights only depend on the
slow clocks, so towers that share the stage data share the weights.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T : TowerData g κc Pr)

/-- The switch of stage `k` is 0 while its slow clock is at most `8/5`. -/
theorem chiK_eq_zero_of_slow_le (k : ℕ) (t : ℝ) (h : T.pl.slow k t ≤ 8 / 5) : T.chiK k t = 0 := by
  unfold chiK
  exact ReducedSystem.flatStep_of_nonpos _
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- The switch of stage `k` is 1 once its slow clock is at least `37/20`. -/
theorem chiK_eq_one_of_slow_ge (k : ℕ) (t : ℝ) (h : 37 / 20 ≤ T.pl.slow k t) : T.chiK k t = 1 := by
  unfold chiK
  exact ReducedSystem.flatStep_of_one_le _
      (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1/4)]; linarith)

/-- The switch of stage `k` takes values in `[0, 1]`. -/
theorem chiK_mem_Icc (k : ℕ) (t : ℝ) : 0 ≤ T.chiK k t ∧ T.chiK k t ≤ 1 := by
  unfold chiK; exact ReducedSystem.flatRealizedControl_smooth_step_aux _

/-- Every centre weight takes values in `[0, 1]`. -/
theorem cwt_mem_Icc (m : ℕ) (t : ℝ) : 0 ≤ T.cwt m t ∧ T.cwt m t ≤ 1 := by
  unfold cwt; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact T.chiK_mem_Icc _ _

/-- Up to the start of the manoeuvre of stage `k + 1` the switch of stage `k` is 0, when the slow
rate `ϖ_k` is nonnegative. -/
theorem chiK_eq_zero_of_le_manStart (k : ℕ) (t : ℝ) (hw : 0 ≤ T.pl.varpiS k)
    (h : t ≤ T.pl.manStart (k + 1)) : T.chiK k t = 0 := by
  apply T.chiK_eq_zero_of_slow_le
  have : T.pl.slow k t = T.pl.varpiS k * (t - T.pl.manStart (k + 1)) := by rfl
  rw [this]; nlinarith

/-- The switch of stage `k` as a function of time is `flatStep` of an affine function of `t`, with
slope `4 ϖ_k`, since the slow clock is affine in `t`. -/
private theorem chiK_eq_comp (k : ℕ) :
    (fun t ↦ T.chiK k t) = fun t ↦
      flatStep (4 * T.pl.varpiS k * t +
        (-(4 * T.pl.varpiS k * T.pl.manStart (k + 1)) - 32 / 5)) := by
  funext t
  unfold chiK Tower.TowerData.slow Tower.TowerData.varpiS
  congr 1; ring

/-- The switch of stage `k` is `C^∞` in time. -/
theorem chiK_contDiff (k : ℕ) : ContDiff ℝ ∞ (fun t ↦ T.chiK k t) := by
  rw [T.chiK_eq_comp k]
  exact ReducedSystem.flatStep_contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Every derivative of the smooth step `flatStep` is bounded on the whole line. -/
private theorem flatStep_iteratedDeriv_bounded (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, |iteratedDeriv j flatStep x| ≤ C := by
  have hcont : Continuous (iteratedDeriv j flatStep) :=
    ReducedSystem.flatStep_contDiff.continuous_iteratedDeriv j (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 1, le_max_of_le_right zero_le_one, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp only [iteratedDeriv_zero]
      obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux x
      rw [abs_of_nonneg h0]; exact h1.trans (le_max_right _ _)
    · have hj0 : j ≠ 0 := by omega
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      have hzero : iteratedDeriv j flatStep x = 0 := by
        rcases hx with hx | hx
        · have h : flatStep =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
              ReducedSystem.flatStep_of_nonpos y (le_of_lt hy)
          rw [h.iteratedDeriv_eq j, iteratedDeriv_const, ite_eq_right hj0]
        · have h : flatStep =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
              ReducedSystem.flatStep_of_one_le y (le_of_lt hy)
          rw [h.iteratedDeriv_eq j, iteratedDeriv_const, ite_eq_right hj0]
      rw [hzero, abs_zero]; exact le_max_of_le_right zero_le_one

/-- Uniform derivative bounds for the switches: for each order `j` one constant `C` gives
`|∂_t^j chiK_k(t)| ≤ C |4 ϖ_k|^j` for every tower, stage and time. -/
theorem chiK_iteratedDeriv_le (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : TowerData g κc Pr) (k : ℕ) (t : ℝ),
    |iteratedDeriv j (fun t ↦ T.chiK k t) t| ≤ C * |4 * T.pl.varpiS k| ^ j := by
  obtain ⟨C, hC0, hC⟩ := flatStep_iteratedDeriv_bounded j
  refine ⟨C, hC0, fun T k t ↦ ?_⟩
  rw [T.chiK_eq_comp k]
  set a := 4 * T.pl.varpiS k
  set b := -(4 * T.pl.varpiS k * T.pl.manStart (k + 1)) - 32 / 5
  have hg : ContDiff ℝ j (fun z ↦ flatStep (z + b)) :=
    (ReducedSystem.flatStep_contDiff.of_le (by exact_mod_cast le_top)).comp
      (contDiff_id.add contDiff_const)
  have e1 : (fun t ↦ flatStep (a * t + b)) = fun t ↦ (fun z ↦ flatStep (z + b)) (a * t) := rfl
  rw [e1, iteratedDeriv_comp_const_mul hg a]
  have e2 : iteratedDeriv j (fun z ↦ flatStep (z + b)) = fun t ↦ iteratedDeriv j flatStep (t + b) :=
    iteratedDeriv_comp_add_const j flatStep b
  simp only [e2]
  rw [abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (pow_nonneg (abs_nonneg _) _)

/-- The base layer has centre weight 1. -/
theorem cwt_zero_eq (t : ℝ) : T.cwt 0 t = 1 := by simp [cwt]

/-- The centre weight of layer `m + 1` is the switch of stage `m`. -/
theorem cwt_succ_eq (m : ℕ) (t : ℝ) : T.cwt (m + 1) t = T.chiK m t := by simp [cwt]

/-- Uniform derivative bounds for the centre weights: `|∂_t^j cwt_m(t)| ≤ C |4 ϖ_{m-1}|^j` with one
constant `C` per order `j`. -/
theorem cwt_iteratedDeriv_le (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : TowerData g κc Pr) (m : ℕ) (t : ℝ),
    |iteratedDeriv j (fun t ↦ T.cwt m t) t| ≤ C * |4 * T.pl.varpiS (m - 1)| ^ j := by
  obtain ⟨C, hC0, hC⟩ := chiK_iteratedDeriv_le (g := g) (κc := κc) (Pr := Pr) j
  refine ⟨max C 1, le_max_of_le_left hC0, fun T m t ↦ ?_⟩
  rcases m with _ | m
  · have hconst : (fun t ↦ T.cwt 0 t) = fun _ ↦ (1 : ℝ) := funext fun t ↦ T.cwt_zero_eq t
    rw [hconst, iteratedDeriv_const]
    split_ifs with hj
    · subst hj; simp
    · simp only [abs_zero]; positivity
  · have hfun : (fun t ↦ T.cwt (m + 1) t) = fun t ↦ T.chiK m t := funext fun t ↦ T.cwt_succ_eq m t
    rw [hfun, Nat.add_sub_cancel]
    exact (hC T m t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (abs_nonneg _) _))

/-- Two towers with the same `ψ₀`, manoeuvre start and gradient at the manoeuvre start in stage `k`
have the same slow clock in stage `k`. -/
theorem slow_congr (T₁ T₂ : TowerData g κc Pr) (k : ℕ)
    (hψ : T₁.pl.psi0 (k + 1) = T₂.pl.psi0 (k + 1))
    (hms : T₁.pl.manStart (k + 1) = T₂.pl.manStart (k + 1))
    (hA : T₁.pl.Agrad k (T₁.pl.manStart (k + 1)) = T₂.pl.Agrad k (T₂.pl.manStart (k + 1))) :
    T₁.pl.slow k = T₂.pl.slow k := by
  funext t; unfold Tower.TowerData.slow; rw [hψ, hA, hms]

/-- Two towers with the same manoeuvre start and slow rate `ϖ_k` in stage `k` have the same slow
clock. -/
theorem slow_congr_of_varpiS (T₁ T₂ : TowerData g κc Pr) (k : ℕ)
    (hms : T₁.pl.manStart (k + 1) = T₂.pl.manStart (k + 1)) (hϖ : T₁.pl.varpiS k = T₂.pl.varpiS k) :
    T₁.pl.slow k = T₂.pl.slow k := by
  funext t
  have h1 : ∀ (T : TowerData g κc Pr), T.pl.slow k t =
      T.pl.varpiS k * (t - T.pl.manStart (k + 1)) := fun T ↦ rfl
  rw [h1, h1, hms, hϖ]

/-- Towers whose slow clocks agree at `t` in the stage where layer `m` is born give layer `m` the
same centre weight at `t`. -/
theorem cwt_congr_of_slow (T₁ T₂ : TowerData g κc Pr) (m : ℕ) (t : ℝ)
    (h : m ≠ 0 → T₁.pl.slow (m - 1) t = T₂.pl.slow (m - 1) t) : T₁.cwt m t = T₂.cwt m t := by
  unfold cwt chiK
  split_ifs with h0
  · rfl
  · rw [h h0]

/-- Two towers give layer `m ≥ 1` the same centre weight at `t` when both slow clocks of its birth
stage are at most `8/5` there, since both weights are then 0. -/
theorem cwt_eq_of_slow_le (T₁ T₂ : TowerData g κc Pr) (m : ℕ) (t : ℝ) (hm : m ≠ 0)
    (h₁ : T₁.pl.slow (m - 1) t ≤ 8 / 5) (h₂ : T₂.pl.slow (m - 1) t ≤ 8 / 5) :
      T₁.cwt m t = T₂.cwt m t := by
  unfold cwt chiK
  rw [ite_eq_right hm, ite_eq_right hm, ReducedSystem.flatStep_of_nonpos _ (by linarith),
      ReducedSystem.flatStep_of_nonpos _ (by linarith)]

end TowerData
end EulerBlowup.Ring.Tower
