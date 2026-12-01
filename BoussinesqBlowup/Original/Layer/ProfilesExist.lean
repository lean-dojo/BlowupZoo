/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.Objects
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The profiles exist

The five profiles of the layer construction exist (`profiles_exist`), with the corrector bump
supported in the closed unit disc. Each comes from a smooth bump of Mathlib: the seed envelope and
the core cutoff are rescaled radial bumps, the ramp is the integral of a normalized bump on
`(0, 1)`, the corrector bump is a normalized bump, and the steering profile is `|x|^2 / 2` times a
bump equal to one on the disc of radius 2. The proof of Theorem 0.1 (`gradientBlowupAt_of_windows`)
takes its profiles from this statement.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup
namespace Layer

/-- A seed profile exists: a radial bump, equal to one on the disc of radius `1/2` and supported in
the closed disc of radius `3/4`. -/
private theorem profiles_exist_aux_seed : ∃ f : R2 → ℝ, Analysis.IsSeedProfile f := by
  have h32 : (1 : ℝ) < 3 / 2 := by norm_num
  refine ⟨fun x ↦ (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) ((2 : ℝ) • x), ?_⟩
  have hnorm2 : ∀ x : R2, ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  have hsupp : Function.support (fun x : R2 ↦
      (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) ((2 : ℝ) • x)) ⊆
      Metric.closedBall (0 : R2) (3 / 4) := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    apply hx
    have hns : (2 : ℝ) • x ∉ Function.support
        ((ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2)) := by
      rw [(ContDiffBumpBase.ofInnerProductSpace R2).support (3 / 2) h32, Metric.mem_ball,
          dist_zero_right,
        hnorm2]
      linarith [not_le.mp h]
    exact Function.notMem_support.mp hns
  have htsupp : tsupport (fun x : R2 ↦
      (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) ((2 : ℝ) • x)) ⊆
      Metric.closedBall (0 : R2) (3 / 4) :=
    closure_minimal hsupp Metric.isClosed_closedBall
  have hrad : ∀ y z : R2, ‖y‖ = ‖z‖ →
      (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) y =
        (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) z := by
    intro y z h
    simp only [ContDiffBumpBase.ofInnerProductSpace, h]
  have hn1 : ∀ x : R2, ‖(!₂[-(x 0), x 1] : R2)‖ = ‖x‖ := fun x ↦ by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hn2 : ∀ x : R2, ‖(!₂[x 0, -(x 1)] : R2)‖ = ‖x‖ := fun x ↦ by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hg : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ ((3 / 2 : ℝ), (2 : ℝ) • x)) :=
      contDiff_const.prodMk (contDiff_id.const_smul (2 : ℝ))
    exact (ContDiffBumpBase.ofInnerProductSpace R2).smooth.comp_contDiff hg
      (fun x ↦ ⟨h32, Set.mem_univ _⟩)
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : R2) (3 / 4))
      (fun x hx ↦ Function.notMem_support.mp (fun h ↦ hx (hsupp h)))
  · exact htsupp.trans (Metric.closedBall_subset_ball (by norm_num))
  · intro x
    exact ⟨((ContDiffBumpBase.ofInnerProductSpace R2).mem_Icc _ _).1,
      ((ContDiffBumpBase.ofInnerProductSpace R2).mem_Icc _ _).2⟩
  · intro x hx
    exact (ContDiffBumpBase.ofInnerProductSpace R2).eq_one (3 / 2) h32 _ (by rw [hnorm2]; linarith)
  · intro x
    exact hrad _ _ (by rw [hnorm2, hnorm2, hn1])
  · intro x
    exact hrad _ _ (by rw [hnorm2, hnorm2, hn2])

/-- A ramp profile exists: the primitive from `0` of a normalized smooth bump supported in `(0, 1)`,
whose values stay at most `2`. -/
private theorem profiles_exist_aux_ramp : ∃ w : ℝ → ℝ, IsRampProfile w := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (1 / 2 : ℝ), φ = ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ :=
    ⟨_, rfl⟩
  have hrIn : φ.rIn = 1 / 4 := by rw [hφ]
  have hrOut : φ.rOut = 1 / 2 := by rw [hφ]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = φ.normed MeasureTheory.volume := ⟨_, rfl⟩
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by rw [hg]; exact φ.contDiff_normed
  have hg_cont : Continuous g := by rw [hg]; exact φ.continuous_normed
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by rw [hg]; exact φ.nonneg_normed x
  have hg_le : ∀ x, g x ≤ 2 := fun x ↦ by
    have h := φ.normed_le_div_measure_closedBall_rIn (μ := MeasureTheory.volume) x
    rw [hrIn, Real.volume_real_closedBall (by norm_num)] at h
    rw [hg]; refine h.trans ?_; norm_num
  have hg_supp : Function.support g ⊆ Ioo 0 1 := by
    rw [hg, φ.support_normed_eq, hrOut]
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    constructor <;> [linarith [(abs_lt.1 hx).1]; linarith [(abs_lt.1 hx).2]]
  have hg_int : ∫ x, g x = 1 := by rw [hg]; exact φ.integral_normed
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s ↦ ∫ t in (0 : ℝ)..s, g t := ⟨_, rfl⟩
  have hderiv : ∀ s, HasDerivAt w (g s) s := fun s ↦ by
    rw [hw]
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hdiff : Differentiable ℝ w := fun s ↦ (hderiv s).differentiableAt
  have hderiv_eq : deriv w = g := funext fun s ↦ (hderiv s).deriv
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [contDiff_infty_iff_deriv, hderiv_eq]; exact ⟨hdiff, hg_smooth⟩
  · intro s hs
    rw [hw]
    change ∫ t in (0 : ℝ)..s, g t = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ ?_)]
    · simp
    · rw [uIcc_of_ge hs] at ht
      exact Function.notMem_support.mp fun h ↦ by linarith [(hg_supp h).1, ht.2]
  · intro s hs
    rw [hw]
    change ∫ t in (0 : ℝ)..s, g t = 1
    rw [← hg_int]
    exact intervalIntegral.integral_eq_integral_of_support_subset
      (hg_supp.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs)))
  · intro s; rw [hderiv_eq]; exact ⟨hg_nonneg s, hg_le s⟩

/-- A core cutoff exists: a smooth bump equal to one on the closed disc of radius 2 and supported in
the disc of radius 3. -/
private theorem profiles_exist_aux_core : ∃ χ : R2 → ℝ, IsCoreCutoff χ := by
  obtain ⟨f, hf⟩ : ∃ f : ContDiffBump (0 : R2), f = ⟨2, 3, by norm_num, by norm_num⟩ := ⟨_, rfl⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, fun x ↦ f.neg x, fun x hx ↦
      f.one_of_mem_closedBall ?_⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, show f.rIn = 2 by rw [hf]]; exact hx

/-- A corrector bump exists with support in the closed unit disc: a normalized smooth bump. -/
private theorem profiles_exist_aux_bump : ∃ χ : R2 → ℝ, IsCorrectorBump χ ∧
    tsupport χ ⊆ Metric.closedBall (0 : R2) 1 := by
  obtain ⟨f, hf⟩ : ∃ f : ContDiffBump (0 : R2), f = ⟨1 / 2, 1, by norm_num, by norm_num⟩ := ⟨_, rfl⟩
  refine ⟨f.normed MeasureTheory.volume,
    ⟨f.contDiff_normed, f.hasCompactSupport_normed, fun x ↦ f.normed_neg x, f.integral_normed⟩, ?_⟩
  rw [f.tsupport_normed_eq, show f.rOut = 1 by rw [hf]]

/-- A steering profile exists: `|x|^2 / 2` times a radial bump equal to one on the disc of radius 2
and supported in the closed disc of radius 3. -/
private theorem profiles_exist_aux_steer : ∃ H : R2 → ℝ, IsSteeringProfile H := by
  have h32 : (1 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨g, hgdef⟩ : ∃ g : R2 → ℝ, g = fun x ↦
      (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) ((1 / 2 : ℝ) • x) :=
    ⟨_, rfl⟩
  have hnorm : ∀ x : R2, ‖(1 / 2 : ℝ) • x‖ = 1 / 2 * ‖x‖ := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hrad : ∀ y z : R2, ‖y‖ = ‖z‖ →
      (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) y =
        (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) z := by
    intro y z h
    simp only [ContDiffBumpBase.ofInnerProductSpace, h]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ ((3 / 2 : ℝ), (1 / 2 : ℝ) • x)) :=
      contDiff_const.prodMk (contDiff_id.const_smul (1 / 2 : ℝ))
    rw [hgdef]
    exact (ContDiffBumpBase.ofInnerProductSpace R2).smooth.comp_contDiff hc (fun x ↦
        ⟨h32, Set.mem_univ _⟩)
  have hsupp : Function.support g ⊆ Metric.closedBall (0 : R2) 3 := by
    intro x hx
    rw [Function.mem_support, hgdef] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    apply hx
    have hns : (1 / 2 : ℝ) • x ∉
        Function.support ((ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2)) := by
      rw [(ContDiffBumpBase.ofInnerProductSpace R2).support (3 / 2) h32, Metric.mem_ball,
          dist_zero_right, hnorm]
      linarith [not_le.mp h]
    exact Function.notMem_support.mp hns
  have hcomp : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R2) 3)
      (fun x hx ↦ Function.notMem_support.mp (fun h ↦ hx (hsupp h)))
  refine ⟨fun x ↦ g x * (‖x‖ ^ 2 / 2),
      ⟨hsmooth.mul ((contDiff_norm_sq ℝ).div_const 2), hcomp.mul_right,
    fun x y hxy ↦ ?_, fun x hx ↦ ?_⟩⟩
  · show g x * (‖x‖ ^ 2 / 2) = g y * (‖y‖ ^ 2 / 2)
    rw [hgdef, hxy]
    change (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) ((1 / 2 : ℝ) • x) *
        (‖y‖ ^ 2 / 2) = _
    rw [hrad _ ((1 / 2 : ℝ) • y) (by rw [hnorm, hnorm, hxy])]
  · show g x * (‖x‖ ^ 2 / 2) = ‖x‖ ^ 2 / 2
    rw [hgdef]
    change (ContDiffBumpBase.ofInnerProductSpace R2).toFun (3 / 2) ((1 / 2 : ℝ) • x) *
        (‖x‖ ^ 2 / 2) = _
    rw [(ContDiffBumpBase.ofInnerProductSpace R2).eq_one (3 / 2) h32 _
        (by rw [hnorm]; linarith), one_mul]

/-- A choice of the five profiles exists, with the corrector bump supported in the closed unit
disc. -/
theorem profiles_exist : ∃ Pr : Profiles, tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1 := by
  obtain ⟨f, hf⟩ := profiles_exist_aux_seed
  obtain ⟨w, hw⟩ := profiles_exist_aux_ramp
  obtain ⟨χ0, hχ0⟩ := profiles_exist_aux_core
  obtain ⟨χc, hχc, hsupp⟩ := profiles_exist_aux_bump
  obtain ⟨H, hH⟩ := profiles_exist_aux_steer
  exact ⟨⟨f, w, χ0, χc, H, hf, hw, hχ0, hχc, hH⟩, hsupp⟩

end Layer
end BoussinesqBlowup
