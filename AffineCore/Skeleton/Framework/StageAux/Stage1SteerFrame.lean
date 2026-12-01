/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Rigidity
import AffineCore.Skeleton.Framework.StageAux.Stage1Arcsin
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The frame of the first steer

Along a first-stage steer solution with flow map `rot psi`, the covector is `unitAt (s - psi)`, so
`acoef = A0 sin s / N`, `bcoef = N sin (s - psi)` and the control moves `psi` at the rate
`-Zdot / cos (s - psi)` (`frame`, `frame_deriv`). Starting at zero angle the horizontal covector
then follows `Zsteer`: `psi = s - arcsin Zsteer` and `ζ_1 = sqrt (1 - Zsteer^2)` (`frame_follow`),
which gives the angle bounds `frame_bounds`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerFrame

open Skeleton.StageAux

/-- Along a solution with `M = rot psi`, the covector, `acoef`, `bcoef` and the vertical component
are those of the angle `s - psi`. -/
theorem frame (pr : SteerProfiles) (P : Planting 1) (cl : StageClock) (F : StageFrozen) {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x) (hψa : (x a).psi = 0)
    (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2) :
    ∀ t ∈ Icc a c,
      (x t).M 0 = Mat2.rot (x t).psi ∧
      Readings.zeta P (x t) 0 = Mat2.unitAt (s - (x t).psi) ∧
      ‖Readings.zeta P (x t) 0‖ = 1 ∧
      (Readings.zeta P (x t) 0) 1 = Real.cos (s - (x t).psi) ∧
      StageField.topZeta2 P (x t) = Real.cos (s - (x t).psi) ∧
      Readings.acoef pr.eta P t (x t) 0 = P.A0 * Real.sin s / P.Nlay 0 ∧
      Readings.bcoef P (x t) 0 = P.Nlay 0 * Real.sin (s - (x t).psi) := by
  intro t ht
  have hM : (x t).M 0 = Mat2.rot (x t).psi :=
    Stage1Rigidity.M_eq_rot_psi_of_id pr.eta P (StageField.control pr P cl F) hsol hψa hMa t ht
  obtain ⟨ha, hb⟩ := Stage1Angles.acoef_bcoef_of_rot_psi (eta := pr.eta) t hp hM
  have hz2 := (Stage1Angles.zeta_coord hp hM).2
  exact ⟨hM, Stage1Angles.zeta_eq hp hM, Stage1Angles.norm_zeta hp hM, hz2,
    (Stage1Controls.topZeta2_one P (x t)).trans hz2, ha, hb⟩

/-- Along such a solution, `psi' = -Zdot / cos (s - psi)`, `Theta' = (A0 sin s / N) Omega` and
`Omega' = N sin (s - psi) Theta`. -/
theorem frame_deriv (pr : SteerProfiles) (P : Planting 1) (cl : StageClock)
    (F : StageFrozen) {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x) (hψa : (x a).psi = 0)
    (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2) :
    ∀ t ∈ Ioo a c,
      HasDerivAt (fun τ ↦ (x τ).psi)
        (-(StageField.Zdot pr cl F t / Real.cos (s - (x t).psi))) t ∧
      HasDerivAt (fun τ ↦ (x τ).Theta 0) (P.A0 * Real.sin s / P.Nlay 0 * (x t).Omega 0) t ∧
      HasDerivAt (fun τ ↦ (x τ).Omega 0)
        (P.Nlay 0 * Real.sin (s - (x t).psi) * (x t).Theta 0) t := by
  intro t ht
  obtain ⟨_, _, _, hz2, _, ha, hb⟩ := frame pr P cl F hp hsol hψa hMa t (Ioo_subset_Icc_self ht)
  have hd := hsol.derivAt t ht
  refine ⟨?_, ?_, ?_⟩
  · have := StageState.hasDerivAt_psi hd
    rwa [StageField.field, StageField.fieldWith_psi, Stage1Controls.control_one_eq, hz2] at this
  · have := StageState.hasDerivAt_Theta hd 0
    rwa [StageField.field, StageField.fieldWith_Theta, ha] at this
  · have := StageState.hasDerivAt_Omega hd 0
    rwa [StageField.field, StageField.fieldWith_Omega, hb] at this

/-- Inside the branch `|s - psi| ≤ A < π/2`, the horizontal covector is `Zsteer`,
`psi = s - arcsin Zsteer`, `ζ_1 = sqrt (1 - Zsteer^2)` and `bcoef = N Zsteer`. -/
theorem frame_follow (pr : SteerProfiles) (P : Planting 1) (cl : StageClock) (F : StageFrozen)
    {s A : ℝ} (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)} {a c : ℝ}
    {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x)
    (hψa : (x a).psi = 0) (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2)
    (hZc : ContinuousOn (StageField.Zsteer pr cl F) (Icc a c))
    (hZ : ∀ t ∈ Ioo a c, HasDerivAt (StageField.Zsteer pr cl F) (StageField.Zdot pr cl F t) t)
    (hZa : StageField.Zsteer pr cl F a = Real.sin s)
    (hA : A < Real.pi / 2) (hbranch : ∀ t ∈ Icc a c, |s - (x t).psi| ≤ A) :
    ∀ t ∈ Icc a c,
      Real.sin (s - (x t).psi) = StageField.Zsteer pr cl F t ∧
      (Readings.zeta P (x t) 0) 0 = StageField.Zsteer pr cl F t ∧
      (x t).psi = s - Real.arcsin (StageField.Zsteer pr cl F t) ∧
      (Readings.zeta P (x t) 0) 1 = Real.sqrt (1 - StageField.Zsteer pr cl F t ^ 2) ∧
      Readings.bcoef P (x t) 0 = P.Nlay 0 * StageField.Zsteer pr cl F t := by
  have hψc : ContinuousOn (fun τ ↦ (x τ).psi) (Icc a c) :=
    StageState.continuous_psi.comp_continuousOn hsol.cont
  have hψ := fun t ht ↦ (frame_deriv pr P cl F hp hsol hψa hMa t ht).1
  have h0 : Real.sin (s - (x a).psi) = StageField.Zsteer pr cl F a := by rw [hψa, sub_zero, hZa]
  have hcos : ∀ t ∈ Ioo a c, Real.cos (s - (x t).psi) ≠ 0 :=
    fun t ht ↦ (Stage1Arcsin.cos_sub_pos hA (hbranch t (Ioo_subset_Icc_self ht))).ne'
  have hsinZ := Stage1Arcsin.sin_sub_eq_of_control (ψ := fun τ ↦ (x τ).psi) hψc hZc hZ hcos hψ h0
  intro t ht
  have hsin := hsinZ t ht
  have hb : |s - (x t).psi| ≤ Real.pi / 2 := (hbranch t ht).trans hA.le
  obtain ⟨_, hz, _, hz2, _, _, hbco⟩ := frame pr P cl F hp hsol hψa hMa t ht
  refine ⟨hsin, ?_, Stage1Arcsin.eq_sub_arcsin_of_sin_sub_eq hsin hb, ?_, ?_⟩
  · rw [hz, (Mat2.unitAt_coord _).1, hsin]
  · rw [hz2]; exact (Stage1Arcsin.sqrt_le_cos_sub hsin hb le_rfl).1
  · rw [hbco, hsin]

/-- With `|Zsteer| ≤ cZ` and `Zsteer ≤ sin s`, the angle satisfies `|s - psi| ≤ arcsin cZ`,
`0 ≤ psi ≤ s + arcsin cZ`, and `ζ_1 ≥ sqrt (1 - cZ^2)`. -/
theorem frame_bounds (pr : SteerProfiles) (P : Planting 1) (cl : StageClock) (F : StageFrozen)
    {s A cZ : ℝ} (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)} {a c : ℝ}
    {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x)
    (hψa : (x a).psi = 0) (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2)
    (hZc : ContinuousOn (StageField.Zsteer pr cl F) (Icc a c))
    (hZ : ∀ t ∈ Ioo a c, HasDerivAt (StageField.Zsteer pr cl F) (StageField.Zdot pr cl F t) t)
    (hZa : StageField.Zsteer pr cl F a = Real.sin s)
    (hA : A < Real.pi / 2) (hbranch : ∀ t ∈ Icc a c, |s - (x t).psi| ≤ A)
    (hZb : ∀ t ∈ Icc a c, |StageField.Zsteer pr cl F t| ≤ cZ)
    (hZle : ∀ t ∈ Icc a c, StageField.Zsteer pr cl F t ≤ Real.sin s) (hs : |s| ≤ Real.pi / 2) :
    ∀ t ∈ Icc a c,
      |s - (x t).psi| ≤ Real.arcsin cZ ∧
      Real.sqrt (1 - cZ ^ 2) ≤ (Readings.zeta P (x t) 0) 1 ∧
      0 ≤ (x t).psi ∧ (x t).psi ≤ s + Real.arcsin cZ := by
  have hψc : ContinuousOn (fun τ ↦ (x τ).psi) (Icc a c) :=
    StageState.continuous_psi.comp_continuousOn hsol.cont
  have hψ := fun t ht ↦ (frame_deriv pr P cl F hp hsol hψa hMa t ht).1
  have h0 : Real.sin (s - (x a).psi) = StageField.Zsteer pr cl F a := by rw [hψa, sub_zero, hZa]
  have hw := Stage1Arcsin.steer_window_nonneg (ψ := fun τ ↦ (x τ).psi) hψc hZc hZ hψ h0 hA hbranch
    hZb hs hZle
  intro t ht
  obtain ⟨_, _, habs, hcos, h0ψ, hψle⟩ := hw t ht
  obtain ⟨_, _, _, hz2, _⟩ := frame pr P cl F hp hsol hψa hMa t ht
  refine ⟨habs, ?_, h0ψ, hψle⟩
  rw [hz2]; exact hcos

/-- In the admissible states with `|s| < π/2`, a solution from zero angle and the identity flow map
stays in a branch `|s - psi| ≤ A < π/2`. -/
theorem branch_of_Uopen (pr : SteerProfiles) (P : Planting 1) (cl : StageClock) (F : StageFrozen)
    {th : StageField.Thresholds} {s : ℝ} (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)}
    {a c : ℝ} {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x)
    (hψa : (x a).psi = 0) (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2)
    (hU : U ⊆ StageField.Uopen th P) (hz2 : 0 ≤ th.z2Lo) (hs : |s| < Real.pi / 2) :
    (∀ t ∈ Icc a c, |s - (x t).psi| < Real.pi / 2) ∧
      ∃ A, A < Real.pi / 2 ∧ ∀ t ∈ Icc a c, |s - (x t).psi| ≤ A := by
  have hg : ContinuousOn (fun τ ↦ s - (x τ).psi) (Icc a c) :=
    continuousOn_const.sub (StageState.continuous_psi.comp_continuousOn hsol.cont)
  have hcos : ∀ t ∈ Icc a c, 0 < Real.cos (s - (x t).psi) := by
    intro t ht
    obtain ⟨_, _, _, hζ2, _⟩ := frame pr P cl F hp hsol hψa hMa t ht
    have hmem := (hU (hsol.mem t ht)) 0
    rw [← hζ2]
    exact hz2.trans_lt (hmem.2.2 (by norm_num))
  have hga : |s - (x a).psi| < Real.pi / 2 := by rw [hψa, sub_zero]; exact hs
  have hstrict : ∀ t ∈ Icc a c, |s - (x t).psi| < Real.pi / 2 := by
    intro t ht
    have hgt : ContinuousOn (fun τ ↦ s - (x τ).psi) (Icc a t) := hg.mono (Icc_subset_Icc_right ht.2)
    obtain ⟨hal, har⟩ := abs_lt.mp hga
    rw [abs_lt]
    constructor
    · by_contra hle
      have hle' : s - (x t).psi ≤ -(Real.pi / 2) := not_lt.mp hle
      obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Icc' ht.1 hgt ⟨hle', hal.le⟩
      have h := hcos τ ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [show s - (x τ).psi = -(Real.pi / 2) from hτeq, Real.cos_neg, Real.cos_pi_div_two] at h
      exact lt_irrefl 0 h
    · by_contra hle
      have hle' : Real.pi / 2 ≤ s - (x t).psi := not_lt.mp hle
      obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Icc ht.1 hgt ⟨har.le, hle'⟩
      have h := hcos τ ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [show s - (x τ).psi = Real.pi / 2 from hτeq, Real.cos_pi_div_two] at h
      exact lt_irrefl 0 h
  refine ⟨hstrict, ?_⟩
  rcases le_or_gt a c with hac | hca
  · have hne : (Icc a c).Nonempty := nonempty_Icc.mpr hac
    have hcont : ContinuousOn (fun τ ↦ |s - (x τ).psi|) (Icc a c) := hg.abs
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
    exact ⟨|s - (x t₀).psi|, hstrict t₀ ht₀, fun t ht ↦ hmax ht⟩
  · exact ⟨0, by positivity, fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hca)⟩

end Stage1SteerFrame
end StageAux
end Skeleton
end AffineCore
