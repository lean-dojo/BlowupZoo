/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Stage1SteerFrame
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerGlue
public import AffineCore.Skeleton.Framework.StageAux.Stage1SteerMass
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

/-!
# From a first-stage solution to the steer models

We turn a solution of the first-stage field into the abstract systems of `Stage1SteerFirst` (the
first clock unit of the steer) and `Stage1Dip` (the kick). On the first layer `bcoef = N ζ_0`, the
prescribed horizontal covector lies in `[0, sin s]` during the first clock unit and is nonpositive
during the kick, and a run starting on the growing mode `a Omega = Γ Theta` satisfies the hypotheses
of both models (`steerFirst_of_solution`, `dipHyp_of_solution`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerBridge

open Skeleton.StageAux

/-- On the first layer, `bcoef = N ζ_0`. -/
private theorem bcoef_eq_mul_zeta_fst (P : Planting 1) (x : StageState 1) :
    Readings.bcoef P x 0 = P.Nlay 0 * (Readings.zeta P x 0) 0 := rfl

/-- On the growing mode `Ω = (N / sqrt A0) Θ`, `(A0 sin s / N) Ω = Γ Θ`. -/
theorem slope_of_eigenline {A0 N s Γ Θ Ω : ℝ} (hA : 0 < A0) (hN : N ≠ 0)
    (hΓ : Real.sqrt A0 * Real.sin s = Γ) (hΩ : Ω = N / Real.sqrt A0 * Θ) :
    A0 * Real.sin s / N * Ω = Γ * Θ := by grind

/-- `A0 sin^2 s = Γ^2` when `Γ = sqrt A0 sin s`. -/
theorem rate_sq {A0 s Γ : ℝ} (hA : 0 ≤ A0) (hΓ : Real.sqrt A0 * Real.sin s = Γ) :
    A0 * Real.sin s ^ 2 = Γ ^ 2 := by grind

/-- A first-stage steer solution starting on the growing mode with `Theta < 0` satisfies the
hypotheses `SteerFirst` of the first clock unit. -/
theorem steerFirst_of_solution (pr : SteerProfiles) (P : Planting 1) (cl : StageClock)
    (F : StageFrozen) {s Γ : ℝ} (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)} {a c : ℝ}
    {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x)
    (hψa : (x a).psi = 0) (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2)
    (hA : 0 < P.A0) (hN : 0 < P.Nlay 0) (hs : 0 < Real.sin s) (hΓ : 0 < Γ)
    (hΓ2 : P.A0 * Real.sin s ^ 2 = Γ ^ 2) {t₁ : ℝ} (ht₁ : t₁ ≤ c)
    (hz : ∀ t ∈ Ioo a t₁, 0 ≤ (Readings.zeta P (x t) 0) 0 ∧
      (Readings.zeta P (x t) 0) 0 ≤ Real.sin s)
    (hΘa : (x a).Theta 0 < 0)
    (hslope : P.A0 * Real.sin s / P.Nlay 0 * (x a).Omega 0 = Γ * (x a).Theta 0) :
    Stage1SteerFirst.SteerFirst (fun t ↦ (x t).Theta 0) (fun t ↦ (x t).Omega 0)
      (fun t ↦ Readings.bcoef P (x t) 0) (P.A0 * Real.sin s / P.Nlay 0) Γ Γ a t₁ where
  cont_Theta := ((StageState.continuous_Theta 0).comp_continuousOn hsol.cont).mono
    (Icc_subset_Icc_right ht₁)
  cont_Omega := ((StageState.continuous_Omega 0).comp_continuousOn hsol.cont).mono
    (Icc_subset_Icc_right ht₁)
  deriv_Theta := fun t ht ↦
    (Stage1SteerFrame.frame_deriv pr P cl F hp hsol hψa hMa t ⟨ht.1, ht.2.trans_le ht₁⟩).2.1
  deriv_Omega := fun t ht ↦ by
    have h :=
      (Stage1SteerFrame.frame_deriv pr P cl F hp hsol hψa hMa t ⟨ht.1, ht.2.trans_le ht₁⟩).2.2
    have hb := (Stage1SteerFrame.frame pr P cl F hp hsol hψa hMa t
      ⟨ht.1.le, (ht.2.trans_le ht₁).le⟩).2.2.2.2.2.2
    rwa [← hb] at h
  a_pos := div_pos (mul_pos hA hs) hN
  rate_pos := hΓ
  b_nonneg := fun t ht ↦ by
    rw [bcoef_eq_mul_zeta_fst]
    exact mul_nonneg hN.le (hz t ht).1
  ab_le := fun t ht ↦ by
    rw [bcoef_eq_mul_zeta_fst, ← hΓ2]
    have h1 : P.A0 * Real.sin s / P.Nlay 0 * (P.Nlay 0 * (Readings.zeta P (x t) 0) 0) =
        P.A0 * Real.sin s * (Readings.zeta P (x t) 0) 0 := by
      field_simp
    rw [h1, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz t ht).2 (mul_pos hA hs).le
  Theta_init := hΘa
  slope_init := hslope
  slope_pos := hΓ
  slope_le := le_rfl

/-- At the start of the kick the first-stage solution satisfies the dip hypotheses, with normalised
slope in `[Γ/2, Γ]` and `|Theta|` between `2` and `e` times its value at `t1`. -/
theorem dipHyp_of_solution (pr : SteerProfiles) (P : Planting 1) (cl : StageClock)
    (F : StageFrozen) {s Γ : ℝ} (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)} {a c : ℝ}
    {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x)
    (hψa : (x a).psi = 0) (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2) (hN : 0 ≤ P.Nlay 0)
    {t₁ td δ : ℝ}
    (hfirst : Stage1SteerFirst.SteerFirst (fun t ↦ (x t).Theta 0) (fun t ↦ (x t).Omega 0)
      (fun t ↦ Readings.bcoef P (x t) 0) (P.A0 * Real.sin s / P.Nlay 0) Γ Γ a t₁)
    (htd : td ∈ Icc a t₁) (hτ : Γ * (td - a) = 1) (hδ : 0 < δ) (hdc : td + δ ≤ c)
    (hzd : ∀ t ∈ Icc td (td + δ), (Readings.zeta P (x t) 0) 0 ≤ 0) :
    Stage1Dip.Hyp (fun t ↦ (x t).Theta 0) (fun t ↦ (x t).Omega 0)
        (fun t ↦ Readings.bcoef P (x t) 0) (P.A0 * Real.sin s / P.Nlay 0) td δ ∧
      (Γ / 2 ≤ P.A0 * Real.sin s / P.Nlay 0 * (x td).Omega 0 / (x td).Theta 0 ∧
        P.A0 * Real.sin s / P.Nlay 0 * (x td).Omega 0 / (x td).Theta 0 ≤ Γ) ∧
      (2 * |(x a).Theta 0| ≤ |(x td).Theta 0| ∧
        |(x td).Theta 0| ≤ Real.exp 1 * |(x a).Theta 0|) := by
  have had : a ≤ td := htd.1
  have hsub : Icc td (td + δ) ⊆ Icc a c := Icc_subset_Icc had hdc
  have hsubo : Ioo td (td + δ) ⊆ Ioo a c := Ioo_subset_Ioo had hdc
  have hbc : ContinuousOn (fun t ↦ Readings.bcoef P (x t) 0) (Icc td (td + δ)) := by
    have hψc : ContinuousOn (fun t ↦ P.Nlay 0 * Real.sin (s - (x t).psi)) (Icc td (td + δ)) :=
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
        (continuousOn_const.sub (StageState.continuous_psi.comp_continuousOn
          (hsol.cont.mono hsub)))))
    refine hψc.congr fun t ht ↦ ?_
    exact (Stage1SteerFrame.frame pr P cl F hp hsol hψa hMa t (hsub ht)).2.2.2.2.2.2
  refine Stage1SteerGlue.dipHyp_of_handoff hfirst rfl htd hτ hδ
    (((StageState.continuous_Theta 0).comp_continuousOn hsol.cont).mono hsub)
    (((StageState.continuous_Omega 0).comp_continuousOn hsol.cont).mono hsub) hbc
    (fun t ht ↦ (Stage1SteerFrame.frame_deriv pr P cl F hp hsol hψa hMa t (hsubo ht)).2.1)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have h := (Stage1SteerFrame.frame_deriv pr P cl F hp hsol hψa hMa t (hsubo ht)).2.2
    have hb :=
      (Stage1SteerFrame.frame pr P cl F hp hsol hψa hMa t
          (hsub (Ioo_subset_Icc_self ht))).2.2.2.2.2.2
    rwa [← hb] at h
  · rw [bcoef_eq_mul_zeta_fst]
    have ha : 0 ≤ P.A0 * Real.sin s / P.Nlay 0 * P.Nlay 0 := mul_nonneg hfirst.a_pos.le hN
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos ha (hzd t ht)

/-- For differentiable profiles, `Zsteer` has derivative `Zdot`. -/
theorem hasDerivAt_Zsteer {pr : SteerProfiles} (hη : Differentiable ℝ pr.eta)
    (hη2 : Differentiable ℝ pr.eta2) (cl : StageClock) (F : StageFrozen) (t : ℝ) :
    HasDerivAt (StageField.Zsteer pr cl F) (StageField.Zdot pr cl F t) t := by
  have hd : Differentiable ℝ (StageField.Zsteer pr cl F) := by
    unfold StageField.Zsteer
    fun_prop
  exact (hd t).hasDerivAt

/-- With `z1 = sin s ≥ 0`, during the first clock unit of the steer `Zsteer ∈ [0, sin s]`. -/
private theorem Zsteer_mem_first {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr)
    {cl : StageClock} (hΓ : 0 < cl.Gam) (hΛ : 0 < cl.Lam) (F : StageFrozen) {s : ℝ}
    (hz1 : F.z1 = Real.sin s) (hs : 0 ≤ Real.sin s) {t : ℝ} (ht : t ≤ F.t1 + 1 / cl.Gam) :
    0 ≤ StageField.Zsteer pr cl F t ∧ StageField.Zsteer pr cl F t ≤ Real.sin s := by
  rw [Stage1SteerMass.Zsteer_eq_first h hΓ hΛ F ht, hz1]
  obtain ⟨h0, h1⟩ := h.eta_range (cl.Gam * (t - F.t1))
  constructor
  · exact mul_nonneg hs (by linarith)
  · nlinarith

/-- During the kick, `Zsteer ≤ 0`. -/
private theorem Zsteer_nonpos_dip {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr)
    {cl : StageClock} (hΓ : 0 < cl.Gam) (F : StageFrozen) (hlam : 0 ≤ F.lam) (hchi : 0 ≤ F.chi1)
    {t : ℝ} (ht : F.t1 + 1 / cl.Gam ≤ t) : StageField.Zsteer pr cl F t ≤ 0 := by
  rw [Stage1SteerMass.Zsteer_eq_dip h hΓ F ht, neg_nonpos]
  exact mul_nonneg (mul_nonneg hlam hchi) (h.eta2_nonneg _)

/-- With `z1 = sin s`, `chi1 = 1` and `0 ≤ lam ≤ lamMax`, `|Zsteer| ≤ max (sin s) (lamMax H2)` and
`Zsteer ≤ sin s`. -/
theorem Zsteer_abs_le {pr : SteerProfiles} (h : Stage1SteerMass.ProfileFacts pr) {H2 : ℝ}
    (hH2 : ∀ y : ℝ, |pr.eta2 y| ≤ H2) {cl : StageClock} (hΓ : 0 < cl.Gam) (hΛ : 0 < cl.Lam)
    (F : StageFrozen) {s lamMax : ℝ} (hz1 : F.z1 = Real.sin s) (hs : 0 ≤ Real.sin s)
    (hchi : F.chi1 = 1) (hlam : 0 ≤ F.lam) (hlamMax : F.lam ≤ lamMax) (t : ℝ) :
    |StageField.Zsteer pr cl F t| ≤ max (Real.sin s) (lamMax * H2) ∧
      StageField.Zsteer pr cl F t ≤ Real.sin s := by
  rcases le_or_gt t (F.t1 + 1 / cl.Gam) with ht | ht
  · obtain ⟨h0, h1⟩ := Zsteer_mem_first h hΓ hΛ F hz1 hs ht
    exact ⟨(abs_of_nonneg h0).trans_le (h1.trans (le_max_left _ _)), h1⟩
  · have hZ := Stage1SteerMass.Zsteer_eq_dip h hΓ F ht.le
    have hη := h.eta2_nonneg (cl.Lam * (cl.Gam * (t - F.t1) - 1))
    have hηH : pr.eta2 (cl.Lam * (cl.Gam * (t - F.t1) - 1)) ≤ H2 :=
      (le_abs_self _).trans (hH2 _)
    have hnonpos : StageField.Zsteer pr cl F t ≤ 0 := by cas
    refine ⟨?_, hnonpos.trans hs⟩
    rw [abs_of_nonpos hnonpos, hZ, hchi, mul_one, neg_neg]
    exact (mul_le_mul hlamMax hηH hη (hlam.trans hlamMax)).trans (le_max_right _ _)

/-- Along a first-stage steer solution, the horizontal covector lies in `[0, sin s]` during the
first clock unit and is nonpositive afterwards. -/
theorem zeta_fst_signs (pr : SteerProfiles) (P : Planting 1) (cl : StageClock) (F : StageFrozen)
    {s A : ℝ} (hp : P.p 0 = Mat2.unitAt s) {U : Set (StageState 1)} {a c : ℝ}
    {x : ℝ → StageState 1} (hsol : ODE.SolvesOn (StageField.field pr P cl F) U a c x)
    (hψa : (x a).psi = 0) (hMa : (x a).M 0 = ContinuousLinearMap.id ℝ R2)
    (hpf : Stage1SteerMass.ProfileFacts pr)
    (hZ : ∀ t ∈ Ioo a c, HasDerivAt (StageField.Zsteer pr cl F) (StageField.Zdot pr cl F t) t)
    (hA : A < Real.pi / 2) (hbranch : ∀ t ∈ Icc a c, |s - (x t).psi| ≤ A)
    (hΓ : 0 < cl.Gam) (hΛ : 0 < cl.Lam) (hz1 : F.z1 = Real.sin s) (ht1 : F.t1 = a)
    (hs : 0 ≤ Real.sin s) (hlam : 0 ≤ F.lam) (hchi : 0 ≤ F.chi1) :
    (∀ t ∈ Icc a c, t ≤ a + 1 / cl.Gam →
        0 ≤ (Readings.zeta P (x t) 0) 0 ∧ (Readings.zeta P (x t) 0) 0 ≤ Real.sin s) ∧
      (∀ t ∈ Icc a c, a + 1 / cl.Gam ≤ t → (Readings.zeta P (x t) 0) 0 ≤ 0) := by
  have hZa : StageField.Zsteer pr cl F a = Real.sin s := by
    have := Stage1SteerMass.Zsteer_eq_first hpf hΓ hΛ F (t := a)
      (by rw [ht1]; exact le_add_of_nonneg_right (one_div_pos.mpr hΓ).le)
    rw [this, hz1, ht1, sub_self, mul_zero, hpf.eta_zero 0 le_rfl, sub_zero, mul_one]
  have hfa := Stage1SteerFrame.frame_follow pr P cl F hp hsol hψa hMa
    ((Stage1SteerMass.continuous_Zsteer hpf cl F).continuousOn) hZ hZa hA hbranch
  refine ⟨fun t ht htle ↦ ?_, fun t ht htge ↦ ?_⟩
  · rw [(hfa t ht).2.1]
    exact Zsteer_mem_first hpf hΓ hΛ F hz1 hs (by rw [ht1]; exact htle)
  · rw [(hfa t ht).2.1]
    exact Zsteer_nonpos_dip hpf hΓ F hlam hchi (by rw [ht1]; exact htge)

end Stage1SteerBridge
end StageAux
end Skeleton
end AffineCore
