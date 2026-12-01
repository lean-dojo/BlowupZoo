/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.CurlInversion.Basic
import BoussinesqBlowup.Original.Evolution.Parity
import BoussinesqBlowup.Original.Kit.MixedBounds
import BoussinesqBlowup.Original.Kit.ParamLinearOp
import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer.Hypotheses

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual.Smoothness

/-!
# The designed residual is a smooth force

Proves Lemma 7.51, the designed residual of a finished tower is a smooth force
(`exists_velocity_force`). The velocity force is recovered from `fOmega` by curl inversion
(`exists_velocity_force_of_rows`), whose data pass to the time derivatives of `fOmega`
(`evenMeanZeroData_iteratedDerivWithin_fOmega`, `curlInverse_contDiffOn_iteratedDerivWithin`). The
parity lemmas show that the designed temperature and velocity are odd and the vorticity is even
(`designed_theta_vel_odd_omega_even`, `designed_fOmega_even`). The tail threshold `NthrTail` and the
uniform time rows are in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows`, and the bound
`designed_residual_rows` on every space and time derivative of the designed residual is in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.Smoothness`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- The data of the curl inversion lemma pass to linear combinations. -/
private theorem evenMeanZeroData_smul_add_smul (R : ℝ) (G H : R2 → ℝ) (c d : ℝ)
    (hG : CurlInversion.EvenMeanZeroData R G)
    (hH : CurlInversion.EvenMeanZeroData R H) :
    CurlInversion.EvenMeanZeroData R (c • G + d • H) := by
  obtain ⟨⟨hGs, hGc, hGt⟩, hGe, hGm⟩ := hG
  obtain ⟨⟨hHs, hHc, hHt⟩, hHe, hHm⟩ := hH
  refine ⟨⟨(hGs.const_smul c).add (hHs.const_smul d), (hGc.smul_left).add (hHc.smul_left), ?_⟩,
      fun x ↦ ?_, ?_⟩
  · exact (Kit.tsupport_comb_subset G H c d).trans (Set.union_subset hGt hHt)
  · simp [Pi.add_apply, Pi.smul_apply, hGe x, hHe x]
  · have hiG : Integrable G := hGs.continuous.integrable_of_hasCompactSupport hGc
    have hiH : Integrable H := hHs.continuous.integrable_of_hasCompactSupport hHc
    change ∫ x, (c • G + d • H) x = 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hiG.const_mul c) (hiH.const_mul d), integral_const_mul,
        integral_const_mul, hGm, hHm]
    ring

/-- The time derivatives of `fOmega` have the data of the curl inversion lemma on a fixed ball. -/
private theorem evenMeanZeroData_iteratedDerivWithin_fOmega (T : TowerData κ Pr) (R₀ τ : ℝ)
    (hτ0 : 0 < τ) (hτ : τ < T.Tstar)
    (hvan : ∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, R₀ < ‖x‖ → Designed.fOmega T t x = 0)
    (hmz : ∀ t ∈ Ico 0 T.Tstar, ∫ x, Designed.fOmega T t x = 0)
    (heven : ∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, Designed.fOmega T t (-x) = Designed.fOmega T t x)
    (hj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.fOmega T z.1 z.2) (Icc 0 τ ×ˢ univ)) :
    ∀ (j : ℕ), ∀ t ∈ Icc 0 τ,
      CurlInversion.EvenMeanZeroData (R₀ + 1) (fun x ↦
        iteratedDerivWithin j (fun s ↦ Designed.fOmega T s x) (Icc 0 τ) t) := by
  have hρ : ∀ t ∈ Icc 0 τ, ∀ x : R2, R₀ + 1 / 2 ≤ ‖x‖ → Designed.fOmega T t x = 0 :=
    fun t ht x hx ↦ hvan t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩ x (by linarith)
  obtain hFj := Kit.paramLinearOp_contDiffOn_aux_Fj 0 τ (R₀ + 1 / 2) hτ0 (Designed.fOmega T) hj hρ
  have hint :=
    (Kit.integral_iteratedDerivWithin_comm 0 τ (R₀ + 1 / 2) hτ0 (Designed.fOmega T) hj hρ).2
  intro j t ht
  obtain ⟨hsm, hzero⟩ := hFj j
  have hslice : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j (fun s ↦ Designed.fOmega T s x) (Icc 0 τ) t) :=
    Kit.paramLinearOp_contDiffOn_aux_slice 0 τ (fun t y ↦
      iteratedDerivWithin j (fun s ↦ Designed.fOmega T s y) (Icc 0 τ) t)
      hsm t ht
  have hcs : HasCompactSupport (fun x ↦
      iteratedDerivWithin j (fun s ↦ Designed.fOmega T s x) (Icc 0 τ) t) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (R₀ + 1 / 2))
        (fun x hx ↦ hzero t ht x ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hts : tsupport (fun x ↦ iteratedDerivWithin j (fun s ↦ Designed.fOmega T s x) (Icc 0 τ) t) ⊆
      Metric.ball (0 : R2) (R₀ + 1) := by
    refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith : R₀ + 1 / 2 < R₀ + 1))
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hx (hzero t ht x (le_of_lt (not_le.mp h)))
  refine ⟨⟨hslice, hcs, hts⟩, fun x ↦ ?_, ?_⟩
  · exact iteratedDerivWithin_congr (f := fun s ↦ Designed.fOmega T s (-x))
        (g := fun s ↦ Designed.fOmega T s x)
      (fun s hs ↦ heven s ⟨And.left hs, lt_of_le_of_lt (And.right hs) hτ⟩ x) ht
  · show ∫ x, iteratedDerivWithin j (fun s ↦ Designed.fOmega T s x) (Icc 0 τ) t = 0
    rw [← hint j t ht]
    rw [iteratedDerivWithin_congr (f := fun s ↦ ∫ x, Designed.fOmega T s x) (g := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ hmz s ⟨And.left hs, lt_of_le_of_lt (And.right hs) hτ⟩) ht]
    exact Analysis.iteratedDerivWithin_zero_fun _ j t

/-- Time derivatives commute with a linear curl inversion acting in space. -/
theorem curlInverse_contDiffOn_iteratedDerivWithin (T : TowerData κ Pr) (R₀ : ℝ)
    (Rec : (R2 → ℝ) → (R2 → R2))
    (hlin : ∀ F₁ F₂ : R2 → ℝ, ∀ a b : ℝ, CurlInversion.EvenMeanZeroData (R₀ + 1) F₁ →
      CurlInversion.EvenMeanZeroData (R₀ + 1) F₂ →
      Rec (a • F₁ + b • F₂) = a • Rec F₁ + b • Rec F₂)
    (hsm : ∀ F : R2 → ℝ, CurlInversion.EvenMeanZeroData (R₀ + 1) F → ContDiff ℝ ∞ (Rec F))
    (hbd : ∀ k : ℕ, ∃ C : NNReal, ∀ F : R2 → ℝ, CurlInversion.EvenMeanZeroData (R₀ + 1) F →
      ∀ i : Fin 2, Analysis.cnorm k (fun x ↦ Rec F x i) ≤ C * Analysis.cnorm k F)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.Tstar)
    (hvan : ∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, R₀ < ‖x‖ → Designed.fOmega T t x = 0)
    (hmz : ∀ t ∈ Ico 0 T.Tstar, ∫ x, Designed.fOmega T t x = 0)
    (heven : ∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, Designed.fOmega T t (-x) = Designed.fOmega T t x)
    (hj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.fOmega T z.1 z.2) (Icc 0 τ ×ˢ univ))
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Rec (Designed.fOmega T z.1) z.2 i) (Icc 0 τ ×ˢ univ) ∧
    ∀ j : ℕ, ∀ t ∈ Icc 0 τ, ∀ x : R2,
      iteratedDerivWithin j (fun s ↦ Rec (Designed.fOmega T s) x i) (Icc 0 τ) t =
        Rec (fun y ↦ iteratedDerivWithin j (fun s ↦ Designed.fOmega T s y) (Icc 0 τ) t) x i := by
  have hρ : ∀ t ∈ Icc 0 τ, ∀ x : R2, R₀ + 1 / 2 ≤ ‖x‖ → Designed.fOmega T t x = 0 :=
    fun t ht x hx ↦ hvan t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩ x (by linarith)
  have key := Kit.paramLinearOp_contDiffOn (CurlInversion.EvenMeanZeroData (R₀ + 1))
      (fun G x ↦ Rec G x i)
    (fun G H c d hG hH ↦ evenMeanZeroData_smul_add_smul (R₀ + 1) G H c d hG hH)
    (fun G H c d hG hH ↦ by
      funext x
      change Rec (c • G + d • H) x i = (c • (fun x ↦ Rec G x i) + d • (fun x ↦ Rec H x i)) x
      rw [hlin G H c d hG hH]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (fun G hG ↦ contDiff_euclidean.1 (hsm G hG) i)
    (fun k ↦ by obtain ⟨C, hC⟩ := hbd k; exact ⟨C, fun G hG ↦ hC G hG i⟩)
    0 τ (R₀ + 1 / 2) (Designed.fOmega T) hj hρ
    (evenMeanZeroData_iteratedDerivWithin_fOmega T R₀ τ hτ0 hτ hvan hmz heven hj)
  exact key

/-- Rotations commute with `x ↦ -x`. -/
theorem rot_neg (a : ℝ) (x : R2) : rot a (-x) = -rot a x := by
  unfold rot
  ext i
  fin_cases i <;> simp [e] <;> ring

/-- The designed temperature and velocity are odd and the vorticity is even. -/
private theorem designed_theta_vel_odd_omega_even (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (t : ℝ)
    (ht : t ∈ Ico 0 T.Tstar) :
    (∀ x : R2, Designed.theta T t (-x) = -Designed.theta T t x) ∧
    (∀ x : R2, Designed.vel T t (-x) = -Designed.vel T t x) ∧
    (∀ x : R2, Designed.omega T t (-x) = Designed.omega T t x) := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    have h := ht.2; unfold TowerData.Tstar at h; exact (lt_ciSup_iff hbdd).1 h
  have hlay : ∀ m, 1 ≤ m → T.tIn m ≤ t → ∀ x : R2,
      T.θL m t (-x) = -T.θL m t x ∧ T.omL m t (-x) = T.omL m t x ∧ T.uL m t (-x) = -T.uL m t x := by
    intro m hm hin x
    obtain ⟨k', hk'⟩ : ∃ k', k' = max k₀ m + 1 := ⟨_, rfl⟩
    have hmk : m ≤ k' + 1 := by omega
    have hts : t < T.t (k' + 1) := lt_of_lt_of_le hk₀ (hmono (by omega))
    obtain ⟨hD, hrun⟩ := hT.run k' (by omega)
    have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
    obtain ⟨-, -, ⟨R, hKin, _, K, hS4, _, -⟩, -⟩ :=
      hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm hmk
    have hreal := hrun.realised m hm hmk R hKin t ⟨hin, hts.le⟩
    obtain ⟨hodd, heven, hu⟩ :=
      Evolution.layer_parity Pr (T.P m) R K (T.N (m - 1)) hS4 t ⟨hin, hts.le⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [(hreal (-x)).1, (hreal x).1]; exact hodd x
    · rw [(hreal (-x)).2.1, (hreal x).2.1]; exact heven x
    · rw [(hreal (-x)).2.2, (hreal x).2.2]; exact hu x
  have hχ := Pr.hχ.even
  have hΨ : ∀ y : R2, T.basePsi t (-y) = T.basePsi t y := by
    intro y
    unfold TowerData.basePsi
    rw [inner_neg_right, Real.cos_neg, rot_neg, hχ]
  have hu0f : T.uL 0 t = perpGrad (T.basePsi t) := funext fun y ↦ hT.base.u0 t ht.1 y
  have hbase : ∀ x : R2, T.θL 0 t (-x) = -T.θL 0 t x ∧ T.omL 0 t (-x) = T.omL 0 t x ∧
      T.uL 0 t (-x) = -T.uL 0 t x := by
    have huodd : ∀ y : R2, T.uL 0 t (-y) = -T.uL 0 t y := by
      intro y; rw [hu0f]; exact wf_base_aux_perpGrad_odd _ hΨ y
    intro x
    refine ⟨?_, ?_, huodd x⟩
    · rw [hT.base.theta0 t ht.1 (-x), hT.base.theta0 t ht.1 x, inner_neg_right, Real.sin_neg,
          rot_neg, hχ]
      ring
    · rw [hT.base.om0 t ht.1 (-x), hT.base.om0 t ht.1 x]
      exact Evolution.layer_parity_aux_curl_even _ huodd x
  have hHe : ∀ y : R2, Pr.H (-y) = Pr.H y := fun y ↦ Pr.hH.radial (-y) y (norm_neg y)
  have hst : ∀ x : R2, T.uSt t (-x) = -T.uSt t x ∧ T.omSt t (-x) = T.omSt t x := by
    intro x
    constructor
    · unfold TowerData.uSt; rw [wf_base_aux_perpGrad_odd _ hHe x, smul_neg]
    · unfold TowerData.omSt lap
      rw [CurlInversion.pd_neg_of_odd (CurlInversion.pd_neg_of_even hHe 0) 0 x,
        CurlInversion.pd_neg_of_odd (CurlInversion.pd_neg_of_even hHe 1) 1 x]
  have hcutθ : ∀ m (x : R2), (if T.tIn m ≤ t then T.θL m t (-x) else 0) =
      -(if T.tIn m ≤ t then T.θL m t x else 0) := by
    intro m x
    by_cases hin : T.tIn m ≤ t
    · simp only [ite_eq_left hin]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact (hbase x).1
      · exact (hlay m hpos hin x).1
    · simp only [ite_eq_right hin, neg_zero]
  have hcutω : ∀ m (x : R2), (if T.tIn m ≤ t then T.omL m t (-x) else 0) =
      (if T.tIn m ≤ t then T.omL m t x else 0) := by
    intro m x
    by_cases hin : T.tIn m ≤ t
    · simp only [ite_eq_left hin]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact (hbase x).2.1
      · exact (hlay m hpos hin x).2.1
    · simp only [ite_eq_right hin]
  have hcutu : ∀ m (x : R2), (if T.tIn m ≤ t then T.uL m t (-x) else 0) =
      -(if T.tIn m ≤ t then T.uL m t x else 0) := by
    intro m x
    by_cases hin : T.tIn m ≤ t
    · simp only [ite_eq_left hin]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; exact (hbase x).2.2
      · exact (hlay m hpos hin x).2.2
    · simp only [ite_eq_right hin, neg_zero]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · unfold Designed.theta
    rw [← tsum_neg]; exact tsum_congr (fun m ↦ hcutθ m x)
  · unfold Designed.vel
    rw [(hst x).1, neg_add, ← tsum_neg]
    congr 1
    exact tsum_congr (fun m ↦ hcutu m x)
  · unfold Designed.omega
    rw [(hst x).2]
    congr 1
    exact tsum_congr (fun m ↦ hcutω m x)

/-- The vorticity residual is even. -/
theorem designed_fOmega_even (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (t : ℝ)
    (ht : t ∈ Ico 0 T.Tstar) (x : R2) : Designed.fOmega T t (-x) = Designed.fOmega T t x := by
  obtain ⟨hθ, hv, hω⟩ := designed_theta_vel_odd_omega_even NStar Cg T hT t ht
  have hpdt : pdt (Designed.omega T) t (-x) = pdt (Designed.omega T) t x := by
    unfold pdt
    apply Filter.EventuallyEq.derivWithin_eq
    · have hm : Iio T.Tstar ∈ 𝓝[Ici (0 : ℝ)] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)
      filter_upwards [hm, self_mem_nhdsWithin] with τ hτ hτ0
      exact (designed_theta_vel_odd_omega_even NStar Cg T hT τ ⟨hτ0, hτ⟩).2.2 x
    · exact hω x
  unfold Designed.fOmega
  rw [hpdt]
  simp only [advect, hv x, PiLp.neg_apply, CurlInversion.pd_neg_of_even hω,
      CurlInversion.pd_neg_of_odd hθ]
  ring

/-- The assembly of Lemma 7.51: recovering the velocity force from `fOmega` by curl inversion gives
smooth forces `fTheta` and `fu` on `[0, Tstar)`. -/
theorem exists_velocity_force_of_rows (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (hrowsJ : ∀ j k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j (Designed.fTheta T) t) ≤ ENNReal.ofReal Φ ∧
      Analysis.cnorm k (Designed.dtj j (Designed.fOmega T) t) ≤ ENNReal.ofReal Φ) :
    ∃ fu : ℝ → R2 → R2, ∃ Rball : ℝ,
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, curl2 (fu t) x = Designed.fOmega T t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, fu t (-x) = -fu t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, Rball < ‖x‖ → fu t x = 0 ∧ Designed.fTheta T t x = 0) ∧
      SmoothForce T.Tstar (fun z : ℝ × R2 ↦ Designed.fTheta T z.1 z.2) ∧
      (∀ i : Fin 2, SmoothForce T.Tstar (fun z : ℝ × R2 ↦ fu z.1 z.2 i)) := by
  choose Φ _ hΦ using hrowsJ
  obtain ⟨R₀, hR₀, hdes⟩ := designed_residuals_smooth_supported NStar Cg Kexp hNdom hNuni T hT
  have hRpos : 0 < R₀ + 1 := by linarith
  have hvanω : ∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, R₀ < ‖x‖ → Designed.fOmega T t x = 0 :=
    fun t ht x hx ↦ ((hdes t ht).1 x hx).2.2.2
  have hmz : ∀ t ∈ Ico 0 T.Tstar, ∫ x, Designed.fOmega T t x = 0 := fun t ht ↦ (hdes t ht).2.2.2
  have heven : ∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, Designed.fOmega T t (-x) = Designed.fOmega T t x :=
    fun t ht x ↦ designed_fOmega_even NStar Cg T hT t ht x
  have hdata : ∀ t ∈ Ico 0 T.Tstar,
      CurlInversion.EvenMeanZeroData (R₀ + 1) (Designed.fOmega T t) := by
    intro t ht
    obtain ⟨hvan, -, hfωs, -⟩ := hdes t ht
    have hcs : HasCompactSupport (Designed.fOmega T t) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) R₀)
          (fun x hx ↦ (hvan x ?_).2.2.2)
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx
    have hts : tsupport (Designed.fOmega T t) ⊆ Metric.ball (0 : R2) (R₀ + 1) := by
      refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (lt_add_one R₀))
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      exact hx ((hvan x (not_le.mp h)).2.2.2)
    exact ⟨⟨hfωs, hcs, hts⟩, fun x ↦ heven t ht x, hmz t ht⟩
  obtain ⟨Rec, hlin, hprop, -, -, hbdd⟩ :=
    Layer.exists_odd_curl_inverse_interpolation (R₀ + 1) hRpos
  have hsm : ∀ F : R2 → ℝ, CurlInversion.EvenMeanZeroData (R₀ + 1) F → ContDiff ℝ ∞ (Rec F) :=
    fun F hF ↦ (hprop F hF).1.1
  have hbd : ∀ k : ℕ, ∃ C : NNReal, ∀ F : R2 → ℝ, CurlInversion.EvenMeanZeroData (R₀ + 1) F →
      ∀ i : Fin 2, Analysis.cnorm k (fun x ↦ Rec F x i) ≤ C * Analysis.cnorm k F := by
    intro k
    obtain ⟨C, hC⟩ := hbdd k
    refine ⟨C, fun F hF i ↦ ?_⟩
    have h := hC F hF i
    rwa [cnorm_eq_cm24, cnorm_eq_cm24] at h
  choose Crec hCrec using hbd
  have hforces := fun τ (hτ0 : 0 < τ) (hτ : τ < T.Tstar) ↦
      contDiffOn_designed_residuals NStar Cg hNuni T hT τ hτ0 hτ
  have hrowθ : ∀ τ : ℝ, 0 < τ → τ < T.Tstar → ∀ (j k : ℕ), ∀ t ∈ Icc 0 τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦ Designed.fTheta T s x) (Icc 0 τ) t) ≤
        ENNReal.ofReal (Φ j k) := by
    intro τ hτ0 hτ j k t ht
    have hτ' : τ < (τ + T.Tstar) / 2 := by linarith
    obtain ⟨hjθ, -⟩ := hforces ((τ + T.Tstar) / 2) (by linarith) (by linarith)
    have e : (fun x ↦ iteratedDerivWithin j (fun s ↦ Designed.fTheta T s x) (Icc 0 τ) t) =
        Designed.dtj j (Designed.fTheta T) t := by
      funext x
      exact Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt _ τ _ hτ0 hτ'
        (hjθ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ x⟩)) j t ht
    rw [e]; exact (hΦ j k t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩).1
  have hbd' : ∀ k : ℕ, ∃ C : NNReal, ∀ F : R2 → ℝ, CurlInversion.EvenMeanZeroData (R₀ + 1) F →
      ∀ i : Fin 2, Analysis.cnorm k (fun x ↦ Rec F x i) ≤ C * Analysis.cnorm k F :=
        fun k ↦ ⟨Crec k, hCrec k⟩
  have hrec := fun τ (hτ0 : 0 < τ) (hτ : τ < T.Tstar) (i : Fin 2) ↦
    curlInverse_contDiffOn_iteratedDerivWithin T R₀ Rec hlin hsm hbd' τ hτ0 hτ hvanω hmz heven
      (hforces τ hτ0 hτ).2 i
  have hrowu : ∀ (i : Fin 2) (τ : ℝ), 0 < τ → τ < T.Tstar → ∀ (j k : ℕ), ∀ t ∈ Icc 0 τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦
        Rec (Designed.fOmega T s) x i) (Icc 0 τ) t) ≤
        ENNReal.ofReal ((Crec k : ℝ) * Φ j k) := by
    intro i τ hτ0 hτ j k t ht
    have hτ' : τ < (τ + T.Tstar) / 2 := by linarith
    obtain ⟨-, hjω'⟩ := hforces ((τ + T.Tstar) / 2) (by linarith) (by linarith)
    have e1 : (fun x ↦ iteratedDerivWithin j (fun s ↦ Rec (Designed.fOmega T s) x i) (Icc 0 τ) t) =
        fun x ↦
          Rec (fun y ↦ iteratedDerivWithin j (fun s ↦ Designed.fOmega T s y) (Icc 0 τ) t) x i :=
      funext fun x ↦ (hrec τ hτ0 hτ i).2 j t ht x
    have e2 : (fun y ↦ iteratedDerivWithin j (fun s ↦ Designed.fOmega T s y) (Icc 0 τ) t) =
        Designed.dtj j (Designed.fOmega T) t := by
      funext y
      exact Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt _ τ _ hτ0 hτ'
        (hjω'.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ y⟩)) j t ht
    have hD : CurlInversion.EvenMeanZeroData (R₀ + 1) (fun y ↦
        iteratedDerivWithin j (fun s ↦ Designed.fOmega T s y) (Icc 0 τ) t) :=
      evenMeanZeroData_iteratedDerivWithin_fOmega T R₀ τ hτ0 hτ hvanω hmz heven
          (hforces τ hτ0 hτ).2 j t ht
    rw [e1]
    calc Analysis.cnorm k (fun x ↦
        Rec (fun y ↦ iteratedDerivWithin j (fun s ↦ Designed.fOmega T s y) (Icc 0 τ) t) x i)
        ≤ Crec k * Analysis.cnorm k (fun y ↦
          iteratedDerivWithin j (fun s ↦ Designed.fOmega T s y) (Icc 0 τ) t) :=
          hCrec k _ hD i
      _ ≤ Crec k * ENNReal.ofReal (Φ j k) := by
          rw [e2]; exact mul_le_mul' le_rfl (hΦ j k t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩).2
      _ = ENNReal.ofReal ((Crec k : ℝ) * Φ j k) := by
        rw [ENNReal.ofReal_mul (Crec k).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hbθ : ∀ n : ℕ, ∀ z ∈ Ico 0 T.Tstar ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ Designed.fTheta T z.1 z.2)
        (Ico 0 T.Tstar ×ˢ univ) z‖ ≤
        3 ^ n * ∑ j ∈ Finset.range (n + 1), |Φ j (n - j)| := by
    intro n z hz
    have hτ0 : 0 < (z.1 + T.Tstar) / 2 := by linarith [hz.1.1, hz.1.2]
    have hτ : (z.1 + T.Tstar) / 2 < T.Tstar := by linarith [hz.1.2]
    have hzτ : z.1 < (z.1 + T.Tstar) / 2 := by linarith [hz.1.2]
    rw [Kit.iteratedFDerivWithin_slab_congr T.Tstar _ hτ _ n z hzτ]
    exact Kit.norm_iteratedFDerivWithin_le_of_mixed 0 _ hτ0 (Designed.fTheta T)
        (hforces _ hτ0 hτ).1 Φ
      (fun j k t ht ↦ hrowθ _ hτ0 hτ j k t ht) n z ⟨⟨hz.1.1, hzτ.le⟩, mem_univ _⟩
  have hbu : ∀ (i : Fin 2) (n : ℕ), ∀ z ∈ Ico 0 T.Tstar ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ Rec (Designed.fOmega T z.1) z.2 i)
        (Ico 0 T.Tstar ×ˢ univ) z‖ ≤
        3 ^ n * ∑ j ∈ Finset.range (n + 1), |(Crec (n - j) : ℝ) * Φ j (n - j)| := by
    intro i n z hz
    have hτ0 : 0 < (z.1 + T.Tstar) / 2 := by linarith [hz.1.1, hz.1.2]
    have hτ : (z.1 + T.Tstar) / 2 < T.Tstar := by linarith [hz.1.2]
    have hzτ : z.1 < (z.1 + T.Tstar) / 2 := by linarith [hz.1.2]
    rw [Kit.iteratedFDerivWithin_slab_congr T.Tstar _ hτ _ n z hzτ]
    exact Kit.norm_iteratedFDerivWithin_le_of_mixed 0 _ hτ0 (fun t x ↦
        Rec (Designed.fOmega T t) x i)
      (hrec _ hτ0 hτ i).1 (fun j k ↦ (Crec k : ℝ) * Φ j k) (fun j k t ht ↦
        hrowu i _ hτ0 hτ j k t ht) n z
      ⟨⟨hz.1.1, hzτ.le⟩, mem_univ _⟩
  refine ⟨fun t ↦ Rec (Designed.fOmega T t), 2 * (R₀ + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x; exact (hprop _ (hdata t ht)).2.2 x
  · intro t ht x; exact (hprop _ (hdata t ht)).2.1 x
  · intro t ht x hx
    obtain ⟨⟨-, -, hsub⟩, -, -⟩ := hprop _ (hdata t ht)
    constructor
    · apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h := hsub hmem
      rw [Metric.mem_ball, dist_zero_right] at h
      linarith
    · exact ((hdes t ht).1 x (by linarith)).2.2.1
  · exact ⟨Kit.contDiffOn_Ico_of_Icc T.Tstar _ (fun τ hτ0 hτ ↦ (hforces τ hτ0 hτ).1),
      ⟨R₀, fun t ht x hx ↦ ((hdes t ht).1 x hx).2.2.1⟩, fun n ↦ ⟨_, hbθ n⟩⟩
  · intro i
    refine ⟨Kit.contDiffOn_Ico_of_Icc T.Tstar _ (fun τ hτ0 hτ ↦ (hrec τ hτ0 hτ i).1),
        ⟨2 * (R₀ + 1), fun t ht x hx ↦ ?_⟩,
      fun n ↦ ⟨_, hbu i n⟩⟩
    obtain ⟨⟨-, -, hsub⟩, -, -⟩ := hprop _ (hdata t ht)
    have hz : Rec (Designed.fOmega T t) x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h := hsub hmem
      rw [Metric.mem_ball, dist_zero_right] at h
      linarith
    change Rec (Designed.fOmega T t) x i = 0
    rw [hz]; rfl

/-- Lemma 7.51: the designed residual of a finished tower is a smooth force. There is an odd
velocity force `fu` with curl `fOmega`, and `fu` and `fTheta` vanish outside a fixed ball and are
smooth forces on `[0, Tstar)`. -/
theorem exists_velocity_force (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hNforce : ∀ β : ℝ, 0 < β → Layer.NthrForce Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hNtail : ∀ β : ℝ, 0 < β → NthrTail Pr Cg β ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∃ fu : ℝ → R2 → R2, ∃ Rball : ℝ,
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, curl2 (fu t) x = Designed.fOmega T t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, fu t (-x) = -fu t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, Rball < ‖x‖ → fu t x = 0 ∧ Designed.fTheta T t x = 0) ∧
      SmoothForce T.Tstar (fun z : ℝ × R2 ↦ Designed.fTheta T z.1 z.2) ∧
      (∀ i : Fin 2, SmoothForce T.Tstar (fun z : ℝ × R2 ↦ fu z.1 z.2 i)) := by
  exact exists_velocity_force_of_rows NStar Cg Kexp hNdom hNuni T hT
    (designed_residual_rows NStar Cg Kexp hNdom hNuni hNrate hNforce hNreg hNtail hSS hNss T hT)

end SolutionConstruction
end BoussinesqBlowup
