/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Algebra.Order.Field.GeomSum

public import EulerBlowup.StageStep.NextStage.Burnin
import CAS.CEGA
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode

/-!
# The antecedents of the rows along the run

Along a regular run the conjugation factor of a layer is the exponential of its accumulated
stretching (`conjFactor_eq_exp_imu`), and the base temperature layer is at most
`A0 (‖x‖ + dTot 0 u)` (`theta0_at_site_le`). Under the packed row hypotheses the times, the base
shear, the growth of the frequencies, the node kinematics and the steering of the run give the
schedule, size and motion parts of the row antecedents, assembled into `RowAnteRing` for each layer
`n ≤ k + 1` (`rowAnteRing_child_along_run_s_cyl_6_aux_rowAnteAt`). The same facts hold in a row
context, together with the background rows of its layer
(`pdeR_row4_interval_form_s_cyl_6_aux_rowAnteAt`, `pdeR_row4_interval_form_s_cyl_6_aux_rows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Along a regular run the conjugation factor of each layer `m ≤ k + 1` is the exponential of the
accumulated stretching of its node background: `conjFactor m s = exp (imu s)` on `[tIn m, τ]`. -/
theorem conjFactor_eq_exp_imu {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (m : ℕ) (hm : m ≤ k + 1) (τ : ℝ) (hτ : τ ∈ Icc (T'.pl.tIn m) t₁) :
    ∀ s ∈ Icc (T'.pl.tIn m) τ, T'.conjFactor m s = Real.exp ((T'.nbg m τ).imu s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hkin, -⟩ := hrun
  have htIn0 : 0 ≤ T'.pl.tIn m := hreg.tIn_nonneg m hm
  have hrad : ∀ u ∈ Icc (T'.pl.tIn m) τ, 0 < g.rad (T'.node m u) := fun u hu ↦
    conjFactor_eq_exp_imu_s_cyl_7_aux_rad_pos g _ (hreg.nodesOK m hm u ⟨hu.1, hu.2.trans hτ.2⟩)
  rcases eq_or_lt_of_le hτ.1 with heq | hlt
  · intro s hs
    have hs0 : s = T'.pl.tIn m := le_antisymm (heq ▸ hs.2) hs.1
    subst hs0
    change g.rad (T'.node m (T'.pl.tIn m)) / g.rad (T'.node m (T'.pl.tIn m)) =
      Real.exp (∫ u in (T'.pl.tIn m)..(T'.pl.tIn m), (T'.nbg m τ).mu u)
    rw [div_self (hrad _ ⟨le_rfl, hτ.1⟩).ne', intervalIntegral.integral_same, Real.exp_zero]
  have hsub : Icc (T'.pl.tIn m) τ ⊆ Icc (T'.pl.tIn m) t₁ := Icc_subset_Icc le_rfl hτ.2
  exact conjFactor_eq_exp_imu_s_cyl_7_aux_core T' m τ htIn0 hlt
    (fun u hu ↦ (hkin.nodes m hm u (hsub hu) (htIn0.trans hu.1)).mono hsub)
    ((hkin.nodes_cont m hm).mono hsub) hrad

section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- The base phase offset is at most the total drift of the centre: `|basePhaseOff v| ≤ dTot 0
v`. -/
private theorem theta0_at_site_le_aux_phaseOff (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hψ : ContinuousOn T'.pl.ψ (Icc 0 t₁))
    (hxc : ContinuousOn T'.xcDot (Icc 0 t₁)) (v : ℝ) (hv : v ∈ Icc 0 t₁) : |T'.basePhaseOff v| ≤
      T'.dTot 0 v := by
  have hξc : ContinuousOn (fun s ↦ T'.pl.xiN 0 s) (Icc 0 v) := by
    have : (fun s ↦ T'.pl.xiN 0 s) = fun s ↦ frameE2 (T'.pl.ψ s) := by rfl
    rw [this]
    have hfr : Continuous (fun θ : ℝ ↦ frameE2 θ) := by unfold frameE2; fun_prop
    exact hfr.comp_continuousOn (hψ.mono (Icc_subset_Icc_right hv.2))
  have hvc : ContinuousOn T'.xcDot (Icc 0 v) := hxc.mono (Icc_subset_Icc_right hv.2)
  have hic : ContinuousOn (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) (Icc 0 v) := hξc.inner hvc
  have hi1 : IntervalIntegrable (fun s ↦ inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)) volume 0 v :=
    (hic.mono (Set.uIcc_of_le hv.1).subset).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ ‖T'.xcDot s‖) volume 0 v :=
    (hvc.norm.mono (Set.uIcc_of_le hv.1).subset).intervalIntegrable
  unfold Tower.TowerData.basePhaseOff Tower.TowerData.dTot
  calc |∫ s in (0 : ℝ)..v, inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)| ≤ ∫ s in (0 : ℝ)..v,
        |inner ℝ (T'.pl.xiN 0 s) (T'.xcDot s)| :=
        intervalIntegral.abs_integral_le_integral_abs hv.1
    _ ≤ ∫ s in (0 : ℝ)..v, ‖T'.xcDot s‖ := by
        refine intervalIntegral.integral_mono_on hv.1 hi1.abs hi2 fun s _ ↦ ?_
        have h1 := abs_real_inner_le_norm (T'.pl.xiN 0 s) (T'.xcDot s)
        have h2 : ‖T'.pl.xiN 0 s‖ = 1 := by
          have : T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) := by simp [Tower.TowerData.xiN]
          rw [this];
              exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
        rw [h2, one_mul] at h1; exact h1

/-- The base temperature layer at time `u` is at most `A0 (‖x‖ + dTot 0 u)` in absolute value. -/
theorem theta0_at_site_le (T' : TowerData g κc Pr) {Cg : ℝ → ℝ} {b' : RingBaseParams g}
    (hB : T'.BaseOKRing Cg b')
    (t₁ : ℝ) (hψ : ContinuousOn T'.pl.ψ (Icc 0 t₁)) (hxc : ContinuousOn T'.xcDot (Icc 0 t₁))
    (u : ℝ) (hu : u ∈ Icc 0 t₁) (x : R2) :
    |T'.pl.θL 0 u x| ≤ T'.pl.base.A0 * (‖x‖ + T'.dTot 0 u) := by
  have hA0 : 1 ≤ T'.pl.base.A0 := T'.pl.base.A0_ge
  have hN0 : 0 < T'.pl.base.N0 := T'.pl.base.N0_pos
  have hphase := theta0_at_site_le_aux_phaseOff T' t₁ hψ hxc u hu
  obtain ⟨hθ0, -, -⟩ := hB.layer0 u hu.1
  have h := hθ0 (T'.xc u + x)
  rw [add_sub_cancel_left] at h
  rw [h]
  set z : ℝ :=
    T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (T'.xc u + x - T'.xc u) + T'.basePhaseOff u) with hz
  set F : ℝ := Pr.f (b'.ell0⁻¹ • (T'.xc u + x))
  have hF1 : |F| ≤ 1 := by
    have := Pr.hf.range (b'.ell0⁻¹ • (T'.xc u + x)); rw [abs_le]; constructor <;>
        linarith [this.1, this.2]
  have hz1 : |z| ≤ T'.pl.base.N0 * (‖x‖ + T'.dTot 0 u) := by
    rw [hz, abs_mul, abs_of_pos hN0, add_sub_cancel_left]
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    have h1 := abs_real_inner_le_norm (T'.pl.xiN 0 u) x
    have h2 : ‖T'.pl.xiN 0 u‖ = 1 := by
      have : T'.pl.xiN 0 u = frameE2 (T'.pl.ψ u) := by simp [Tower.TowerData.xiN]
      rw [this]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    rw [h2, one_mul] at h1
    exact (abs_add_le _ _).trans (add_le_add h1 hphase)
  have hΘ : |T'.pl.base.Theta0| = T'.pl.base.A0 / T'.pl.base.N0 := by
    unfold Tower.BaseParams.Theta0; rw [abs_neg, abs_of_pos (div_pos (by linarith) hN0)]
  have hd0 : 0 ≤ T'.dTot 0 u := le_trans (abs_nonneg _) hphase
  calc |T'.pl.base.Theta0 * Real.sin z * F| =
        |T'.pl.base.Theta0| * |Real.sin z| * |F| := by rw [abs_mul, abs_mul]
    _ ≤ (T'.pl.base.A0 / T'.pl.base.N0) * (T'.pl.base.N0 * (‖x‖ + T'.dTot 0 u)) * 1 := by
        rw [hΘ]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
            ((Real.abs_sin_le_abs).trans hz1) (by positivity)) hF1 (abs_nonneg _)
          (by positivity)
    _ = T'.pl.base.A0 * (‖x‖ + T'.dTot 0 u) := by field_simp

/-- Times of the step under the packed row hypotheses: `t k` of the run is the tower time, it is
nonnegative, at most `ts`, and the child is born at `t k`. -/
theorem rowAnteRing_child_along_run_s_cyl_6_aux_times {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) :
    T'.pl.t k = T.pl.t k ∧ 0 ≤ T'.pl.t k ∧ T'.pl.t k ≤ ts ∧ ts ≤ t₁ ∧
    T'.pl.tIn (k + 1) = T.pl.t k := by
  have hag : T.AgreesUpTo T' k := h.2.1.1
  have hSR := h.1.state.1
  have htkEq : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have ht0 : 0 ≤ T'.pl.t k := by
    rw [htkEq, ← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k)
  refine ⟨htkEq, ht0, by rw [htkEq]; exact h.2.2.2.1.1, h.2.2.2.1.2, ?_⟩
  change T'.pl.t (k + 1 - 1) = T.pl.t k
  rw [Nat.add_sub_cancel]; exact htkEq

/-- Under the packed row hypotheses the base shear satisfies `|Om0 u| ≤ 3.3 √(κc A0)` on `[0,
ts]`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_Om0all {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) :
    ∀ u ∈ Icc 0 ts, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) := by
  intro u hu
  have hk : 1 ≤ k := h.1.hk
  have hSR := h.1.state.1
  have hag : T.AgreesUpTo T' k := h.2.1.1
  rcases le_or_gt (T.pl.t k) u with hku | huk
  · exact pdeR_row4_interval_form_s_cyl_6_aux_Om0 Cn T T' k hk hag.pl hSR (fun s hs ↦
        (h.2.2.2.2.1 s hs).1.1) u ⟨hku, hu.2⟩
  · obtain ⟨-, -, -, hbase, hψΩ, -⟩ := Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hk
        hSR.t_zero hSR.t_mono
    rw [(hψΩ u huk.le).2, hbase]
    exact hSR.abs_Om0_le u ⟨hu.1, huk.le⟩

/-- Under the packed row hypotheses consecutive frequencies grow at least quadratically:
`N j ² ≤ N (j + 1)`. -/
theorem rowAnteRing_child_along_run_s_cyl_6_aux_grow {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) :
    ∀ j, 1 ≤ j → j ≤ k → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1) := by
  intro j hj hjk
  have hSR := h.1.state.1
  have hag : T.AgreesUpTo T' k := h.2.1.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag.pl hSR.t_mono
  have hNj : T'.pl.N j = T.pl.N j := (hsc j hjk).2.2.2.1
  have hNjpos : 0 < T.pl.N j := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have hN1pos : 0 < T'.pl.N (j + 1) := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have h2 : 2 * Real.log (T.pl.N j) ≤ Real.log (T'.pl.N (j + 1)) := by
    rcases Nat.lt_or_ge j k with hlt | hge
    · have hN1 : T'.pl.N (j + 1) = T.pl.N (j + 1) := (hsc (j + 1) (by omega)).2.2.2.1
      rw [hN1]; exact (hSR.S7_gauge j hj (by omega)).2.2.2
    · have hjk' : j = k := le_antisymm hjk hge
      have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      rw [hjk', hNk1]; exact h.2.2.2.2.2.1.2.1
  have e1 : T'.pl.N j ^ 2 = Real.exp (2 * Real.log (T.pl.N j)) := by
    rw [hNj, ← Real.log_rpow hNjpos, Real.exp_log (Real.rpow_pos_of_pos hNjpos _)]; norm_cast
  rw [e1, ← Real.exp_log hN1pos]
  exact Real.exp_le_exp.2 h2

/-- Under the packed row hypotheses the run has node kinematics up to `ts`. -/
theorem rowAnteRing_child_along_run_s_cyl_6_aux_kin {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) : T'.NodeKinematics k ts := by
  have hSR := h.1.state.1
  have ht0 : 0 ≤ T.pl.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k)
  exact pdeR_row4_interval_form_s_cyl_6_aux_kin_restrict T' k
      h.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.1.2
    (ht0.trans h.2.2.2.1.1)

/-- Under the packed row hypotheses the steering follows the run up to `ts` (`SteerAlongRun`). -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_steer {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) : T'.SteerAlongRun η ts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, -, -⟩ := h.2.1
  exact ⟨hsteer.1, fun t ht ↦ hsteer.2 t ⟨ht.1, ht.2.trans h.2.2.2.1.2⟩⟩

/-- Under the packed row hypotheses the layers below `n` use the operator `K` up to `ts`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_usesKAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤
        k + 1) : T'.UsesKOn K (n - 1) ts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK'⟩ := h.2.1
  exact ⟨fun j hj t ht htin y hy ↦ hK'.1 j (by omega) t ⟨ht.1, ht.2.trans h.2.2.2.1.2⟩ htin y hy,
    fun t ht y hy ↦ hK'.2 t ⟨ht.1, ht.2.trans h.2.2.2.1.2⟩ y hy⟩

/-- Frequency facts under the packed row hypotheses: the old layers keep their profiles and
frequencies, `log N j ≥ 4`, `log N` is monotone in the layer, and every `N j` is positive. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_logs {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) :
    (∀ i, i ≤ k → T'.pl.P i = T.pl.P i) ∧ (∀ i, 1 ≤ i → i ≤ k → T'.pl.N i = T.pl.N i) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → Real.log (T'.pl.N i) ≤ Real.log (T'.pl.N j)) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → 0 < T'.pl.N j) := by
  have hag : T.AgreesUpTo T' k := h.2.1.1
  have hSR := h.1.state.1
  have hk : 1 ≤ k := h.1.hk
  have hP : ∀ i, i ≤ k → T'.pl.P i = T.pl.P i := fun i hi ↦ (hag.pl.params i hi).1
  have hN : ∀ i, 1 ≤ i → i ≤ k → T'.pl.N i = T.pl.N i := by
    intro i hi1 hi
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega), ite_eq_right (by omega), hP i hi]
  have hNpos : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < T'.pl.N j := by
    intro j hj _; unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have h4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j) :=
    fun j hj hjk ↦ h.2.2.2.2.2.2 j hj hjk
  have hstep : ∀ n, 1 ≤ n → n + 1 ≤ k + 1 → Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) := by
    intro n hn1 hn
    have hl0 : 0 ≤ Real.log (T'.pl.N n) := by linarith [h4 n hn1 (by omega)]
    rcases Nat.lt_or_ge (n + 1) (k + 1) with hlt | hge
    · have h2 := (hSR.S7_gauge n hn1 (by omega)).2.2.2
      rw [hN n hn1 (by omega)] at hl0
      rw [hN n hn1 (by omega), hN (n + 1) (by omega) (by omega)]
      linarith
    · have hnk : n = k := by omega
      have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      have h2 := h.2.2.2.2.2.1.2.1
      rw [hnk] at hl0 ⊢
      rw [hN k hk le_rfl] at hl0 ⊢
      rw [hNk1]; linarith
  have hchain : ∀ d : ℕ, ∀ i, 1 ≤ i → i + d ≤ k + 1 → Real.log (T'.pl.N i) ≤
      Real.log (T'.pl.N (i + d)) := by
    intro d
    induction d with
    | zero => intro i _ _; simp
    | succ d ih =>
        intro i hi1 hid
        have h1 := ih i hi1 (by omega)
        have h2 := hstep (i + d) (by omega) (by omega)
        rw [show i + (d + 1) = i + d + 1 by omega]
        exact h1.trans h2
  refine ⟨hP, hN, h4, fun i j hi hij hjk ↦ ?_, hNpos⟩
  have := hchain (j - i) i hi (by omega)
  rwa [show i + (j - i) = j by omega] at this

/-- Under the packed row hypotheses layer `n` is born at `t (n - 1) ∈ [0, t k]`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_tInAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n)
      (hnk : n ≤ k + 1) :
    T'.pl.tIn n = T.pl.t (n - 1) ∧ 0 ≤ T.pl.t (n - 1) ∧ T.pl.t (n - 1) ≤ T.pl.t k := by
  have hag : T.AgreesUpTo T' k := h.2.1.1
  have hSR := h.1.state.1
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  refine ⟨?_, ?_, hmonoT (n - 1) k (by omega) le_rfl⟩
  · change T'.pl.t (n - 1) = T.pl.t (n - 1); exact (hag.pl.times (n - 1) (by omega)).1
  · have h0 := hmonoT 0 (n - 1) (Nat.zero_le _) (by omega); rwa [hSR.t_zero] at h0

/-- Under the packed row hypotheses the steering rate is at most `log N n` on the life of layer
`n`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_psiAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n)
      (hnk : n ≤ k + 1) :
    ∀ u ∈ Icc (T'.pl.tIn n) ts, |deriv T'.pl.ψ u| ≤ Real.log (T'.pl.N n) := by
  intro u hu
  have hag : T.AgreesUpTo T' k := h.2.1.1
  have hSR := h.1.state.1
  have hk : 1 ≤ k := h.1.hk
  obtain ⟨-, -, h4, -, -⟩ :=
    rowAnteRing_child_along_run_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h
  obtain ⟨htn, ht0n, -⟩ := rowAnteRing_child_along_run_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn
      Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h n hn1 hnk
  have hL1 : 1 ≤ Real.log (T'.pl.N n) := by linarith [h4 n hn1 hnk]
  refine le_trans ?_ hL1
  rcases le_or_gt (T.pl.t k) u with hku | huk
  · exact (h.2.2.2.2.1 u ⟨hku, hu.2⟩).1.2.1
  · obtain ⟨-, -, -, -, hψΩ, -⟩ := Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hk
        hSR.t_zero hSR.t_mono
    have heq : deriv T'.pl.ψ u = deriv T.pl.ψ u := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Iio_mem_nhds huk] with t' ht'
      exact (hψΩ t' (le_of_lt ht')).1
    rw [heq]
    have hu0 : 0 ≤ u := by have h1 := hu.1; rw [htn] at h1; linarith
    have huI : u ∈ Icc 0 (T.pl.t k) := ⟨hu0, huk.le⟩
    by_cases hd : DifferentiableAt ℝ T.pl.ψ u
    · rw [← hd.derivWithin (uniqueDiffOn_Icc (lt_of_le_of_lt hu0 huk) u huI)]
      exact hSR.S9_vel u huI
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact zero_le_one

/-- The schedule part of the row antecedents for layer `n`: `N n ≥ Nrow β`, ordered birth times,
`log N n` above the base constants, and for every older layer `i < n` the frequency size conditions
and `β i = 2^e β n`. -/
theorem rowAnteRing_child_along_run_s_cyl_6_aux_schedAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n)
      (hnk : n ≤ k + 1) :
    Nrow (T'.pl.P n).β ≤ T'.pl.N n ∧
    0 ≤ T'.pl.tIn n ∧ (∀ i, i < n → T'.pl.tIn i ≤ T'.pl.tIn n) ∧
    (2 ≤ Real.log (T'.pl.N n) ∧ T'.pl.base.N0 ≤ Real.log (T'.pl.N n) ∧
      T'.pl.base.A0 ≤ Real.log (T'.pl.N n) ∧ Real.sqrt (κc * T'.pl.base.A0) ≤ Real.log (T'.pl.N n) ∧
      b.Gbar0 ≤ Real.log (T'.pl.N n) ∧ g.r₀ ≤ Real.log (T'.pl.N n) ∧
      g.r₀⁻¹ ≤ Real.log (T'.pl.N n)) ∧
    (∀ i, 1 ≤ i → i < n → Real.exp 1 ≤ T'.pl.N i ∧ Nrow (T'.pl.P i).β ≤ T'.pl.N i ∧
      T'.pl.N i ≤ (Real.log (T'.pl.N n) / (2 * (T'.pl.P (i + 1)).β)) ^ (4 / (T'.pl.P i).β) ∧
      T'.pl.N i ^ 2 ≤ T'.pl.N (i + 1) ∧ 0 < (T'.pl.P i).β ∧ (T'.pl.P i).β ≤ 1 / 80 ∧
      ∃ e : ℕ, (T'.pl.P i).β = 2 ^ e * (T'.pl.P n).β) := by
  have hag : T.AgreesUpTo T' k := h.2.1.1
  have hβeq : (T'.pl.P (k + 1)).β = βnext := h.2.1.2.1
  have hSR := h.1.state.1
  have hk : 1 ≤ k := h.1.hk
  obtain ⟨hP, hN, h4, hmono, hNpos⟩ :=
    rowAnteRing_child_along_run_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h
  have hgrow := rowAnteRing_child_along_run_s_cyl_6_aux_grow K hK χ₀ hχ η NStar Cr Cd Cn Cε
      En Nrow Kc b T k
    βnext Λnext aPrevNext h
  obtain ⟨htn, ht0n, -⟩ := rowAnteRing_child_along_run_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn
      Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h n hn1 hnk
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hlog1 : Real.log (T.pl.N 1) ≤ Real.log (T'.pl.N n) := by grind
  obtain ⟨hbN0, hbA0, hbsq, hbG, hbrinv, hbr⟩ := h.1.basesmall
  have hbase : T'.pl.base = T.pl.base := hag.pl.base
  refine ⟨?_, by rw [htn]; exact ht0n, ?_,
      ⟨by linarith [h4 n hn1 hnk], ?_, ?_, ?_, hbG.trans hlog1,
        hbr.trans hlog1, hbrinv.trans hlog1⟩, ?_⟩
  · rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · rw [hP n (by omega), hN n hn1 (by omega)]
      exact (h.1.nrow _ (T.pl.P n).β_pos).trans (h.1.thr n hn1 (by omega))
    · have hn' : n = k + 1 := le_antisymm hnk hge
      have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      rw [hn', hβeq, hNk1]
      have hβpos : 0 < βnext := by rw [← hβeq]; exact (T'.pl.P (k + 1)).β_pos
      exact (h.1.nrow βnext hβpos).trans h.2.2.2.2.2.1.1
  · intro i hi
    rw [htn]
    change T'.pl.t (i - 1) ≤ T.pl.t (n - 1)
    rw [(hag.pl.times (i - 1) (by omega)).1]
    exact hmonoT (i - 1) (n - 1) (by omega) (by omega)
  · rw [hbase]; exact hbN0.trans hlog1
  · rw [hbase]; exact hbA0.trans hlog1
  · rw [hbase]; exact hbsq.trans hlog1
  · intro i hi1 hin
    have hik : i ≤ k := by omega
    obtain ⟨hβpos, hβle, -⟩ := hSR.beta_dyadic i k hi1 hik le_rfl
    refine ⟨?_, ?_, ?_, hgrow i hi1 hik, (T'.pl.P i).β_pos, (T'.pl.P i).β_le, ?_⟩
    · have h4i := h4 i hi1 (by omega)
      calc Real.exp 1 ≤ Real.exp (Real.log (T'.pl.N i)) := Real.exp_le_exp.2 (by linarith)
        _ = T'.pl.N i := Real.exp_log (hNpos i hi1 (by omega))
    · rw [hN i hi1 hik, hP i hik]
      exact (h.1.nrow _ hβpos).trans (h.1.thr i hi1 hik)
    · by_cases hik2 : i + 1 ≤ k
      · rw [hN i hi1 hik, hP i hik, hP (i + 1) hik2]
        have hg := (hSR.S7_gauge i hi1 hik2).2.1
        refine hg.trans ?_
        have hβ1 : 0 < (T.pl.P (i + 1)).β := (T.pl.P (i + 1)).β_pos
        have hl0 : 0 ≤ Real.log (T.pl.N (i + 1)) := by grind
        have hb0 : 0 ≤ Real.log (T.pl.N (i + 1)) / (2 * (T.pl.P (i + 1)).β) :=
          div_nonneg hl0 (by positivity)
        refine Real.rpow_le_rpow hb0 ?_ (div_nonneg (by norm_num) hβpos.le)
        have hm' := hmono (i + 1) n (by omega) (by omega) hnk
        rw [hN (i + 1) (by omega) hik2] at hm'
        exact div_le_div_of_nonneg_right hm' (by positivity)
      · have hik' : i = k := by omega
        have hn' : n = k + 1 := by omega
        have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
        rw [hik', hn', hN k hk le_rfl, hP k le_rfl, hNk1]
        exact h.2.2.2.2.2.1.2.2.2.2.1
    · rcases Nat.lt_or_ge n (k + 1) with hlt | hge
      · obtain ⟨-, -, e, he⟩ := hSR.beta_dyadic i n hi1 (by omega) (by omega)
        exact ⟨e, by rw [hP i hik, hP n (by omega)]; exact he⟩
      · have hn' : n = k + 1 := le_antisymm hnk hge
        obtain ⟨-, -, e, he⟩ := hSR.beta_dyadic i k hi1 hik le_rfl
        rw [hn', hP i hik, hβeq]
        rcases h.1.beta with hb | hb
        · exact ⟨e, by rw [he, hb]⟩
        · exact ⟨e + 1, by rw [he, hb, pow_succ]; ring⟩

/-- Under the packed row hypotheses every layer satisfies the explicit absorption condition
`AbsExplicitRing` with the letter `Cn`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_absAll {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) :
    ∀ j, 1 ≤ j → j ≤ k + 1 → AbsExplicitRing (T'.pl.P j).β (Cn (T'.pl.P j).β) (T'.pl.N j) Kc := by
  intro j hj hjk
  have hag : T.AgreesUpTo T' k := h.2.1.1
  rcases Nat.lt_or_ge j (k + 1) with hlt | hge
  · have hjk' : j ≤ k := by omega
    obtain ⟨-, hAbs, -⟩ := h.1.absRing j hj hjk'
    have hPj : T'.pl.P j = T.pl.P j := (hag.pl.params j hjk').1
    have hNj : T'.pl.N j = T.pl.N j := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega), ite_eq_right (by omega), hPj]
    rw [hPj, hNj]; exact hAbs
  · have hj' : j = k + 1 := le_antisymm hjk hge
    rw [hj']
    have hβ' : (T'.pl.P (k + 1)).β = βnext := h.2.1.2.1
    have hβn0 : 0 < βnext := by rw [← hβ']; exact (T'.pl.P (k + 1)).β_pos
    have hβn80 : βnext ≤ 1 / 80 := by rw [← hβ']; exact (T'.pl.P (k + 1)).β_le
    have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
    have hCr0 : 0 < Cr βnext := by
      have h1 := h.1.cg βnext hβn0 hβn80
      have : 0 < 8 / βnext := by positivity
      linarith
    have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (h.1.cn βnext)
    have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
      ((h.1.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact h.2.2.2.2.2.1.1)
    obtain ⟨-, hAbs⟩ := nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS
    rw [hβ']; exact hAbs

/-- Under the packed row hypotheses every layer has `gaugeL Cn j ≤ N j ^ (β / 4)`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_SLall {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) :
    ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
  intro j hj hjk
  have hNpos : 0 < T'.pl.N j := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn j (by omega)]
  exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNpos
      (rowAnteRing_child_along_run_s_cyl_6_aux_absAll K hK χ₀ hχ η NStar Cr
    Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext h j hj hjk)

/-- The older layer fields `θL i u` and `omL i u` are supported in the ball of radius `R₀`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_suppAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k + 1)
    (hsz : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts) :
    ∀ i, 1 ≤ i → i < n → ∀ u ∈ Icc (T'.pl.tIn n) ts,
      tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
        Metric.closedBall (0 : R2) g.R₀ := by
  have hag : T.AgreesUpTo T' k := h.2.1.1
  have hSR := h.1.state.1
  have hk : 1 ≤ k := h.1.hk
  have hcar := h.2.2.2.2.1 ts ⟨h.2.2.2.1.1, le_rfl⟩
  have hkg := h.1.kgeom
  have hR0 := g.R₀_pos
  obtain ⟨_, _, h4, -, hNpos⟩ :=
    rowAnteRing_child_along_run_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h
  have hAbs := rowAnteRing_child_along_run_s_cyl_6_aux_absAll K hK χ₀ hχ η NStar Cr Cd Cn Cε
      En Nrow Kc b T k
    βnext Λnext aPrevNext h
  obtain ⟨htn, ht0n, -⟩ := rowAnteRing_child_along_run_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn
      Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h n hn1 hnk
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hscale : ∀ j, 1 ≤ j → j ≤ k + 1 →
      T'.pl.N j ^ (-(2 * (T'.pl.P j).β)) * Real.log (T'.pl.N j) ^ Cn (T'.pl.P j).β ≤ g.R₀ / 20 ∧
      1 ≤ T'.pl.N j := by
    intro j hj hjk
    refine ⟨pdeR_row4_interval_form_s_cyl_6_aux_abs0 hkg.2 _ _ _ (hAbs j hj hjk), ?_⟩
    have h4j := h4 j hj hjk
    have : 0 ≤ Real.log (T'.pl.N j) := by linarith
    rwa [Real.log_nonneg_iff (hNpos j hj hjk)] at this
  have hnodeRel : ∀ j, 1 ≤ j → j ≤ k → ∀ u ∈ Icc (T'.pl.tIn j) ts, ‖T'.nodeRel j u‖ ≤ g.R₀ / 2 := by
    intro j hj hjk u hu
    have hd := (hcar.2.1 j hj hjk).dist u hu
    have h1 := (hscale j hj (by omega)).1
    have hg : T'.gaugeL Cn j = Real.log (T'.pl.N j) ^ Cn (T'.pl.P j).β :=
      pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn j (by omega)
    have hβj : T'.betaL j = (T'.pl.P j).β := rfl
    rw [hβj, hg] at hd
    have hNj : 1 ≤ T'.pl.N j := (hscale j hj (by omega)).2
    have hβb : (T'.pl.P j).β ≤ 1 / 80 := (T'.pl.P j).β_le
    have h2 : T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) ≤ T'.pl.N j ^ (-(2 * (T'.pl.P j).β)) :=
      Real.rpow_le_rpow_of_exponent_le hNj (by linarith)
    have hlog : 0 ≤ Real.log (T'.pl.N j) ^ Cn (T'.pl.P j).β :=
      Real.rpow_nonneg (Real.log_nonneg hNj) _
    nlinarith [mul_le_mul_of_nonneg_right h2 hlog]
  have hn' : n - 1 + 1 = n := by omega
  have key := layer_tsupport_ring K hK χ₀ hχ (hχ.supp.trans Metric.ball_subset_closedBall)
      T' Cr (n - 1) ts
    (fun i hi him ↦ hsz i hi (by omega)) (fun i him ↦ ?_) (fun i him u hu ↦ ?_) (fun i hi him ↦ ?_)
  · intro i hi hin u hu
    rw [hn'] at key
    exact key i hi hin u hu
  · rw [hn', htn]
    change T'.pl.t (i - 1) ≤ T.pl.t (n - 1)
    rw [(hag.pl.times (i - 1) (by omega)).1]
    exact hmonoT (i - 1) (n - 1) (by omega) (by omega)
  · rw [hn', htn] at hu
    have hu0 : u ∈ Icc 0 ts := ⟨ht0n.trans hu.1, hu.2⟩
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]
      have hd := hcar.2.2.2.2.1.dist u hu0
      have h1 := (hscale 1 le_rfl (by omega)).1
      have hβ1 : T'.betaL 1 = (T'.pl.P 1).β := rfl
      have hg : T'.gaugeL Cn 1 = Real.log (T'.pl.N 1) ^ Cn (T'.pl.P 1).β :=
        pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero
      rw [hβ1, hg] at hd
      have hN1 : 1 ≤ T'.pl.N 1 := (hscale 1 le_rfl (by omega)).2
      have hβb : (T'.pl.P 1).β ≤ 1 / 80 := (T'.pl.P 1).β_le
      have h2 : T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) ≤ T'.pl.N 1 ^ (-(2 * (T'.pl.P 1).β)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hlog : 0 ≤ Real.log (T'.pl.N 1) ^ Cn (T'.pl.P 1).β :=
        Real.rpow_nonneg (Real.log_nonneg hN1) _
      nlinarith [mul_le_mul_of_nonneg_right h2 hlog]
    · have hik : i ≤ k := by omega
      have htIni : T'.pl.tIn i ≤ u := by
        change T'.pl.t (i - 1) ≤ u
        rw [(hag.pl.times (i - 1) (by omega)).1]
        exact (hmonoT (i - 1) (n - 1) (by omega) (by omega)).trans hu.1
      exact hnodeRel i hpos hik u ⟨htIni, hu.2⟩
  · have hik : i ≤ k := by omega
    obtain ⟨R0, _, -, Kc0, hRH0, -⟩ := hpde i hi (by omega)
    have hG := hRH0.gauge
    have hPN : (T'.pl.P i).N = T'.pl.N i := by simp [Tower.TowerData.N, show i ≠ 0 by omega]
    have hγ : (T'.pl.P i).gammaStar ≤ (T'.pl.P i).gauge (Cr (T'.pl.P i).β) := hG.gammaStar
    have hNe : Real.exp 1 ≤ (T'.pl.P i).N := hG.N_ge
    have hNpos' : 0 < (T'.pl.P i).N := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hlog1 : 1 ≤ Real.log ((T'.pl.P i).N) := (Real.le_log_iff_exp_le hNpos').2 hNe
    have hCrCn : Cr (T'.pl.P i).β ≤ Cn (T'.pl.P i).β := h.1.cn _
    have hgg : (T'.pl.P i).gauge (Cr (T'.pl.P i).β) ≤ (T'.pl.P i).gauge (Cn (T'.pl.P i).β) := by
      unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog1 hCrCn
    have h1 := (hscale i hi (by omega)).1
    rw [← hPN] at h1
    have hell : (T'.pl.P i).ell = (T'.pl.P i).N ^ (-(2 * (T'.pl.P i).β)) := rfl
    have hell0 : 0 ≤ (T'.pl.P i).ell := by rw [hell]; exact Real.rpow_nonneg hNpos'.le _
    calc (T'.pl.P i).gammaStar * (T'.pl.P i).ell ≤
          (T'.pl.P i).gauge (Cn (T'.pl.P i).β) * (T'.pl.P i).ell :=
          mul_le_mul_of_nonneg_right (hγ.trans hgg) hell0
      _ = (T'.pl.P i).N ^ (-(2 * (T'.pl.P i).β)) * Real.log ((T'.pl.P i).N) ^ Cn (T'.pl.P i).β := by
          unfold Layer.LayerParams.gauge; rw [hell, mul_comm]
      _ ≤ g.R₀ / 2 := by linarith

/-- The size part of the row antecedents: the older layers have flat amplitude at least 1, support
in the `R₀` ball, smooth fields, and `C^k'` norms of `θL i` and `omL i` bounded by the explicit size
constants times `N i ^ k'`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_sizesAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k + 1)
    (hsz : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts) :
    ∀ i, 1 ≤ i → i < n → ∀ u ∈ Icc (T'.pl.tIn n) ts,
      1 ≤ (T'.nbg i u).Aflat ∧
      tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
        Metric.closedBall (0 : R2) g.R₀ ∧
      ContDiff ℝ ∞ (T'.pl.omL i u) ∧ ContDiff ℝ ∞ (T'.pl.θL i u) ∧
      ∀ k' ≤ (T'.pl.P n).m0 + 2 + ((T'.pl.P n).M + 1) * (2 * (T'.pl.P n).M + 2),
        Analysis.cnorm k' (T'.pl.θL i u) ≤ ENNReal.ofReal
          (CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
              Real.log (T'.pl.N i) ^ CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
            (T'.pl.P i).thetaPark * T'.pl.N i ^ (k' : ℝ)) ∧
        Analysis.cnorm k' (T'.pl.omL i u) ≤ ENNReal.ofReal
          (CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
              Real.log (T'.pl.N i) ^ CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
            (T'.nbg i u).nu κc (T'.pl.N i) * (T'.pl.P i).thetaPark * T'.pl.N i ^ (k' : ℝ)) := by
  have hag : T.AgreesUpTo T' k := h.2.1.1
  have hSR := h.1.state.1
  have hsupp := rowAnteRing_child_along_run_s_cyl_6_aux_suppAt K hK χ₀ hχ η NStar Cr Cd Cn Cε
      En Nrow Kc b T k
    βnext Λnext aPrevNext h n hn1 hnk hsz hpde
  obtain ⟨htn, -, -⟩ := rowAnteRing_child_along_run_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn Cε
      En Nrow Kc b T k
    βnext Λnext aPrevNext h n hn1 hnk
  intro i hi hin u hu
  have hik : i ≤ k := by omega
  have htIn_le : T'.pl.tIn i ≤ T'.pl.tIn n := by
    change T'.pl.t (i - 1) ≤ T'.pl.tIn n
    rw [(hag.pl.times (i - 1) (by omega)).1, htn]
    exact hSR.t_mono.monotoneOn (by simp; omega) (by simp; omega) (by omega)
  have hu' : u ∈ Icc (T'.pl.tIn i) ts := ⟨htIn_le.trans hu.1, hu.2⟩
  obtain ⟨R0, _, -, Kc0, hRH0, -⟩ := hpde i hi hin
  obtain ⟨R, _, tv, hout, -, -, hθ, hω, -, hsm⟩ := hsz i hi hin
  have hPN : (T'.pl.P i).N = T'.pl.N i := by simp [Tower.TowerData.N, show i ≠ 0 by omega]
  have huB : u ∈ Icc (T'.nbg i ts).tIn (T'.nbg i ts).τ := hu'
  have hA1 : 1 ≤ (T'.nbg i u).Aflat := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_Aflat_horizon T' i u ts hu'.1 (hu'.1.trans hu'.2)]
    exact hRH0.gauge.Aflat.1
  have hnu : (T'.nbg i u).nu κc (T'.pl.N i) = (T'.nbg i ts).nu κc (T'.pl.N i) := by
    unfold Layer.Background.nu
    rw [pdeR_row4_interval_form_s_cyl_6_aux_Aflat_horizon T' i u ts hu'.1 (hu'.1.trans hu'.2)]
  have hθfun : T'.pl.θL i u = fun x ↦
      Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) u (x + (-T'.nodeRel i u)) := by
    funext x; rw [hθ u hu' x, sub_eq_add_neg]
  have hωfun : T'.pl.omL i u = fun x ↦
      Layer.omegaLayerR Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ u (x + (-T'.nodeRel i u)) := by
    funext x; rw [hω u hu' x, sub_eq_add_neg]
  obtain ⟨hsmγ, hsmω, -⟩ := hsm u hu'
  refine ⟨hA1, (hsupp i hi hin u hu).1, (hsupp i hi hin u hu).2, ?_, ?_, fun k' _ ↦ ⟨?_, ?_⟩⟩
  · rw [hωfun]; exact hsmω.comp ((contDiff_id).add contDiff_const)
  · rw [hθfun]; exact hsmγ.comp ((contDiff_id).add contDiff_const)
  · have hb := hout.size_gam k' u huB
    rw [hPN] at hb
    rw [hθfun]
    exact pdeR_row4_interval_form_s_cyl_6_aux_cnorm_translate' hb _
  · have hb := hout.size_om k' u huB
    rw [hPN] at hb
    rw [hωfun, hnu]
    exact pdeR_row4_interval_form_s_cyl_6_aux_cnorm_translate' hb _

/-- The motion part of the row antecedents: the node of layer `n` stays within
`N n ^ (-2 + 2β) gaugeL Cn n` of the centre, the centre and the node stay in the `R₀ / 4` ball,
`xcDot` is continuous, and the total drift is at most `N 1 ^ (-2 + 2 betaL 1) gaugeL Cn 1`. -/
private theorem rowAnteRing_child_along_run_s_cyl_6_aux_motionAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n)
      (hnk : n ≤ k + 1) :
    (∀ j, 1 ≤ j → j < n → T'.Lnode Cn j (T'.pl.tIn j) ts) ∧ T'.Lnode0 Cn 0 ts ∧
    (∀ u ∈ Icc (T'.pl.tIn n) ts, ‖T'.nodeRel n u‖ ≤
      T'.pl.N n ^ (-2 + 2 * (T'.pl.P n).β) * T'.gaugeL Cn n) ∧
    (∀ u ∈ Icc 0 ts, ‖T'.xc u‖ ≤ g.R₀ / 4) ∧
    (∀ u ∈ Icc (T'.pl.tIn n) ts, ‖T'.node n u‖ ≤ g.R₀ / 4) ∧
    ContinuousOn T'.xcDot (Icc 0 ts) ∧
    (∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) := by
  have hk : 1 ≤ k := h.1.hk
  have hkg := h.1.kgeom
  have hR0 := g.R₀_pos
  obtain ⟨_, _, _, -, -⟩ :=
    rowAnteRing_child_along_run_s_cyl_6_aux_times K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h
  obtain ⟨_, _, h4, -, hNpos⟩ :=
    rowAnteRing_child_along_run_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h
  have hAbs := rowAnteRing_child_along_run_s_cyl_6_aux_absAll K hK χ₀ hχ η NStar Cr Cd Cn Cε
      En Nrow Kc b T k
    βnext Λnext aPrevNext h
  have hkin := rowAnteRing_child_along_run_s_cyl_6_aux_kin K hK χ₀ hχ η NStar Cr Cd Cn Cε
      En Nrow Kc b T k
    βnext Λnext aPrevNext h
  obtain ⟨htn, ht0n, -⟩ := rowAnteRing_child_along_run_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn
      Cε En Nrow Kc b T k
    βnext Λnext aPrevNext h n hn1 hnk
  have hcar := h.2.2.2.2.1 ts ⟨h.2.2.2.1.1, le_rfl⟩
  have hx0 : T'.xc 0 = 0 := h.2.2.1.xc_zero
  have hsite := chainR_burnin_aux_site T' k ts hkin hx0
  have hdTts : T'.dTot 0 ts ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
    hcar.2.2.2.2.2.2.1
  have hdT : ∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
    fun u hu ↦ ((hsite u hu).2).trans hdTts
  have hscale : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j ≤
      g.R₀ / 20 := by
    intro j hj hjk
    have h1 := pdeR_row4_interval_form_s_cyl_6_aux_abs0 hkg.2 _ _ _ (hAbs j hj hjk)
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn j (by omega)]
    have hNj : 1 ≤ T'.pl.N j := by
      have h4j := h4 j hj hjk
      have : 0 ≤ Real.log (T'.pl.N j) := by linarith
      rwa [Real.log_nonneg_iff (hNpos j hj hjk)] at this
    have hβb : (T'.pl.P j).β ≤ 1 / 80 := (T'.pl.P j).β_le
    have h2 : T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) ≤ T'.pl.N j ^ (-(2 * (T'.pl.P j).β)) :=
      Real.rpow_le_rpow_of_exponent_le hNj (by linarith)
    have hlog : 0 ≤ Real.log (T'.pl.N j) ^ Cn (T'.pl.P j).β :=
      Real.rpow_nonneg (Real.log_nonneg hNj) _
    nlinarith [mul_le_mul_of_nonneg_right h2 hlog]
  have hdist : ∀ u ∈ Icc (T'.pl.tIn n) ts,
      ‖T'.nodeRel n u‖ ≤ T'.pl.N n ^ (-2 + 2 * (T'.pl.P n).β) * T'.gaugeL Cn n := by
    intro u hu
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · exact (hcar.2.1 n hn1 (by omega)).dist u hu
    · have hn' : n = k + 1 := le_antisymm hnk hge
      rw [hn'] at hu ⊢
      exact hcar.2.2.1 u hu
  have hR1 := hscale 1 le_rfl (by omega)
  have hβ1 : T'.betaL 1 = (T'.pl.P 1).β := rfl
  refine ⟨fun j hj hjn ↦ hcar.2.1 j hj (by omega), hcar.2.2.2.2.1, hdist, fun u hu ↦ ?_, fun u hu ↦
      ?_, hkin.centre_cont, hdT⟩
  · have h1 := (hsite u hu).1.trans (hdT u hu)
    rw [hβ1] at h1
    linarith
  · have hu0 : 0 ≤ u := by have h1 := hu.1; rw [htn] at h1; linarith
    have e : T'.node n u = T'.xc u + T'.nodeRel n u := by unfold TowerData.nodeRel; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (hsite u ⟨hu0, hu.2⟩).1.trans (hdT u ⟨hu0, hu.2⟩)
    rw [hβ1] at h1
    have h2 := (hdist u hu).trans (hscale n hn1 hnk)
    linarith

/-- The row antecedents `RowAnteRing` of layer `n ≤ k + 1` at time `ts`, assembled from the packed
row hypotheses and the PDE rows of the layers below `n`. -/
theorem rowAnteRing_child_along_run_s_cyl_6_aux_rowAnteAt {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (h : (HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext ∧
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ ∧
      T'.BaseOKRing Cn b ∧
      ts ∈ Icc (T.pl.t k) t₁ ∧ (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) ∧
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)))) (n : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k + 1)
    (hsz : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts) :
    T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k n ts := by
  obtain ⟨hnrow, htIn0, htInmono, ⟨hL2, hbN0, hbA0, hbsq, hbG, hbr, hbrinv⟩, hsched⟩ :=
    rowAnteRing_child_along_run_s_cyl_6_aux_schedAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext h n hn1 hnk
  obtain ⟨hLn, hLn0, hdist, hxc, hnode, hcont, hdT⟩ :=
    rowAnteRing_child_along_run_s_cyl_6_aux_motionAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext h n hn1 hnk
  have hSL := rowAnteRing_child_along_run_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε
      En Nrow Kc b T k
    βnext Λnext aPrevNext h
  unfold TowerData.RowAnteRing
  refine ⟨hn1, h.2.2.1, hnrow, (T'.pl.P n).β_pos, (T'.pl.P n).β_le, htIn0, htInmono,
    ⟨hL2, hbN0, hbA0, hbsq, hbG, hbr, hbrinv, fun u hu ↦ ?_⟩, ?_, ?_, ?_, ?_, hsched, hnk, ?_,
      hLn, hLn0, hdist,
    h.1.cn, fun j hj hjn ↦ hSL j hj (hjn.trans hnk), hxc, hnode, hcont, hdT⟩
  · exact rowAnteRing_child_along_run_s_cyl_6_aux_Om0all K hK χ₀ hχ η NStar Cr Cd Cn Cε
        En Nrow Kc b T k
      βnext Λnext aPrevNext h u ⟨htIn0.trans hu.1, hu.2⟩
  · exact rowAnteRing_child_along_run_s_cyl_6_aux_psiAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b
        T k βnext Λnext aPrevNext h n hn1 hnk
  · exact rowAnteRing_child_along_run_s_cyl_6_aux_steer K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b
        T k βnext Λnext aPrevNext h
  · exact rowAnteRing_child_along_run_s_cyl_6_aux_sizesAt K hK χ₀ hχ η NStar Cr Cd Cn Cε
        En Nrow Kc b T k
      βnext Λnext aPrevNext h n hn1 hnk hsz hpde
  · exact rowAnteRing_child_along_run_s_cyl_6_aux_usesKAt K hK χ₀ hχ η NStar Cr Cd Cn Cε
        En Nrow Kc b T k
      βnext Λnext aPrevNext h n hn1 hnk
  · exact rowAnteRing_child_along_run_s_cyl_6_aux_kin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T
        k βnext Λnext aPrevNext h

/-- In a row context every layer has `gaugeL Cn j ≤ N j ^ (β / 4)`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_SLall
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) :=
  rowAnteRing_child_along_run_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext
    ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩

/-- In a row context the base shear satisfies `|Om0 u| ≤ 3.3 √(κc A0)` on `[0, ts]`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_Om0all
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    ∀ u ∈ Icc 0 ts, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (κc * T'.pl.base.A0) :=
  rowAnteRing_child_along_run_s_cyl_6_aux_Om0all K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext
    ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩

/-- The frequency facts of `rowAnteRing_child_along_run_s_cyl_6_aux_logs` in a row context. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_logs
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    (∀ i, i ≤ k → T'.pl.P i = T.pl.P i) ∧ (∀ i, 1 ≤ i → i ≤ k → T'.pl.N i = T.pl.N i) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → Real.log (T'.pl.N i) ≤ Real.log (T'.pl.N j)) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → 0 < T'.pl.N j) :=
  rowAnteRing_child_along_run_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
    Λnext aPrevNext
    ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩

/-- In a row context layer `n` is born at `t (n - 1) ∈ [0, t k]`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_tInAt
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k + 1) :
    T'.pl.tIn n = T.pl.t (n - 1) ∧ 0 ≤ T.pl.t (n - 1) ∧ T.pl.t (n - 1) ≤ T.pl.t k :=
  rowAnteRing_child_along_run_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
    βnext Λnext aPrevNext
    ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩ n hn1 hnk

/-- The motion part of the row antecedents in a row context. -/
private theorem pdeR_row4_interval_form_s_cyl_6_aux_motionAt
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k + 1) :
    (∀ j, 1 ≤ j → j < n → T'.Lnode Cn j (T'.pl.tIn j) ts) ∧ T'.Lnode0 Cn 0 ts ∧
    (∀ u ∈ Icc (T'.pl.tIn n) ts, ‖T'.nodeRel n u‖ ≤
      T'.pl.N n ^ (-2 + 2 * (T'.pl.P n).β) * T'.gaugeL Cn n) ∧
    (∀ u ∈ Icc 0 ts, ‖T'.xc u‖ ≤ g.R₀ / 4) ∧
    (∀ u ∈ Icc (T'.pl.tIn n) ts, ‖T'.node n u‖ ≤ g.R₀ / 4) ∧
    ContinuousOn T'.xcDot (Icc 0 ts) ∧
    (∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) :=
  rowAnteRing_child_along_run_s_cyl_6_aux_motionAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b
    T k βnext Λnext
    aPrevNext ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩ n hn1 hnk

/-- The row antecedents of layer `n` in a row context, given the PDE rows of the layers below. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_rowAnteAt
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k + 1)
    (hsz : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hpde : ∀ j, 1 ≤ j → j < n → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts) :
    T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k n ts :=
  rowAnteRing_child_along_run_s_cyl_6_aux_rowAnteAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b
    T k βnext Λnext
    aPrevNext ⟨h.hyps, h.run, h.baseRun, h.ts_mem, h.carried, h.lamAdm, h.logN4⟩ n hn1 hnk hsz hpde

/-- The row antecedents of the layer `m` of the row context itself. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_rowAnteSelf
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m) :
    T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k m ts :=
  pdeR_row4_interval_form_s_cyl_6_aux_rowAnteAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
    Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    m hm1 (h.hm.trans (Nat.le_succ k)) (fun j hj hjm ↦ (h.lower.1 j hj hjm).2.2) (fun j hj hjm ↦
      (h.lower.1 j hj hjm).1)

/-- The ball of radius 2 lies in the half-plane `halfPlaneN` around the node centre of layer `m`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_hgeo
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m) :
    ∀ u ∈ Icc (T'.pl.tIn m) ts, Metric.ball (0 : R2) 2 ⊆
      Layer.halfPlaneN g ((T'.nbg m ts).xc u) := by
  obtain ⟨-, -, -, -, hnode, -, -⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_motionAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
        Nrow Kc b T T' k βnext Λnext
    aPrevNext c t₁ ts m h m hm1 (h.hm.trans (Nat.le_succ k))
  intro u hu x hx
  have hxc : (T'.nbg m ts).xc u = T'.node m u := by
    simp only [TowerData.nbg, min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]
  have hok : g.NodeOK ((T'.nbg m ts).xc u) := by
    rw [hxc]; unfold RingGeom.NodeOK; linarith [hnode u hu, g.R₀_pos]
  refine (Layer.FgParts_reg_ring_aux_hp g _ hok).2.1 ?_
  rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx
  have := g.one_le_R₀; linarith

/-- The background rows of layer `m` in a row context: the global hypotheses of the ring stage hold
for its node background, `r₀` and `1 / r₀` are below the gauge, and `|mu| ≤ gauge`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_rows
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m)
    (Kc' : Layer.S4Const) (hKcP : Kc'.P = Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β) :
    (∀ u ∈ Icc (T'.pl.tIn m) ts,
      ∀ k' ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
        Layer.halfPlaneN g ((T'.nbg m ts).xc u)) k'
        (fun x ↦ (T'.nbg m ts).U u x i) ≤
          ENNReal.ofReal (Kc'.P ^ (k' + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k' ((T'.nbg m ts).Th u) ≤
        ENNReal.ofReal (Kc'.P ^ (k' + 1)) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg m ts).xc u)) k'
        ((T'.nbg m ts).Om u) ≤
        ENNReal.ofReal (Kc'.P ^ (k' + 1))) ∧
    Layer.S4GlobalHypRing (T'.nbg m ts) (T'.pl.P m) Kc' ∧
    (g.r₀ ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ∧ g.r₀⁻¹ ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β)) ∧
    (∀ u ∈ Icc (T'.pl.tIn m) ts, |(T'.nbg m ts).mu u| ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β)) := by
  have hA := pdeR_row4_interval_form_s_cyl_6_aux_rowAnteAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor
      NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h
    m hm1 (h.hm.trans (Nat.le_succ k)) (fun j hj hjm ↦ (h.lower.1 j hj hjm).2.2) (fun j hj hjm ↦
      (h.lower.1 j hj hjm).1)
  have hBG : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow :=
    h.hyps.rows.1
  obtain ⟨hC1, hC2, hr0, hr0i, hmu⟩ := hBG T' Cn k m ts hA
  have hPm : (T'.pl.P m).N = T'.pl.N m := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
  have hPg : Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β = (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by
    unfold Layer.LayerParams.gauge; rw [hPm]
  refine ⟨fun u hu k' hk' ↦ ?_, hC2 Kc' hKcP, ⟨hPg ▸ hr0, hPg ▸ hr0i⟩, fun u hu ↦ hPg ▸ hmu u hu⟩
  obtain ⟨hU, hTh, hOm⟩ := hC1 u hu k' hk'
  rw [← hKcP] at hU hTh hOm
  exact ⟨hU, hTh, hOm⟩

/-- In a row context layer `n` has been alive for at most `2 log N n` at time `ts`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_eraAt
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k + 1) : ts - T'.pl.tIn n ≤ 2 * Real.log (T'.pl.N n) := by
  have hag : T.AgreesUpTo T' k := h.run.1
  have hSR := h.hyps.state.1
  have hk : 1 ≤ k := h.hyps.hk
  have hκ : 0 < κc := h.hyps.kpos
  obtain ⟨_, hN, h4, _, _⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext
    c t₁ ts m h
  obtain ⟨htn, _, _⟩ := pdeR_row4_interval_form_s_cyl_6_aux_tInAt K hK χ₀ hχ η NStar Cr Cd Cn Cε En
      EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁
    ts m h n hn1 hnk
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag.pl hSR.t_mono
  have hera : ts - T.pl.t k ≤ 2 := h.eraLen
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k h.hyps.state
  obtain ⟨hchain, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hσstep : ∀ i j, i ≤ j → j ≤ k → T.pl.sigmaFlat i * (1e5 : ℝ) ^ (j - i) ≤
      T.pl.sigmaFlat j := by
    intro i j hij hjk
    have h := hchain i j hij hjk
    unfold Tower.TowerData.sigmaFlat
    rw [show ((1e5 : ℝ)) ^ (j - i) = Real.sqrt ((1e10 : ℝ) ^ (j - i)) by
      rw [show (1e10 : ℝ) = (1e5) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
          Real.sqrt_sq (by positivity)],
      ← Real.sqrt_mul (mul_nonneg hκ.le (hSR.Aflat_pos i (by omega)).le)]
    exact Real.sqrt_le_sqrt (by nlinarith [hκ])
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
  have hσ0 : (1 : ℝ) ≤ T.pl.sigmaFlat 0 := by
    unfold Tower.TowerData.sigmaFlat; rw [hA0]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [hSR.S7_base])
  obtain ⟨-, he42, -⟩ := Tower.chain_drive_man_budget_aux_expnum
  have he : Real.exp 0.0022 ≤ 1.0439 := (Real.exp_le_exp.2 (by norm_num)).trans he42
  have hgap : ∀ n', 2 ≤ n' → n' ≤ k + 1 → T.pl.t k - T.pl.t (n' - 1) ≤ 1.27 := by
    intro n' hn' hn'k
    have hstage : T.pl.t k - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k := by cas
    have hfe := TowerEstimates.TowerData.era_length T.pl k (T.pl.t k) hSR.toStateCore
        hstage n' hn' hn'k
    have hσm2 : 1 ≤ T.pl.sigmaFlat (n' - 2) :=
      hσ0.trans (hσmono 0 (n' - 2) (Nat.zero_le _) (by omega))
    have hterm : ∀ j ∈ Finset.Ico (n' - 1) (k + 1),
        T.pl.sigmaFlat (n' - 2) * T.pl.varsigma j ≤ 1.2 * ((1e-5 : ℝ)) ^ (j - (n' - 1)) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
      obtain ⟨hςpos, h12, -⟩ := hlast j (by omega) (by omega)
      have hs' := hσstep (n' - 2) (j - 1) (by omega) (by omega)
      have hp : (0 : ℝ) < (1e5 : ℝ) ^ (j - 1 - (n' - 2)) := by positivity
      have hinv : ((1e-5 : ℝ)) ^ (j - (n' - 1)) = ((1e5 : ℝ) ^ (j - 1 - (n' - 2)))⁻¹ := by
        rw [← inv_pow, show j - (n' - 1) = j - 1 - (n' - 2) by omega]; norm_num
      rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hp]
      calc T.pl.sigmaFlat (n' - 2) * T.pl.varsigma j * (1e5 : ℝ) ^ (j - 1 - (n' - 2))
          = (T.pl.sigmaFlat (n' - 2) * (1e5 : ℝ) ^ (j - 1 - (n' - 2))) * T.pl.varsigma j := by ring
        _ ≤ T.pl.sigmaFlat (j - 1) * T.pl.varsigma j := mul_le_mul_of_nonneg_right hs' hςpos.le
        _ ≤ 1.2 := h12
    have hgeom : ∑ j ∈ Finset.Ico (n' - 1) (k + 1),
        (1.2 : ℝ) * (1e-5 : ℝ) ^ (j - (n' - 1)) ≤ 1.21 := by
      rw [← Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.Ico (n' - 1) (k + 1), ((1e-5 : ℝ)) ^ (j - (n' - 1)) =
          ∑ d ∈ Finset.range (k + 1 - (n' - 1)), ((1e-5 : ℝ)) ^ d := by
        rw [Finset.range_eq_Ico]
        apply Finset.sum_bij (fun j _ ↦ j - (n' - 1))
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro d hd; refine ⟨d + (n' - 1), ?_, by omega⟩; simp only [Finset.mem_Ico] at hd ⊢; omega
        · intro j _; rfl
      rw [h1]
      have h2 := geom_sum_Ico_le_of_lt_one (m := 0)
          (n := k + 1 - (n' - 1)) (show (0 : ℝ) ≤ 1e-5 by norm_num) (by norm_num)
      rw [← Finset.range_eq_Ico, pow_zero] at h2
      nlinarith
    have hsum : T.pl.sigmaFlat (n' - 2) * ∑ j ∈ Finset.Ico (n' - 1) (k + 1),
        T.pl.varsigma j ≤ 1.21 := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans hgeom
    have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico (n' - 1) (k + 1), T.pl.varsigma j :=
      Finset.sum_nonneg fun j hj ↦ (hlast j (by simp only [Finset.mem_Ico] at hj; omega)
        (by simp only [Finset.mem_Ico] at hj; omega)).1.le
    have hsum1 : ∑ j ∈ Finset.Ico (n' - 1) (k + 1), T.pl.varsigma j ≤ 1.21 := by nlinarith
    nlinarith [hfe, he, hsum1, hsum0, Real.exp_pos (0.0022 : ℝ)]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn' : n = 1 := by omega
    have htIn1 : T'.pl.tIn 1 = 0 := by
      change T'.pl.t (1 - 1) = 0; rw [show 1 - 1 = 0 from rfl,
          (hag.pl.times 0 (Nat.zero_le _)).1, hSR.t_zero]
    rw [hn', htIn1, sub_zero]
    have hgap2 := hgap 2 (le_refl _) (by omega)
    rw [show 2 - 1 = 1 from rfl] at hgap2
    have hdur := hSR.dur1
    have hbase : T'.pl.base = T.pl.base := hag.pl.base
    have hms : T.pl.manStart 1 ≤ Real.log (T.pl.N 1) := by
      have e1 : T.pl.manStart 1 = T'.pl.manStart 1 := ((hsc 1 hk).2.1).symm
      rw [e1, h.baseRun.manStart1, hbase]
      exact h.hyps.free
    have hψσ : 3.8 / (T.pl.psi0 1 * Real.sqrt (κc * T.pl.base.A0)) ≤ 13 := by
      have hnorm : κc * T'.pl.base.A0 = 1e5 := h.baseRun.normalisation
      have hψ : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← (hsc 1 hk).2.2.2.2.2.2.2.2]
        unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [h.baseRun.steer1,
            h.baseRun.units1, hnorm]
      have hσ : Real.sqrt (κc * T.pl.base.A0) = (1e5 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hbase, hnorm, Real.sqrt_eq_rpow]
      rw [hψ, hσ]
      have hprod : 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * (1e5 : ℝ) ^ (1 / 2 : ℝ) =
          0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ) + 1 / 2) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1e5)]
      rw [hprod]
      have hs2 : Real.sqrt 2 ≤ 1.5 := by cega
      have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have h16 : (1 : ℝ) ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ) + 1 / 2) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hq : (0.3 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ hs2pos]; linarith
      have hden : (0.3 : ℝ) ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ) + 1 / 2) := by
        nlinarith
      rw [div_le_iff₀ (by linarith)]; linarith
    have hL1 : (316 : ℝ) ≤ Real.log (T.pl.N 1) := by
      have h1 := h.hyps.basesmall.2.2.1
      have h2 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) :=
        Real.le_sqrt_of_sq_le (by linarith [hSR.S7_base])
      linarith
    rw [hN 1 le_rfl hk]
    linarith [hdur, hms, hψσ, hgap2, hera]
  · have hg := hgap n hn2 hnk
    rw [htn]
    have h4n := h4 n hn1 hnk
    linarith

/-- In a row context `2 log N m` is below the gauge of layer `m`. -/
theorem pdeR_row4_interval_form_s_cyl_6_aux_tera_le_gauge
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) (hm1 : 1 ≤ m) :
    2 * Real.log (T'.pl.N m) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by
  obtain ⟨-, -, h4, -, -⟩ :=
    pdeR_row4_interval_form_s_cyl_6_aux_logs K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        Kc b T T' k βnext Λnext aPrevNext c t₁
    ts m h
  have hL := h4 m hm1 (h.hm.trans (Nat.le_succ k))
  have hPm : (T'.pl.P m).N = T'.pl.N m := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
  have hC : 2 ≤ Cr (T'.pl.P m).β := by
    have h1 := h.hyps.cg _ (T'.pl.P m).β_pos (T'.pl.P m).β_le
    have h8 : 0 < 8 / (T'.pl.P m).β := by have := (T'.pl.P m).β_pos; positivity
    linarith
  unfold Layer.LayerParams.gauge; rw [hPm]
  calc 2 * Real.log (T'.pl.N m) ≤ Real.log (T'.pl.N m) * Real.log (T'.pl.N m) := by nlinarith
    _ = Real.log (T'.pl.N m) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    _ ≤ Real.log (T'.pl.N m) ^ Cr (T'.pl.P m).β := Real.rpow_le_rpow_of_exponent_le (by linarith) hC

/-- Times and realisation of layer `m ≥ 1` in a row context: `0 ≤ tIn m < t m ≤ ts ≤ t₁` and the
layer is realised at `ts`. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_witness
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) :
    (0 ≤ T'.pl.tIn m ∧ T'.pl.tIn m < T'.pl.t m ∧ T'.pl.t m ≤ ts ∧ ts ≤ t₁ ∧ T'.pl.t k = T.pl.t k) ∧
    T'.RealisedAtRing K χ₀ m ts := by
  have hmk : m ≤ k := h.hm
  have hSR := h.hyps.state.1
  have hA : T.AgreesUpTo T' k := h.run.1
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hA h.hyps.state
  have hSR' := hS'.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hNprev : 0 < T'.pl.N (m - 1) := (h.burnin hm1).1
  have htin : T'.pl.tIn m < T'.pl.t m :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (inv_pos.2 hNprev)) (h.ramp_in_era hm1)
  have htmk : T'.pl.t m ≤ T'.pl.t k :=
    hSR'.t_mono.monotoneOn (show m ∈ {i | i ≤ k} from hmk) (show k ∈
      {i | i ≤ k} from (le_rfl : k ≤ k)) hmk
  have hs : T'.pl.t m ≤ ts := htmk.trans (htk ▸ h.ts_mem.1)
  have hts1 : ts ≤ t₁ := h.ts_mem.2
  have hreal : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).realised T' m t₁ :=
    h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 (by omega)
  have hNK : T'.NodeKinematics k t₁ := h.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htin_lt : T'.pl.tIn m < ts := htin.trans_le hs
  have htIn0 : 0 ≤ T'.pl.tIn m := by
    have h0 : T'.pl.t 0 ≤ T'.pl.t (m - 1) :=
      hSR'.t_mono.monotoneOn (show 0 ∈ {i | i ≤ k} from Nat.zero_le k) (show m - 1 ∈ {i | i ≤ k} by
        change m - 1 ≤ k; omega) (Nat.zero_le _)
    rw [hSR'.t_zero] at h0
    exact h0
  have hreg : ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      DifferentiableWithinAt ℝ (T'.node m) (Icc (T'.pl.tIn m) t₁) u :=
    fun u hu ↦ (hNK.nodes m (by omega) u hu (htIn0.trans hu.1)).differentiableWithinAt
  exact ⟨⟨htIn0, htin, hs, hts1, htk⟩,
      realisedAtRing_restrict K χ₀ T' m t₁ ts ⟨htin.le.trans hs, hts1⟩ htin_lt hreg hreal⟩

/-- Well-formedness of a node background restricts to an earlier end time `u > tIn m`. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_wf_restrict {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ)
    (t₁ u : ℝ) (hu : u ≤ t₁) (hlt : T.pl.tIn m < u)
    (hreg : ∀ s ∈ Icc (T.pl.tIn m) t₁, DifferentiableWithinAt ℝ (T.node m) (Icc (T.pl.tIn m) t₁) s)
    (hwf : (T.nbg m t₁).WellFormed) : (T.nbg m u).WellFormed := by
  obtain ⟨-, -, -, hag⟩ := realisedAtRing_restrict_aux_bg T m t₁ u hu hlt hreg
  have hsub : Icc (T.nbg m u).tIn (T.nbg m u).τ ⊆ Icc (T.nbg m t₁).tIn (T.nbg m t₁).τ :=
    Icc_subset_Icc le_rfl hu
  have hag' : ∀ s ∈ Icc (T.nbg m u).tIn (T.nbg m u).τ,
      (T.nbg m t₁).Th s = (T.nbg m u).Th s ∧ (T.nbg m t₁).U s = (T.nbg m u).U s ∧
      (T.nbg m t₁).Om s = (T.nbg m u).Om s ∧
        (T.nbg m t₁).xc s = (T.nbg m u).xc s ∧ nodeVel (T.nbg m t₁).xc s =
          nodeVel (T.nbg m u).xc s := fun s hs ↦ hag s hs
  refine ⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hwf.smoothU.mono ?_).congr ?_
    · intro z hz; exact ⟨hsub hz.1, by rw [(hag' z.1 hz.1).2.2.2.1]; exact hz.2⟩
    · intro z hz; show (T.nbg m u).U z.1 z.2 = (T.nbg m t₁).U z.1 z.2; rw [(hag' z.1 hz.1).2.1]
  · refine (hwf.smoothTh.mono ?_).congr ?_
    · intro z hz; exact ⟨hsub hz.1, by rw [(hag' z.1 hz.1).2.2.2.1]; exact hz.2⟩
    · intro z hz; show (T.nbg m u).Th z.1 z.2 = (T.nbg m t₁).Th z.1 z.2; rw [(hag' z.1 hz.1).1]
  · refine (hwf.smoothψ.mono hsub).congr ?_
    intro t ht
    have ht' : t ∈ Icc (T.pl.tIn m) u := ht
    change T.pl.ψ (min t u) = T.pl.ψ (min t t₁)
    rw [min_eq_left ht'.2, min_eq_left (ht'.2.trans hu)]
  · exact (hwf.smoothxc.mono hsub).congr fun t ht ↦ ((hag' t ht).2.2.2.1).symm
  · intro t ht; rw [← (hag' t ht).2.2.2.1]; exact hwf.node_ok t (hsub ht)
  · intro t ht x hx
    have h := hwf.Om_eq t (hsub ht) x (by rw [(hag' t ht).2.2.2.1]; exact hx)
    rw [(hag' t ht).2.2.1, (hag' t ht).2.1] at h; exact h
  · intro t ht; rw [← (hag' t ht).2.1]; exact hwf.restU t (hsub ht)
  · intro t ht
    have h := hwf.trD t (hsub ht)
    have hmu : (T.nbg m u).mu t = (T.nbg m t₁).mu t := by
      change g.mu (T.nbg m u).xc t = g.mu (T.nbg m t₁).xc t
      unfold RingGeom.mu RingGeom.rc
      rw [(hag' t ht).2.2.2.2, (hag' t ht).2.2.2.1]
    rw [← (hag' t ht).2.1, hmu]; exact h

/-- With exact site coefficients the recipe coefficients `ad` and `bd` are `C^∞` on the life of the
background. -/
theorem pdeR_row4_interval_form_s_asm_2_aux_exact_smooth {g : RingGeom} {B : Layer.NodeBackground g}
    (hB : B.WellFormed) (p : Layer.LayerParams)
    {κ : ℝ} (hκ : κ ≠ 0) (hM : 1 ≤ p.M) (R : Layer.NodeRecipeKin κ p.M B)
    (hex : Layer.ExactSiteCoeffs p R) :
    ContDiffOn ℝ ∞ R.ad (Icc B.tIn B.τ) ∧ ContDiffOn ℝ ∞ R.bd (Icc B.tIn B.τ) := by
  have hXt : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) := (Layer.pjw_s_pot_6_aux2_X B R hB).1
  have hc : ∀ i j : ℕ, ContDiffOn ℝ ∞ (fun t ↦ (R.Xt t).coeff i j) (Icc B.tIn B.τ) := by
    intro i j
    by_cases h : i + j ≤ p.M
    · simp only [Analysis.Poly.coeff, dite_eq_left h]; exact (contDiffOn_pi.1 hXt) _
    · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact contDiffOn_const
  have hξ0 : ContDiffOn ℝ ∞ (fun t ↦ Layer.xiN R.Xt t 0) (Icc B.tIn B.τ) :=
    (hc 1 0).congr fun t _ ↦ by simp [Layer.xiN, Analysis.Poly.linVec]
  have hξ1 : ContDiffOn ℝ ∞ (fun t ↦ Layer.xiN R.Xt t 1) (Icc B.tIn B.τ) :=
    (hc 0 1).congr fun t _ ↦ by simp [Layer.xiN, Analysis.Poly.linVec]
  have hslab := (EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.Th B.tIn B.τ hB.tIn_lt _
    (Layer.NodeBackground.WellFormed.isOpen_slab34 g)
      (Layer.NodeBackground.WellFormed.smoothTh_slab hB)).2
  have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : R2))) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
        fun t ht ↦ ⟨ht, Layer.NodeBackground.WellFormed.zero_mem_slab34 g⟩
  have hF : ContDiffOn ℝ ∞ (fun t ↦ fderiv ℝ (B.Th t) (0 : R2)) (Icc B.tIn B.τ) :=
    hslab.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps
  have hGi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ pd i (B.Th t) 0) (Icc B.tIn B.τ) := fun i ↦
    (hF.clm_apply contDiffOn_const).congr (fun t _ ↦ rfl)
  have hTh0 : ContDiffOn ℝ ∞ (fun t ↦ B.Th t 0) (Icc B.tIn B.τ) :=
    (Layer.NodeBackground.WellFormed.smoothTh_slab hB).comp
      (contDiffOn_id.prodMk contDiffOn_const) hmaps
  have hxc1 : ContDiffOn ℝ ∞ (fun t ↦ B.xc t 1) (Icc B.tIn B.τ) :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hB.smoothxc)
  have hrc : ContDiffOn ℝ ∞ (fun t ↦ B.rc t) (Icc B.tIn B.τ) :=
    (contDiffOn_const.add hxc1).congr (fun t _ ↦ rfl)
  have hrc0 : ∀ t ∈ Icc B.tIn B.τ, B.rc t ≠ 0 := fun t ht ↦
    (conjFactor_eq_exp_imu_s_cyl_7_aux_rad_pos g (B.xc t) (hB.node_ok t ht)).ne'
  have hκC : ContDiffOn ℝ ∞ (fun t ↦ B.kappaC t) (Icc B.tIn B.τ) := by
    have h :=
      (((contDiffOn_const (c := (2 : ℝ))).mul hTh0).div (hrc.pow 3) (fun t ht ↦
          pow_ne_zero 3 (hrc0 t ht)))
    exact h.congr (fun t _ ↦ by
      simp only [Layer.NodeBackground.kappaC, Layer.NodeBackground.GamC, Pi.div_apply])
  have hb0 : ContDiffOn ℝ ∞ R.b0 (Icc B.tIn B.τ) := hξ0.congr (fun t _ ↦ rfl)
  have hne : ∀ t ∈ Icc B.tIn B.τ, Layer.xiN R.Xt t ≠ 0 :=
    Tower.K1_xiN_transport_ring_s_asm_6_aux_ne_zero B hB p.M hM R.Xt R.phase
  have hnsq : ContDiffOn ℝ ∞ (fun t ↦ ‖Layer.xiN R.Xt t‖ ^ 2) (Icc B.tIn B.τ) := by
    refine ((hξ0.pow 2).add (hξ1.pow 2)).congr fun t _ ↦ ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp
  have hinner : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (perp (Layer.xiN R.Xt t)) (B.toBackground.G t))
      (Icc B.tIn B.τ) := by
    refine (((hξ1.neg.mul (hGi 0)).add (hξ0.mul (hGi 1)))).congr fun t _ ↦ ?_
    simp only [Layer.Background.G, perp]
    rw [real_inner_comm]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e, PiLp.inner_apply]
  have ha0 : ContDiffOn ℝ ∞ R.a0 (Icc B.tIn B.τ) := by
    by_cases hA : B.toBackground.Aflat = 0
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
      simp [Layer.NodeRecipeKin.a0, Layer.aCoef, hA]
    · have h := (hinner.neg).div (hnsq.mul contDiffOn_const)
        (fun t ht ↦ mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne t ht))) hA)
      exact h.congr (fun t _ ↦ rfl)
  constructor
  · exact ha0.congr (fun t ht ↦ (hex t ht).1)
  · have h : ContDiffOn ℝ ∞ (fun t ↦ B.kappaC t * R.b0 t / κ)
        (Icc B.tIn B.τ) := (hκC.mul hb0).div_const κ
    refine h.congr fun t ht ↦ ?_
    have e2 := (hex t ht).2
    change R.bd t = B.kappaC t * R.b0 t / κ
    rw [eq_div_iff hκ, mul_comm]; exact e2

end Rows
end Tower
end EulerBlowup.Ring
