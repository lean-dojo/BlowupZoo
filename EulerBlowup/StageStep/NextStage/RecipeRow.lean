/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.NextStage.RecipeRow.RecipeHyps

/-!
# The effective buoyancy at the nodes

The conjugation factor of a layer keeps the effective buoyancy at the nodes close to `κc` times
that factor: `kappaC` at the parent and child nodes is within `10⁻⁶` of `κc · conjFactor` in
relative terms (`kappaC_close_at`), since a recipe with the dressing hypothesis has
`|log conjFactor l u| ≤ 10⁻⁷`. In a row context the centre moves with speed at most 1
(`RowCtx.norm_xcDot_le_one`). The antecedents of the rows, Row 4 in interval form with the recipe
hypotheses of every layer, and the antecedents `RowAnteRing` of the child rows along the run are in
`EulerBlowup.StageStep.NextStage.RecipeRow.Antecedents` and
`EulerBlowup.StageStep.NextStage.RecipeRow.RecipeHyps`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- A recipe with the dressing hypothesis has `0 < conjFactor l u` and
`|log conjFactor l u| ≤ 10⁻⁷`. -/
private theorem kappaC_close_at_aux_logc (T' : TowerData g κc Pr) (l : ℕ) (w u : ℝ)
    (hu : u ∈ Icc (T'.pl.tIn l) w)
    (hconj : T'.conjFactor l u = Real.exp ((T'.nbg l w).imu u))
    {M : ℕ} (R : Layer.NodeRecipeKin κc M (T'.nbg l w)) {ε : ℝ} (hD : Layer.DressHyp R ε) :
    0 < T'.conjFactor l u ∧ |Real.log (T'.conjFactor l u)| ≤ 1e-7 := by
  refine ⟨by rw [hconj]; exact Real.exp_pos _, ?_⟩
  rw [hconj, Real.log_exp]
  have hint : IntervalIntegrable (T'.nbg l w).mu volume (T'.pl.tIn l) w := hD.mu_int
  change |∫ s in (T'.pl.tIn l)..u, (T'.nbg l w).mu s| ≤ 1e-7
  calc |∫ s in (T'.pl.tIn l)..u, (T'.nbg l w).mu s| ≤ ∫ s in (T'.pl.tIn l)..u,
        |(T'.nbg l w).mu s| :=
        intervalIntegral.abs_integral_le_integral_abs hu.1
    _ ≤ ∫ s in (T'.pl.tIn l)..w, |(T'.nbg l w).mu s| := by
        refine intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 ?_ hint.abs
        exact Filter.Eventually.of_forall fun x ↦ abs_nonneg _
    _ ≤ 1e-7 := hD.mu_small

/-- The same bound on `log conjFactor l u` from `∫ |mu| ≤ 10⁻⁷` over the background. -/
private theorem kappaC_close_at_aux_logc' (T' : TowerData g κc Pr) (l : ℕ) (u : ℝ)
    (hu : T'.pl.tIn l ≤ u)
    (hconj : T'.conjFactor l u = Real.exp ((T'.nbg l u).imu u))
    (hmuS : T'.pl.tIn l < u → ∫ t in (T'.nbg l u).tIn..(T'.nbg l u).τ, |(T'.nbg l u).mu t| ≤ 1e-7) :
    0 < T'.conjFactor l u ∧ |Real.log (T'.conjFactor l u)| ≤ 1e-7 := by
  refine ⟨by rw [hconj]; exact Real.exp_pos _, ?_⟩
  rw [hconj, Real.log_exp]
  change |∫ s in (T'.pl.tIn l)..u, (T'.nbg l u).mu s| ≤ 1e-7
  rcases eq_or_lt_of_le hu with heq | hlt
  · rw [← heq, intervalIntegral.integral_same, abs_zero]; norm_num
  · calc |∫ s in (T'.pl.tIn l)..u, (T'.nbg l u).mu s| ≤ ∫ s in (T'.pl.tIn l)..u,
          |(T'.nbg l u).mu s| :=
          intervalIntegral.abs_integral_le_integral_abs hu
      _ ≤ 1e-7 := hmuS hlt

/-- The effective buoyancy `kappaC` at the parent and child nodes is within `10⁻⁶` of
`κc · conjFactor`, in relative terms, at every time of the step. -/
theorem kappaC_close_at
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s)
    (hpre : ∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u)
    (hmuS : ∀ w' ∈ Ioc (T.pl.t k) w, ∫ t in (T'.nbg (k + 1) w').tIn..(T'.nbg (k + 1) w').τ,
      |(T'.nbg (k + 1) w').mu t| ≤ 1e-7)
    (hthrκ : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
          T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
            T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7) :
    ∀ u ∈ Icc (T.pl.t k) w, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6 := by
  obtain ⟨_, hk, _, _, htks, htst, htInk1, htInk, htkm1, _, -, -, _, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  have htIn_le : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  have ht0 : 0 ≤ T.pl.t k := by
    have h := hSR.t_mono.monotoneOn (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (Nat.zero_le k)
    rw [hSR.t_zero] at h; exact h
  have hrun' := hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hψs, -, -, -, -, -, hnk, -⟩ := hrun'
  have hwI : w ∈ Icc (T'.pl.tIn k) t₁ := ⟨htIn_le.trans htks, htst⟩
  have hwIc : w ∈ Icc (T'.pl.tIn (k + 1)) t₁ := ⟨by rw [htInk1]; exact htks, htst⟩
  have hA0 : 1 ≤ T'.pl.base.A0 := T'.pl.base.A0_ge
  set D1 : ℝ := T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1
  set Dk : ℝ := T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k
  set Dc : ℝ := T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)
  have hcarw := hcar w ⟨htks, le_rfl⟩
  have hdTot : T'.dTot 0 w ≤ D1 := hcarw.2.2.2.2.2.2.1
  have hxcont : ContinuousOn T'.xcDot (Icc 0 t₁) := hnk.centre_cont
  have hdmono : ∀ a b', 0 ≤ a → a ≤ b' → b' ≤ t₁ → T'.dTot 0 a ≤ T'.dTot 0 b' := by
    intro a b' h0 hab hb
    unfold Tower.TowerData.dTot
    refine intervalIntegral.integral_mono_interval le_rfl h0 hab ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦ norm_nonneg _
    · exact (hxcont.norm.mono
          ((Set.uIcc_of_le (h0.trans hab)).subset.trans
            (Icc_subset_Icc_right hb))).intervalIntegrable
  have hdTotv : ∀ v ∈ Icc (0 : ℝ) w, T'.dTot 0 v ≤ D1 :=
    fun v hv ↦ (hdmono v w hv.1 hv.2 htst).trans hdTot
  have hsiteD : ∀ v ∈ Icc (0 : ℝ) w, ‖T'.xc v‖ ≤ D1 := by
    intro v hv
    have hC1 : ContDiffOn ℝ 1 T'.xc (Icc 0 v) :=
      (hreg.site.of_le (by simp)).mono (Icc_subset_Icc_right (hv.2.trans htst))
    exact (site_within_dTot T' v hv.1 hB'.xc_zero hC1).1.trans (hdTotv v hv)
  intro u hu
  have hu0 : u ∈ Icc (0 : ℝ) w := ⟨ht0.trans hu.1, hu.2⟩
  have hut : u ≤ t₁ := hu.2.trans htst
  have hdistk : ‖T'.nodeRel k u‖ ≤ Dk := (hcarw.2.1 k hk le_rfl).dist u ⟨htIn_le.trans hu.1, hu.2⟩
  have hdistc : ‖T'.nodeRel (k + 1) u‖ ≤ Dc := hcarw.2.2.1 u ⟨by rw [htInk1]; exact hu.1, hu.2⟩
  have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hsiteD u hu0)
  have hDk0 : 0 ≤ Dk := (norm_nonneg _).trans hdistk
  have hDc0 : 0 ≤ Dc := (norm_nonneg _).trans hdistc
  have hsite : ‖T'.xc u‖ ≤ D1 + Dk + Dc := by linarith [hsiteD u hu0]
  have hbase : ∀ x : R2, |T'.pl.θL 0 u x| ≤ T'.pl.base.A0 * (‖x‖ + D1) := fun x ↦
    (theta0_at_site_le T' hB' t₁ hψs.continuousOn hxcont u ⟨hu0.1, hut⟩ x).trans
      (mul_le_mul_of_nonneg_left (by linarith [hdTotv u hu0]) (by linarith))
  set rA : ℕ → ℝ := fun i ↦ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
      Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
        (T'.pl.P i).thetaPark
  have hrA0 : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ rA i := by
    intro i hi1 hik
    obtain ⟨Ri, _, -, Kci, hRHi, -⟩ := ((hpre u hu).1 i hi1 hik).1
    have hlog : 0 ≤ Real.log (T'.pl.P i).N := by
      have he := hRHi.gauge.N_ge
      exact Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he)
    have hθp : 0 < (T'.pl.P i).thetaPark := by
      unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos
          (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
    change 0 ≤ |_| * _ ^ |_| * _
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog _)) hθp.le
  have hpark : ∀ i, 1 ≤ i → i ≤ k → ∀ x : R2, |T'.pl.θL i u x| ≤ rA i := by
    intro i hi1 hik x
    obtain ⟨R, _, tv, hOut, -, -, hθL, -, -, -⟩ := (hpre u hu).2.1 i hi1 hik
    obtain ⟨Ri, _, -, Kci, hRHi, -⟩ := ((hpre u hu).1 i hi1 hik).1
    have htIni : T'.pl.tIn i ≤ u := (hreg.tIn_mono i k hik (by omega)).trans (htIn_le.trans hu.1)
    have huI : u ∈ Icc (T'.pl.tIn i) u := ⟨htIni, le_rfl⟩
    rw [hθL u huI x]
    have hsz := hOut.size_gam 0 u huI
    simp only [Nat.cast_zero, Real.rpow_zero, mul_one] at hsz
    set C0 : ℝ := CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0
    set r : ℝ := C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark
    have hlog : 0 ≤ Real.log (T'.pl.P i).N := by
      have he := hRHi.gauge.N_ge
      exact Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he)
    have hθp : 0 < (T'.pl.P i).thetaPark := by
      unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos
          (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
    have hr_le : max r 0 ≤ rA i := by
      refine max_le ?_ (hrA0 i hi1 hik)
      change C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark ≤
          |C0| * Real.log (T'.pl.P i).N ^ |C0| * (T'.pl.P i).thetaPark
      rcases le_or_gt 0 C0 with hc | hc
      · rw [abs_of_nonneg hc]
      · have h1 : C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog _)) hθp.le
        have h2 : 0 ≤ |C0| * Real.log (T'.pl.P i).N ^ |C0| * (T'.pl.P i).thetaPark :=
          mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog _)) hθp.le
        linarith
    have hsz' : Analysis.cnorm 0 (Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) u) ≤
        ENNReal.ofReal (max r 0) :=
      hsz.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h := Analysis.abs_iterPartial_le_of_cnorm_le (le_max_right _ _) hsz' [] (by simp)
        (x - T'.nodeRel i u)
    exact h.trans hr_le
  set S : ℝ := T'.pl.base.A0 * (2 * D1 + Dk + Dc) + ∑ i ∈ Finset.Icc 1 k, rA i
  have hSsum0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, rA i := Finset.sum_nonneg fun i hi ↦ by grind
  have hS0 : 0 ≤ S := by positivity
  have hsmall : 12 * (D1 + Dk + Dc) / g.r₀ + S / b.Gbar0 ≤ 5e-7 := hthrκ
  have hsumθ : ∀ l, 1 ≤ l → l ≤ k + 1 → ∀ Dl : ℝ, ‖T'.nodeRel l u‖ ≤ Dl → Dl ≤ Dk + Dc →
      ∑ i ∈ Finset.range l, |T'.pl.θL i u (T'.nodeRel l u)| ≤ S := by
    intro l hl1 hl Dl hDl hDl'
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h0 : |T'.pl.θL 0 u (T'.nodeRel l u)| ≤ T'.pl.base.A0 * (2 * D1 + Dk + Dc) := by
      refine (hbase _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      linarith
    have h1 : ∑ i ∈ Finset.Ico (0 + 1) l, |T'.pl.θL i u (T'.nodeRel l u)| ≤
        ∑ i ∈ Finset.Icc 1 k, rA i := by
      have hsub : Finset.Ico 1 l ⊆ Finset.Icc 1 k := by grind
      calc ∑ i ∈ Finset.Ico (0 + 1) l, |T'.pl.θL i u (T'.nodeRel l u)| ≤
            ∑ i ∈ Finset.Ico 1 l, rA i :=
            Finset.sum_le_sum fun i hi ↦ by grind
        _ ≤ ∑ i ∈ Finset.Icc 1 k, rA i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ by grind
    linarith
  obtain ⟨Rw, _, -, Kw, _, -, εw, -, hDw⟩ := ((hpre w ⟨htks, le_rfl⟩).1 k hk le_rfl).1
  have hck := kappaC_close_at_aux_logc T' k w u ⟨htIn_le.trans hu.1, hu.2⟩
    (conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg k (by omega) w
      hwI u ⟨htIn_le.trans hu.1, hu.2⟩) Rw hDw
  have huIn : T'.pl.tIn (k + 1) ≤ u := by rw [htInk1]; exact hu.1
  have hcc := kappaC_close_at_aux_logc' T' (k + 1) u huIn
    (conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg (k + 1) le_rfl
      u ⟨huIn, hu.2.trans hwIc.2⟩ u
      ⟨huIn, le_rfl⟩) (fun hlt ↦ hmuS u ⟨by rw [htInk1] at hlt; exact hlt, hu.2⟩)
  constructor
  · exact pdeR_row4_interval_form_s_asm_2_aux_kc_pointwise T' hB' k u (htIn_le.trans hu.1)
        (hreg.nodesOK k (by omega) u ⟨htIn_le.trans hu.1, hut⟩)
      (D1 + Dk + Dc) S (by linarith) hS0 hsite (by linarith [hdistk])
        (hsumθ k hk (by omega) Dk hdistk (by linarith)) hck hsmall
  · exact pdeR_row4_interval_form_s_asm_2_aux_kc_pointwise T' hB' (k + 1) u
        (by rw [htInk1]; exact hu.1)
      (hreg.nodesOK (k + 1) le_rfl u ⟨by rw [htInk1]; exact hu.1, hut⟩)
      (D1 + Dk + Dc) S (by linarith) hS0 hsite (by linarith [hdistc])
        (hsumθ (k + 1) (by omega) le_rfl Dc hdistc (by linarith)) hcc hsmall

end Chain

/-- In a row context the centre speed is at most 1 on `[0, ts]`. -/
theorem RowCtx.norm_xcDot_le_one {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : KOp}
    {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ}
    {NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T T' : TowerData g κc Pr} {k : ℕ} {βnext Λnext aPrevNext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ} {m : ℕ}
    (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c t₁ ts m) :
    ∀ u ∈ Icc 0 ts, ‖T'.xcDot u‖ ≤ 1 := by
  intro u hu
  have hk := h.hyps.hk
  have hag := h.run.1
  have hSR := h.hyps.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hN1pos : 0 < T'.pl.N 1 := by
    have hNP : T'.pl.N 1 = (T'.pl.P 1).N := by simp [Tower.TowerData.N]
    rw [hNP]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hlog1 : 4 ≤ Real.log (T'.pl.N 1) := h.logN4 1 le_rfl (by omega)
  have hβ := (T'.pl.P 1).β_le
  have hβ0 := (T'.pl.P 1).β_pos
  have hb1 : T'.betaL 1 = (T'.pl.P 1).β := rfl
  have hgdef : ∀ C : ℝ → ℝ, T'.gaugeL C 1 = Real.log (T'.pl.N 1) ^ C (T'.pl.P 1).β := fun C ↦ by
    rfl
  have hgpos : 0 ≤ T'.gaugeL Cn 1 := by rw [hgdef]; exact Real.rpow_nonneg (by linarith) _
  have hSL1 : T'.gaugeL Cn 1 ≤ T'.pl.N 1 ^ (T'.betaL 1 / 4) :=
    pdeR_row4_interval_form_s_cyl_6_aux_SLall K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
      Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h 1 le_rfl (by omega)
  have hCn : ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 := by
    rcases le_or_gt u (T.pl.t k) with hle | hgt
    · have h0 := h.hyps.siteSpeed u ⟨hu.1, hle⟩
      have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
      have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
      have hβ1 : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hP1]
      have hg : ∀ C : ℝ → ℝ, T'.gaugeL C 1 = T.gaugeL C 1 := fun C ↦ by
        unfold TowerData.gaugeL; rw [hP1]
      have hxd : T'.xcDot u = T.xcDot u := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · unfold TowerData.xcDot nodeVel
          have hev : T'.xc =ᶠ[nhds u] T.xc :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun v hv ↦ hag.site v (le_of_lt hv)
          exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hag.site _ hle)
        · rw [heq]; exact hag.site_deriv
      have hEx : T'.gaugeL (speedLetter En) 1 ≤ T'.gaugeL (excLetter En) 1 := by
        rw [hgdef, hgdef]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hcd := (h.hyps.cd (T'.pl.P 1).β hβ0 hβ).1
        have hcr := h.hyps.cg (T'.pl.P 1).β hβ0 hβ
        have h8 : (0 : ℝ) < 8 / (T'.pl.P 1).β := div_pos (by norm_num) hβ0
        have hEn0 : 0 ≤ En (T'.pl.P 1).β := by linarith [(h.hyps.cd (T'.pl.P 1).β hβ0 hβ).2]
        change En (T'.pl.P 1).β + 10 ≤ 2 * En (T'.pl.P 1).β + 40
        linarith
      have hSp : T'.gaugeL (speedLetter En) 1 ≤ T'.gaugeL Cn 1 :=
        (hEx.trans h.halfExc).trans (by linarith)
      have hSp0 : 0 ≤ T'.gaugeL (speedLetter En) 1 := by
        rw [hgdef]; exact Real.rpow_nonneg (by linarith) _
      have hA : 0 ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := by positivity
      rw [hxd]
      have h0' : ‖T.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
          T'.gaugeL (speedLetter En) 1 ^ 2 := by
        grind
      exact h0'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSp0 hSp 2) hA)
    · have hcar := h.carried ts ⟨h.ts_mem.1, le_rfl⟩
      exact hcar.2.2.2.2.2.2.2.1 u ⟨by rw [htk]; exact hgt.le, hu.2⟩
  refine hCn.trans ?_
  have h1 : T'.gaugeL Cn 1 ^ 2 ≤ (T'.pl.N 1 ^ (T'.betaL 1 / 4)) ^ 2 := pow_le_pow_left₀ hgpos hSL1 2
  have h2 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * (T'.pl.N 1 ^ (T'.betaL 1 / 4)) ^ 2 =
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1 + 2 * (T'.betaL 1 / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN1pos.le, ← Real.rpow_add hN1pos]; ring_nf
  have hexp : -2 + 2 * T'.betaL 1 + 2 * (T'.betaL 1 / 4) ≤ -1 := by rw [hb1]; linarith
  have hNge : (16 : ℝ) ≤ T'.pl.N 1 := by
    have hE : Real.exp 4 ≤ T'.pl.N 1 := by rw [← Real.exp_log hN1pos]; exact Real.exp_le_exp.2 hlog1
    have he1 := Real.exp_one_gt_d9
    have hp : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he1.le 4
    rw [Real.exp_one_pow] at hp
    push_cast at hp
    linarith
  calc 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2
      ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * (T'.pl.N 1 ^ (T'.betaL 1 / 4)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1 + 2 * (T'.betaL 1 / 4)) := by rw [mul_assoc, h2]
    _ ≤ 16 * T'.pl.N 1 ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by norm_num)
    _ = 16 / T'.pl.N 1 := by rw [Real.rpow_neg_one]; ring
    _ ≤ 1 := by rw [div_le_one hN1pos]; exact hNge

end Tower
end EulerBlowup.Ring
