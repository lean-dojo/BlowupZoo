/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.StageStep.NextStage.FreeWindow

/-!
# Interval facts and the seed direction of a new layer

Elementary facts for the ring chain step. A continuous function keeps a lower bound that holds on
every `[a, s]` with `s < w` (`ge_on_Icc_of_forall_lt`), a strict bound persists slightly beyond `t`
(`exists_margin_right`), and a strict upper bound on `[a, b)` gives the weak bound on `[a, b]`
(`le_on_Icc_of_forall_lt_cap`). At its birth a kinematic layer starts along the seed direction of
its node background (`xiN_at_insert`), which is `e 0 - e 1` when the parent phase has a vertical
gradient (`seedDir_of_vertical`). The sweep of the free window costs little shear
(`window_sweep_boundR`), and a growth at most `C exp Λ` gives the amplitude bound
(`ampBound32_of_growth_le_exp`).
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

/-- The sweep of the free window costs little shear: if `childZ k` has derivative
`ζ ≥ 0.99 |Omega (k - 1)|` and stays in `[-1, 1]` on `[tk, S]`, then `∫ |Omega (k - 1)| ≤ 2.03`. -/
theorem window_sweep_boundR (T' : TowerData g κc Pr) (tk S : ℝ) (hS : tk ≤ S) (ζ : ℝ → ℝ)
    (hzc : ContinuousOn (T'.pl.childZ k) (Icc tk S))
    (hζd : ∀ t ∈ Ioo tk S, HasDerivAt (T'.pl.childZ k) (ζ t) t)
    (hpt : ∀ t ∈ Ioo tk S, 0.99 * |T'.pl.Omega (k - 1) t| ≤ ζ t)
    (hband : ∀ t ∈ Icc tk S, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1) :
    ∫ t' in tk..S, |T'.pl.Omega (k - 1) t'| ≤ 2.03 := by
  by_cases hI : IntervalIntegrable (fun t' ↦ |T'.pl.Omega (k - 1) t'|) MeasureTheory.volume tk S
  swap
  · rw [intervalIntegral.integral_undef hI]; norm_num
  have hIon : MeasureTheory.IntegrableOn (fun t' ↦ |T'.pl.Omega (k - 1) t'|) (Icc tk S)
      MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).1 hI
  have hφ : MeasureTheory.IntegrableOn (fun t' ↦ 0.99 * |T'.pl.Omega (k - 1) t'|) (Icc tk S)
      MeasureTheory.volume :=
    hIon.const_mul _
  have hftc := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hS hzc
    (fun x hx ↦ (hζd x hx).hasDerivWithinAt) hφ hpt
  obtain ⟨-, hzS1⟩ := hband S ⟨hS, le_rfl⟩
  obtain ⟨hz0, -⟩ := hband tk ⟨le_rfl, hS⟩
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-- At its birth a kinematic layer starts along the seed direction of its node background. -/
theorem xiN_at_insert (T' : TowerData g κc Pr) (m : ℕ) (τ : ℝ) (hτ : T'.pl.tIn m ≤ τ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m τ)) (hR : T'.IsKinOnRing m τ R) :
    T'.pl.xiN m (T'.pl.tIn m) = (T'.nbg m τ).seedDir := by
  have hM : 1 ≤ (T'.pl.P m).M := by
    unfold LayerParams.M
    have hβ := (T'.pl.P m).β_pos
    have hβ1 := (T'.pl.P m).β_le
    have h1 : (1 : ℝ) ≤ 1 / (T'.pl.P m).β ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact Nat.one_le_iff_ne_zero.2 (by intro h0; have := Nat.ceil_eq_zero.1 h0; linarith)
  rw [hR.xiN_eq (T'.pl.tIn m) ⟨le_rfl, hτ⟩]
  exact Layer.xiN_tIn_eq_seedDir (T'.nbg m τ) (T'.pl.P m).M hM R.Xt R.phase

/-- If the phase of layer `m - 1` has a vertical gradient at the birth of layer `m ≥ 2`, the seed
direction of layer `m` is `e 0 - e 1`. -/
theorem seedDir_of_vertical (T' : TowerData g κc Pr) (m : ℕ) (hm : 2 ≤ m) (τ : ℝ)
    (hv : pd 0 (T'.pl.X (m - 1) (T'.pl.tIn m)) 0 = 0 ∧ 0 < pd 1 (T'.pl.X (m - 1) (T'.pl.tIn m)) 0) :
    (T'.nbg m τ).seedDir = e 0 - e 1 := by
  have hframe : T'.pl.frameAt m = 0 := by
    unfold Tower.TowerData.frameAt
    rw [ite_eq_right (by omega), hv.1]
    have : Complex.arg (⟨0, pd 1 (T'.pl.X (m - 1) (T'.pl.tIn m)) 0⟩ : ℂ) = Real.pi / 2 := by
      have e1 : (⟨0, pd 1 (T'.pl.X (m - 1) (T'.pl.tIn m)) 0⟩ : ℂ) =
          (pd 1 (T'.pl.X (m - 1) (T'.pl.tIn m)) 0 : ℝ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [e1, Complex.arg_ofReal_mul hv.2 _, Complex.arg_I]
    rw [this]; ring
  have hX : (T'.nbg m τ).Xin = 1 := by
    change Tower.TowerData.entryXOf m = 1
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  unfold Layer.Background.seedDir Layer.Background.e1' Layer.Background.e2'
  rw [hX, one_smul]
  change frameE1 (T'.pl.frameAt m) - frameE2 (T'.pl.frameAt m) = e 0 - e 1
  rw [hframe]; simp [frameE1, frameE2]

/-- A lower bound that holds on every `[a, s]` with `s < w` holds on `[a, w]` for a continuous
function. -/
theorem ge_on_Icc_of_forall_lt {f : ℝ → ℝ} {a w c : ℝ} (haw : a < w) (hf : ContinuousOn f (Icc a w))
    (h : ∀ s, a ≤ s → s < w → ∀ u ∈ Icc a s, c ≤ f u) : ∀ u ∈ Icc a w, c ≤ f u := by
  have hlt : ∀ u, a ≤ u → u < w → c ≤ f u := fun u hau huw ↦ h u hau huw u ⟨hau, le_rfl⟩
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hul | rfl
  · exact hlt u hu.1 hul
  · by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hf u ⟨haw.le, le_rfl⟩)
        (c - f u) (by linarith)
    set v := max a (u - δ / 2)
    have hav : a ≤ v := le_max_left _ _
    have hvu : v < u := max_lt haw (by linarith)
    have hvI : v ∈ Icc a u := ⟨hav, hvu.le⟩
    have hdist : dist v u < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have : u - δ / 2 ≤ v := le_max_right _ _
      linarith
    have h1 := hδ hvI hdist
    rw [Real.dist_eq] at h1
    have h2 := hlt v hav hvu
    have h3 := (abs_lt.1 h1).2
    linarith

/-- A strict lower bound on `[a, t]` for a continuous function persists on `[a, s]` for `s` slightly
beyond `t`. -/
theorem exists_margin_right {f : ℝ → ℝ} {a t b c : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ u ∈ Icc a t, c < f u) : ∃ ε > 0, ∀ s ∈ Ico t (t + ε), s ≤ b →
    ∀ u ∈ Icc a s, c < f u := by
  have hft : c < f t := h t ⟨hat, le_rfl⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hf t ⟨hat, htb⟩) (f t - c) (by linarith)
  refine ⟨δ, hδ0, fun s hs hsb u hu ↦ ?_⟩
  rcases le_or_gt u t with hut | htu
  · exact h u ⟨hu.1, hut⟩
  · have huI : u ∈ Icc a b := ⟨hu.1, hu.2.trans hsb⟩
    have hdist : dist u t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hs.2, hu.2]
    have h1 := hδ huI hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).1]

/-- A growth at most `C exp Λ` gives `G · thetaSeed ≤ C thetaPark`. -/
private theorem thetaForm_of_growth_le_exp (P : Layer.LayerParams) (G C : ℝ)
    (h : G ≤ C * Real.exp P.Λ) :
    G * P.thetaSeed ≤ C * P.thetaPark := by
  obtain ⟨hseed, hθp⟩ := Layer.thetaSeed_eq_exp P
  rw [hseed]
  calc G * (P.thetaPark * Real.exp (-P.Λ)) = (G * Real.exp (-P.Λ)) * P.thetaPark := by ring
    _ ≤ C * P.thetaPark := by
        refine mul_le_mul_of_nonneg_right ?_ hθp
        calc G * Real.exp (-P.Λ) ≤
              (C * Real.exp P.Λ) * Real.exp (-P.Λ) := mul_le_mul_of_nonneg_right h
              (Real.exp_pos _).le
          _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- A growth at most `C exp Λ` with `C ≤ 32` gives the amplitude bound
`G · thetaSeed ≤ 32 thetaPark`. -/
theorem ampBound32_of_growth_le_exp (P : Layer.LayerParams) (G C : ℝ) (hC : C ≤ 32)
    (h : G ≤ C * Real.exp P.Λ) :
    G * P.thetaSeed ≤ 32 * P.thetaPark := by
  have hθp : 0 ≤ P.thetaPark := P.thetaPark_pos.le
  exact (thetaForm_of_growth_le_exp P G C h).trans (mul_le_mul_of_nonneg_right hC hθp)

/-- A strict upper bound on `[a, b)` gives the weak bound on `[a, b]` for a continuous function. -/
theorem le_on_Icc_of_forall_lt_cap {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ u ∈ Ico a b, f u < C) : ∀ u ∈ Icc a b, f u ≤ C := by
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hlt | heq
  · exact (h u ⟨hu.1, hlt⟩).le
  subst heq
  by_contra hC
  push Not at hC
  have hcont := hf u hu
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδf⟩ := hcont (f u - C) (by linarith)
  set v := max a (u - δ / 2)
  have hva : a ≤ v := le_max_left _ _
  have hvu : v < u := max_lt hab (by linarith)
  have hvI : v ∈ Icc a u := ⟨hva, hvu.le⟩
  have hdist : dist v u < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    have : u - δ / 2 ≤ v := le_max_right _ _
    linarith
  have := hδf hvI hdist
  rw [Real.dist_eq] at this
  have hfv := h v ⟨hva, hvu⟩
  have : f u - f v < f u - C := lt_of_le_of_lt (le_abs_self _) (by rwa [abs_sub_comm] at this)
  linarith

/-- Limits at `ts` of the carried facts: the steering rate is at most 1, the planar H1, H2 and
amplitude conditions hold at `ts`, the free window lasts at most `1.09 / sigmaFlat (k - 1)`, and
after the manoeuvre start `Agrad k ≤ exp 0.0064 Aflat k` there. -/
theorem theoremHR_chain_at_aux_limits {T₀ Tr : TowerData g κc Pr} {Cg' : ℝ → ℝ}
    {kk : ℕ} {t₁ ts : ℝ}
    (hts : ts ∈ Icc (T₀.pl.t kk) t₁) (htk : T₀.pl.t kk < ts) (ht0 : 0 ≤ T₀.pl.t kk)
    (htin : ∀ m, 1 ≤ m → m ≤ kk → Tr.pl.tIn m ≤ T₀.pl.t kk)
    (hsmooth : ContDiffOn ℝ ∞ Tr.pl.ψ (Icc 0 t₁)) (hdiffk : DifferentiableAt ℝ Tr.pl.ψ (T₀.pl.t kk))
    (hdifft₁ : DifferentiableAt ℝ Tr.pl.ψ t₁)
    (hweak : ∀ s ∈ Ico (T₀.pl.t kk) ts, BoussinesqBlowup.Tower.StageCarried Cg' T₀.pl Tr.pl kk s)
    (hcont : ∀ m, 1 ≤ m → m ≤ kk →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Rhat m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Tr.pl.Phi m p.1 p.2)
        (Icc (Tr.pl.tIn m) t₁ ×ˢ Icc (Tr.pl.tIn m) t₁) ∧
      ContinuousOn (Tr.pl.growth m) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (fun u ↦ ‖Tr.pl.xi m u‖) (Icc (T₀.pl.t kk) t₁) ∧
      ContinuousOn (Tr.pl.Agrad m) (Icc (T₀.pl.t kk) t₁)) :
    |deriv Tr.pl.ψ ts| ≤ 1 ∧ Tower.StageH1 Cg' T₀.pl Tr.pl kk ts ∧ Tower.StageH2 Tr.pl kk ts ∧
        Tower.StageAmp T₀.pl Tr.pl kk ts ∧
    (min ts (Tr.pl.manStart (kk + 1)) - T₀.pl.t kk ≤ 1.09 / T₀.pl.sigmaFlat (kk - 1)) ∧
    (Tr.pl.manStart (kk + 1) < ts → Tr.pl.Agrad kk (Tr.pl.manStart (kk + 1)) ≤
        Real.exp 0.0064 * T₀.pl.Aflat kk) := by
  have hsub : Icc (T₀.pl.t kk) t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc ht0 le_rfl
  have htsI : ts ∈ Icc (T₀.pl.t kk) t₁ := hts
  have pick : ∀ u, u < ts → ∃ s ∈ Ico (T₀.pl.t kk) ts, u ≤ s := fun u hu ↦
    ⟨max u (T₀.pl.t kk), ⟨le_max_right _ _, max_lt hu htk⟩, le_max_left _ _⟩
  have hψ1 : |deriv Tr.pl.ψ ts| ≤ 1 := by
    have hdiff : ∀ u ∈ Icc (T₀.pl.t kk) t₁, DifferentiableAt ℝ Tr.pl.ψ u := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with h1 | h1
      · rw [← h1]; exact hdiffk
      rcases eq_or_lt_of_le hu.2 with h2 | h2
      · rw [h2]; exact hdifft₁
      exact ((hsmooth.differentiableOn (by simp)) u (hsub hu)).differentiableAt
          (Icc_mem_nhds (ht0.trans_lt h1) h2)
    have hcd : ContinuousOn (derivWithin Tr.pl.ψ (Icc 0 t₁)) (Icc 0 t₁) :=
      hsmooth.continuousOn_derivWithin
        (uniqueDiffOn_Icc (ht0.trans_lt (htk.trans_le hts.2))) (by simp)
    have heq : ∀ u ∈ Icc (T₀.pl.t kk) t₁, deriv Tr.pl.ψ u = derivWithin Tr.pl.ψ (Icc 0 t₁) u :=
      fun u hu ↦
      ((hdiff u hu).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (ht0.trans_lt (htk.trans_le hts.2)) u (hsub hu))).symm
    have hc : ContinuousWithinAt (fun u ↦ |deriv Tr.pl.ψ u|) (Icc (T₀.pl.t kk) ts) ts := by
      have h1 : ContinuousOn (fun u ↦ |derivWithin Tr.pl.ψ (Icc 0 t₁) u|) (Icc (T₀.pl.t kk) t₁) :=
        (continuous_abs.comp_continuousOn hcd).mono hsub
      have h2 : ContinuousOn (fun u ↦ |deriv Tr.pl.ψ u|) (Icc (T₀.pl.t kk) t₁) :=
        h1.congr fun u hu ↦ by rw [heq u hu]
      exact Tower.chain_closed_aux_cwa h2 le_rfl htsI
    exact Tower.chain_closed_aux_le_of_Ico (f := fun u ↦ |deriv Tr.pl.ψ u|) htk hc fun u hu ↦
        (hweak u hu).2.1
  have slice1 : ∀ {F : ℝ → ℝ → (R2 →L[ℝ] R2)} {lo : ℝ}, lo ≤ T₀.pl.t kk →
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc lo t₁ ×ˢ Icc lo t₁) →
      ∀ s' ∈ Icc lo t₁, ContinuousOn (fun u ↦ ‖F u s'‖) (Icc (T₀.pl.t kk) t₁) := by
    intro F lo hlo hF s' hs'
    have hmaps : MapsTo (fun u : ℝ ↦ (u, s')) (Icc (T₀.pl.t kk) t₁) (Icc lo t₁ ×ˢ Icc lo t₁) :=
      fun u hu ↦ ⟨⟨hlo.trans hu.1, hu.2⟩, hs'⟩
    exact (hF.comp (continuousOn_id.prodMk continuousOn_const) hmaps).norm
  have slice2 : ∀ {F : ℝ → ℝ → (R2 →L[ℝ] R2)} {lo : ℝ}, lo ≤ T₀.pl.t kk →
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc lo t₁ ×ˢ Icc lo t₁) →
      ∀ u ∈ Icc lo t₁, ContinuousOn (fun s' ↦ ‖F u s'‖) (Icc (T₀.pl.t kk) t₁) := by
    intro F lo hlo hF u hu
    have hmaps : MapsTo (fun s' : ℝ ↦ (u, s')) (Icc (T₀.pl.t kk) t₁) (Icc lo t₁ ×ˢ Icc lo t₁) :=
      fun s hs ↦ ⟨hu, ⟨hlo.trans hs.1, hs.2⟩⟩
    exact (hF.comp (continuousOn_const.prodMk continuousOn_id) hmaps).norm
  have diag : ∀ {F : ℝ → ℝ → (R2 →L[ℝ] R2)} {lo : ℝ}, lo ≤ T₀.pl.t kk →
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc lo t₁ ×ˢ Icc lo t₁) →
      ContinuousOn (fun u ↦ ‖F u u‖) (Icc (T₀.pl.t kk) t₁) := by
    intro F lo hlo hF
    have hmaps : MapsTo (fun u : ℝ ↦ (u, u)) (Icc (T₀.pl.t kk) t₁) (Icc lo t₁ ×ˢ Icc lo t₁) :=
      fun u hu ↦ ⟨⟨hlo.trans hu.1, hu.2⟩, ⟨hlo.trans hu.1, hu.2⟩⟩
    exact (hF.comp (continuousOn_id.prodMk continuousOn_id) hmaps).norm
  have hH1 : Tower.StageH1 Cg' T₀.pl Tr.pl kk ts := by
    intro m hm1 hm C hC0 hCg h1 h2 s' hs' u hu
    obtain ⟨hRc, -, hGc, -, -⟩ := hcont m hm1 hm
    have htin' := htin m hm1 hm
    have early : ∀ s'' u', Tr.pl.tIn m ≤ s'' → s'' ≤ u' → u' < ts →
        ‖Tr.pl.Rhat m u' s''‖ * Tr.pl.growth m s'' ≤ 1.1 * C * Tr.pl.growth m u' := by
      intro s'' u' h1' h2' h3'
      obtain ⟨s, hs, hus⟩ := pick u' h3'
      exact (hweak s hs).2.2.1 m hm1 hm C hC0 hCg h1 h2 s'' ⟨h1', h2'.trans hus⟩ u' ⟨h2', hus⟩
    rcases eq_or_lt_of_le hu.2 with hut | hut
    · rw [hut]
      rcases eq_or_lt_of_le hs'.2 with hst | hst
      · rw [hst]
        have hf : ContinuousWithinAt (fun v ↦ ‖Tr.pl.Rhat m v v‖ * Tr.pl.growth m v -
            1.1 * C * Tr.pl.growth m v)
            (Icc (T₀.pl.t kk) ts) ts :=
          Tower.chain_closed_aux_cwa (((diag htin' hRc).mul hGc).sub (continuousOn_const.mul hGc))
            le_rfl htsI
        have := Tower.chain_closed_aux_le_of_Ico (f := fun v ↦
            ‖Tr.pl.Rhat m v v‖ * Tr.pl.growth m v -
            1.1 * C * Tr.pl.growth m v)
          (c := 0) htk hf fun v hv ↦ by grind
        linarith
      · have hlo : max s' (T₀.pl.t kk) < ts := max_lt hst htk
        have hs'I : s' ∈ Icc (Tr.pl.tIn m) t₁ := ⟨hs'.1, hs'.2.trans hts.2⟩
        have hf : ContinuousWithinAt (fun v ↦ ‖Tr.pl.Rhat m v s'‖ * Tr.pl.growth m s' -
            1.1 * C * Tr.pl.growth m v)
            (Icc (max s' (T₀.pl.t kk)) ts) ts :=
          Tower.chain_closed_aux_cwa ((((slice1 htin' hRc) s' hs'I).mul continuousOn_const).sub
            (continuousOn_const.mul hGc))
            (le_max_right _ _) htsI
        have := Tower.chain_closed_aux_le_of_Ico (f := fun v ↦
            ‖Tr.pl.Rhat m v s'‖ * Tr.pl.growth m s' - 1.1 * C * Tr.pl.growth m v)
          (c := 0) hlo hf fun v hv ↦ by
          have := early s' v hs'.1 ((le_max_left _ _).trans hv.1) hv.2; linarith
        linarith
    · exact early s' u hs'.1 hu.1 hut
  have hH2 : Tower.StageH2 Tr.pl kk ts := by
    intro m hm1 hm
    obtain ⟨-, hPc, -, hxc, -⟩ := hcont m hm1 hm
    have htin' := htin m hm1 hm
    have earlyP : ∀ s'' u', Tr.pl.tIn m ≤ s'' → Tr.pl.tIn m ≤ u' → s'' < ts → u' < ts →
        ‖Tr.pl.Phi m u' s''‖ ≤ 10 / Tr.pl.psi0 m := by
      intro s'' u' h1' h2' h3' h4'
      obtain ⟨s, hs, hus⟩ := pick (max s'' u') (max_lt h3' h4')
      exact ((hweak s hs).2.2.2.1 m hm1 hm).1 s'' ⟨h1', (le_max_left _ _).trans hus⟩ u' ⟨h2',
          (le_max_right _ _).trans hus⟩
    have earlyX : ∀ u', Tr.pl.tIn m ≤ u' → u' < ts →
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Tr.pl.N m ≤ ‖Tr.pl.xi m u'‖ ∧
        ‖Tr.pl.xi m u'‖ ≤ 6.5 * Tr.pl.N m / Tr.pl.psi0 m := by
      intro u' h1' h2'
      obtain ⟨s, hs, hus⟩ := pick u' h2'
      exact ((hweak s hs).2.2.2.1 m hm1 hm).2 u' ⟨h1', hus⟩
    refine ⟨fun s' hs' u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases eq_or_lt_of_le hu.2 with hut | hut <;> rcases eq_or_lt_of_le hs'.2 with hst | hst
      · rw [hut, hst]
        exact Tower.chain_closed_aux_le_of_Ico (f := fun v ↦ ‖Tr.pl.Phi m v v‖) htk
          (Tower.chain_closed_aux_cwa (diag htin' hPc) le_rfl htsI)
          fun v hv ↦ earlyP v v (htin'.trans hv.1) (htin'.trans hv.1) hv.2 hv.2
      · rw [hut]
        have hlo : max s' (T₀.pl.t kk) < ts := max_lt hst htk
        exact Tower.chain_closed_aux_le_of_Ico (f := fun v ↦ ‖Tr.pl.Phi m v s'‖) hlo
          (Tower.chain_closed_aux_cwa ((slice1 htin' hPc) s' ⟨hs'.1, hs'.2.trans hts.2⟩)
            (le_max_right _ _) htsI)
          fun v hv ↦ earlyP s' v hs'.1 (htin'.trans ((le_max_right _ _).trans hv.1)) hst hv.2
      · rw [hst]
        have hlo : max u (T₀.pl.t kk) < ts := max_lt hut htk
        exact Tower.chain_closed_aux_le_of_Ico (f := fun v ↦ ‖Tr.pl.Phi m u v‖) hlo
          (Tower.chain_closed_aux_cwa ((slice2 htin' hPc) u ⟨hu.1, hu.2.trans hts.2⟩)
            (le_max_right _ _) htsI)
          fun v hv ↦ earlyP v u (htin'.trans ((le_max_right _ _).trans hv.1)) hu.1 hv.2 hut
      · exact earlyP s' u hs'.1 hu.1 hst hut
    · rcases eq_or_lt_of_le hu.2 with hut | hut
      · rw [hut]
        exact Tower.chain_closed_aux_mem_Icc_of_Ico (f := fun v ↦ ‖Tr.pl.xi m v‖) htk
            (Tower.chain_closed_aux_cwa hxc le_rfl htsI)
          fun v hv ↦ earlyX v (htin'.trans hv.1) hv.2
      · exact earlyX u hu.1 hut
  have hAmp : Tower.StageAmp T₀.pl Tr.pl kk ts := by
    intro m hm1 hm u hu
    obtain ⟨-, -, hGc, -, -⟩ := hcont m hm1 hm
    have early : ∀ u', T₀.pl.t kk ≤ u' → u' < ts →
        Real.exp (-2e-8) ≤ Tr.pl.Theta m u' / Tr.pl.Theta m (Tr.pl.t m) ∧
        Tr.pl.Theta m u' / Tr.pl.Theta m (Tr.pl.t m) ≤ Real.exp 2e-8 := by
      intro u' h1' h2'
      obtain ⟨s, hs, hus⟩ := pick u' h2'
      exact (hweak s hs).2.2.2.2.1 m hm1 hm u' ⟨h1', hus⟩
    rcases eq_or_lt_of_le hu.2 with hut | hut
    · rw [hut]
      have hTheta : ContinuousOn (Tr.pl.Theta m) (Icc (T₀.pl.t kk) t₁) := by
        have heq : Tr.pl.Theta m = fun s ↦
            Tower.TowerData.sgnAmp * (Tr.pl.ramp m s *
              (Tr.pl.P m).thetaSeed * Tr.pl.growth m s) := by
          funext s; simp [Tower.TowerData.Theta, show m ≠ 0 by omega]
        rw [heq]
        have hramp : ContinuousOn (Tr.pl.ramp m) (Icc (T₀.pl.t kk) t₁) :=
          (Pr.hw.smooth.continuous.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
        exact continuousOn_const.mul (((hramp.mul continuousOn_const)).mul hGc)
      have hf : ContinuousWithinAt (fun v ↦ Tr.pl.Theta m v / Tr.pl.Theta m (Tr.pl.t m))
          (Icc (T₀.pl.t kk) ts) ts :=
        Tower.chain_closed_aux_cwa (hTheta.div_const _) le_rfl htsI
      exact Tower.chain_closed_aux_mem_Icc_of_Ico (f := fun v ↦
          Tr.pl.Theta m v / Tr.pl.Theta m (Tr.pl.t m)) htk hf
        fun v hv ↦ early v hv.1 hv.2
    · exact early u hu.1 hut
  have hLen1 : min ts (Tr.pl.manStart (kk + 1)) - T₀.pl.t kk ≤ 1.09 / T₀.pl.sigmaFlat (kk - 1) := by
    by_cases hms : Tr.pl.manStart (kk + 1) < ts
    · obtain ⟨s, hs, hus⟩ := pick _ hms
      have h := (hweak s hs).2.2.2.2.2.1
      rw [min_eq_right hus] at h
      rw [min_eq_right hms.le]; exact h
    · push Not at hms
      rw [min_eq_left hms]
      have hf : ContinuousWithinAt (fun u ↦ u - T₀.pl.t kk) (Icc (T₀.pl.t kk) ts) ts :=
        (continuous_id.sub continuous_const).continuousWithinAt
      exact Tower.chain_closed_aux_le_of_Ico (f := fun u ↦ u - T₀.pl.t kk) htk hf fun u hu ↦ by
        have h := (hweak u hu).2.2.2.2.2.1
        rw [min_eq_left (hu.2.le.trans hms)] at h; exact h
  have hLen2 : Tr.pl.manStart (kk + 1) < ts → Tr.pl.Agrad kk (Tr.pl.manStart (kk + 1)) ≤
      Real.exp 0.0064 * T₀.pl.Aflat kk := by
    intro hms
    obtain ⟨s, hs, hus⟩ := pick _ hms
    exact (hweak s hs).2.2.2.2.2.2 hus
  exact ⟨hψ1, hH1, hH2, hAmp, hLen1, hLen2⟩

end Chain
end Tower
end EulerBlowup.Ring
