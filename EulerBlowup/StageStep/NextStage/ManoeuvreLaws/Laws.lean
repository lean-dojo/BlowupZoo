/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.Landing.Prefix.DressingBounds
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates

public import EulerBlowup.StageStep.NextStage.ManoeuvreBudget
import EulerBlowup.StageStep.NextStage.OlderLayerInputs
import CAS.CEGA
import EulerBlowup.StageStep.NextStage.RecipeRow.Antecedents

/-!
# The laws of the ring manoeuvre

`manR_laws` gives the laws that drive the manoeuvre on the step up to `ts`: the wave vectors are
transported by their background gradients, the parent shear obeys the lever law, the parent
amplitude follows its amplitude law and the growth of the child solves its linear system. With the
records and the tilt bounds of the step the parent amplitude stays above `1 / 2`
(`manR_AgradHalf`), and the child conjugation factor stays within `10⁻⁶` of `1` (`manR_conjChild`).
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

/-- A function that is `C^∞` jointly in time and space is differentiable in space at each fixed
time. -/
private theorem manR_AgradHalf_aux_sliceDiff {f : ℝ → R2 → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ f p.1 p.2) (Icc a b ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc a b) (x : R2) : DifferentiableAt ℝ (f t) x := by
  have hmaps : MapsTo (fun y : R2 ↦ ((t, y) : ℝ × R2)) univ (Icc a b ×ˢ univ) :=
    fun y _ ↦ ⟨ht, trivial⟩
  have hc : ContDiffOn ℝ ∞ (fun y : R2 ↦ f t y) univ :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps
  exact ((contDiffOn_univ.1 hc).differentiable (by simp)).differentiableAt

/-- The parent amplitude stays above one half: with the records and the tilt bounds of the step,
`Agrad k u ≥ 1/2` on `[t k, ts]`. -/
theorem manR_AgradHalf
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2)) :
    ∀ u ∈ Icc (T.pl.t k) ts, 1 / 2 ≤ T'.pl.Agrad k u := by
  intro u hu
  obtain ⟨hκ, hk, htk', ht0D, htks, htst, htInk1, htInk, htkm1, hlay, -, -,
      hψ0, hσpos1, hεold, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hP, -, -, -, -, -, -⟩ :=
    chainR_drive_exit_s_tr_1_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun ts hts
  have hSR := hD.state.1
  have hk0 : k ≠ 0 := by omega
  have htIn_le : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  have htkI : T.pl.t k ∈ Icc (T.pl.t k) ts := ⟨le_rfl, htks⟩
  obtain ⟨-, -, hAk0, hAold, -, hsumA, hrho, hApos⟩ :=
    manR_sched_aux_windows K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
    aPrevNext c T' t₁ ts hD hrun hts hrec (T.pl.t k) htkI
  obtain ⟨-, -, hAku, -, -, -, -, -⟩ :=
    manR_sched_aux_windows K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext
    c T' t₁ ts hD hrun hts hrec u hu
  have hAfk : 0 < T'.pl.Aflat k := hApos k le_rfl
  have hrun' := hrun
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnk, -⟩ := hrun'
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
  obtain ⟨Rg, hKg, -, Kg, hRHg, -⟩ := (hgrow ts ⟨htk, le_rfl⟩).1
  have htIn0 : ∀ j, j ≤ k + 1 → 0 ≤ T'.pl.tIn j := fun j hj ↦ hreg.tIn_nonneg j hj
  have hltk1 : T'.pl.tIn (k + 1) < t₁ := by rw [htInk1]; exact htk.trans_le htst
  have hI : T'.pl.tIn (k + 1) ∈ Icc (0 : ℝ) t₁ := ⟨htIn0 (k + 1) le_rfl, hltk1.le⟩
  have hflat : HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc (T'.pl.tIn (k + 1))) :=
    chainR_burnin_aux_flat b T' hB'.GamBar_eq _ (hreg.siteOK _ hI)
  have hins : T'.node (k + 1) (T'.pl.tIn (k + 1)) = T'.xc (T'.pl.tIn (k + 1)) :=
    hnk.insert (k + 1) (by omega) le_rfl (by rw [htInk1]; exact htks.trans htst)
  have hθdiff : ∀ i < k + 1, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn (k + 1))) 0 := fun i hi ↦
    manR_AgradHalf_aux_sliceDiff (hreg.thL i (by omega)) _
      ⟨hreg.tIn_mono i (k + 1) hi.le le_rfl, hltk1.le⟩ 0
  have hA4 : 1 ≤ T'.pl.Aflat4 (k + 1) := by
    have h := hRHg.gauge.Aflat.1
    rw [(K0e_nbg_Aflat T' (k + 1) ts (by rw [htInk1]; exact htks) hflat.fderiv
        hflat.differentiableAt hθdiff hins).1] at h
    exact h
  have hA4def : T'.pl.Aflat4 (k + 1) = ‖T'.pl.Glt (k + 1) (T.pl.t k)‖ := by
    unfold Tower.TowerData.Aflat4; rw [htInk1]
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), T'.pl.Agrad i (T.pl.t k) with hS
  have hAnn : ∀ i, i < k + 1 → 0 ≤ T'.pl.Agrad i (T.pl.t k) := by
    intro i hi
    rcases Nat.lt_or_ge i k with h | h
    · exact (hAold i h).1
    · have : i = k := by omega
      subst this
      exact le_trans (mul_nonneg (Real.exp_pos _).le hAfk.le) hAk0.1
  have hAleS : ∀ i, i < k + 1 → T'.pl.Agrad i (T.pl.t k) ≤ S := fun i hi ↦
    Finset.single_le_sum (fun j hj ↦ hAnn j (Finset.mem_range.1 hj)) (Finset.mem_range.2 hi)
  have hjets : ∀ i', i' < k + 1 → SiteJetBoundsRing T' (T'.epsJRing Cε) i' (T.pl.t k) :=
    fun i' hi' ↦
    (hrec (T.pl.t k) htkI).2.2 i' (by omega)
  have hepsEq : ∀ i, 1 ≤ i → i ≤ k → T'.epsJRing Cε i = T.pl.epsJ Cε i := by
    intro i h1 hi
    rw [K0i_epsJRing_succ T' Cε i h1]
    simp only [Tower.TowerData.epsJ, Tower.TowerData.gaugeJ, (hsc1 i hi).2.2.2.1, (hP i hi).2.1]
  have heps0 : 0 ≤ T'.epsJRing Cε 0 ∧ T'.epsJRing Cε 0 ≤ 1e-10 := by
    have h := hD.eps0
    have : T'.epsJRing Cε 0 = T.epsJRing Cε 0 := by
      unfold TowerData.epsJRing TowerData.gaugeL TowerData.betaL
      rw [ite_eq_left rfl, ite_eq_left rfl, (hsc1 1 hk).2.2.2.1, (hP 1 hk).2.1]
    rw [this]; exact ⟨h.1, h.2.1⟩
  have hU := Tower.abs10UpTo_of_sched T.pl Cε (k + 1) hD.abs10
  have hepsnn : ∀ i', i' < k + 1 → 0 ≤ T'.epsJRing Cε i' := by
    intro i' hi'
    rcases Nat.eq_zero_or_pos i' with h0 | hpos
    · rw [h0]; exact heps0.1
    · rw [hepsEq i' hpos (by omega)]; exact (hU.2.1 i' (by omega)).1
  have hepsSum : ∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i ≤ 2e-8 := by
    have hsumT : ∑ j ∈ Finset.range (k + 1), T.pl.epsJ Cε j ≤ 1.84e-8 := by
      have := hU.2.2; rw [div_le_iff₀ (by norm_num)] at this; linarith
    have hT0 : T.pl.epsJ Cε 0 = 0 := hU.1
    rw [Finset.sum_range_succ'] at hsumT ⊢
    rw [hT0, add_zero] at hsumT
    have heq : ∑ i ∈ Finset.range k, T'.epsJRing Cε (i + 1) = ∑ i ∈ Finset.range k,
        T.pl.epsJ Cε (i + 1) :=
      Finset.sum_congr rfl fun i hi ↦ hepsEq (i + 1) (by omega)
        (by have := Finset.mem_range.1 hi; omega)
    rw [heq]; linarith [heps0.2]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hσsum, -, -, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hσnn : ∀ i, 0 ≤ T'.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have hσk1k : T'.pl.sigmaFlat (k - 1) ≤ T'.pl.sigmaFlat k := by
    unfold Tower.TowerData.sigmaFlat
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hκ.le)
    have := (hApos (k - 1) (by omega)).le; linarith [hrho]
  have hσ : ∀ i', i' < k + 1 → T'.pl.sigmaFlat i' ≤ T'.pl.sigmaFlat (k + 1 - 1) := by
    intro i' hi'
    rw [show k + 1 - 1 = k by omega]
    rcases Nat.lt_or_ge i' (k - 1) with h | h
    · have h1 : T'.pl.sigmaFlat i' ≤ ∑ i ∈ Finset.range (k - 1), T'.pl.sigmaFlat i :=
        Finset.single_le_sum (fun j _ ↦ hσnn j) (Finset.mem_range.2 h)
      have h2 : T'.pl.sigmaFlat (k - 1) ≥ 0 := hσnn _
      linarith
    · rcases Nat.lt_or_ge i' k with h' | h'
      · have : i' = k - 1 := by omega
        rw [this]; exact hσk1k
      · have : i' = k := by omega
        rw [this]
  have hK13 :=
    (K13_siteErr_le_ring T' (T'.epsJRing Cε) (k + 1) (T.pl.t k) S hjets hepsnn hσ hAleS).2
  have hGM : ‖TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k)‖ ≤ S := by
    unfold TowerEstimates.TowerData.GM
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]; rfl
  have hεup : 1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) (k + 1) = ∑ i ∈ Finset.range (k + 1),
      T'.epsJRing Cε i := by
    unfold TowerEstimates.epsUpTo; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
        ?_; field_simp
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ hAnn i (Finset.mem_range.1 hi)
  have hGlt : ‖T'.pl.Glt (k + 1) (T.pl.t k)‖ ≤ (1 + 2e-8) * S := by
    have h1 : ‖T'.pl.Glt (k + 1) (T.pl.t k)‖ ≤
        ‖TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k)‖ +
        ‖T'.pl.Glt (k + 1) (T.pl.t k) - TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k)‖ := by
      have := norm_add_le (TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k))
          (T'.pl.Glt (k + 1) (T.pl.t k) -
          TowerEstimates.TowerData.GM T'.pl (k + 1) (T.pl.t k))
      rwa [add_sub_cancel] at this
    have h2 : 1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) (k + 1) * S ≤ 2e-8 * S := by
      rw [hεup]; exact mul_le_mul_of_nonneg_right hepsSum hS0
    linarith
  have hsumOld : ∑ i ∈ Finset.range k, T'.pl.Agrad i (T.pl.t k) ≤
      Real.exp 0.123 * ((1 + 2e-10) * T'.pl.Aflat (k - 1)) := by
    calc ∑ i ∈ Finset.range k, T'.pl.Agrad i (T.pl.t k) ≤ ∑ i ∈ Finset.range k,
          Real.exp 0.123 * T'.pl.Aflat i :=
          Finset.sum_le_sum fun i hi ↦ (hAold i (Finset.mem_range.1 hi)).2
      _ = Real.exp 0.123 * ∑ i ∈ Finset.range k, T'.pl.Aflat i := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumA (Real.exp_pos _).le
  obtain ⟨-, -, -, -, -, he6, he123⟩ := Tower.chain_drive_man_budget_aux_expnum
  have hAfk1 : 0 ≤ T'.pl.Aflat (k - 1) := (hApos (k - 1) (by omega)).le
  have h1 : Real.exp 0.123 * ((1 + 2e-10) * T'.pl.Aflat (k - 1)) ≤
      1.1403 * ((1 + 2e-10) * T'.pl.Aflat (k - 1)) :=
    mul_le_mul_of_nonneg_right he123 (by positivity)
  have h2 : Real.exp 0.123 * T'.pl.Aflat k ≤ 1.1403 * T'.pl.Aflat k :=
    mul_le_mul_of_nonneg_right he123 hAfk.le
  have hSle : S ≤ 1.141 * T'.pl.Aflat k := by
    have hsplit : S = ∑ i ∈ Finset.range k, T'.pl.Agrad i (T.pl.t k) + T'.pl.Agrad k (T.pl.t k) :=
      Finset.sum_range_succ _ _
    rw [hsplit]; linarith
  have h3 : 0.999 * T'.pl.Aflat k ≤ Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat k :=
    mul_le_mul_of_nonneg_right he6 hAfk.le
  linarith [hAku.1]

/-- The child conjugation factor stays close to 1: if the growing-layer property holds on
`(t k, ts]`, then `|conjFactor (k + 1) u - 1| ≤ 10⁻⁶` on `[t k, ts]`. -/
theorem manR_conjChild
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts,
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s) :
    ∀ u ∈ Icc (T.pl.t k) ts, |T'.conjFactor (k + 1) u - 1| ≤ 1e-6 := by
  intro u hu
  obtain ⟨_, _, _, _, htks, htst, htInk1, _, _, -, -, -, -, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨Rg, _, -, Kg, _, -, εg, -, hDg⟩ := (hgrow ts ⟨htk, le_rfl⟩).1
  have huE : u ∈ Icc (T'.pl.tIn (k + 1)) ts := ⟨by rw [htInk1]; exact hu.1, hu.2⟩
  have hconj := conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
      (k + 1) le_rfl ts
    ⟨by rw [htInk1]; exact htks, htst⟩ u huE
  have hint : IntervalIntegrable (T'.nbg (k + 1) ts).mu volume (T'.pl.tIn (k + 1)) ts := hDg.mu_int
  have hx : |(T'.nbg (k + 1) ts).imu u| ≤ 1e-7 := by
    change |∫ s in (T'.pl.tIn (k + 1))..u, (T'.nbg (k + 1) ts).mu s| ≤ 1e-7
    calc |∫ s in (T'.pl.tIn (k + 1))..u, (T'.nbg (k + 1) ts).mu s| ≤ ∫ s in (T'.pl.tIn (k + 1))..u,
          |(T'.nbg (k + 1) ts).mu s| :=
          intervalIntegral.abs_integral_le_integral_abs huE.1
      _ ≤ ∫ s in (T'.pl.tIn (k + 1))..ts, |(T'.nbg (k + 1) ts).mu s| := by
          refine intervalIntegral.integral_mono_interval le_rfl huE.1 huE.2 ?_ hint.abs
          exact Filter.Eventually.of_forall fun x ↦ abs_nonneg _
      _ ≤ 1e-7 := hDg.mu_small
  rw [hconj]
  have h1 : |(T'.nbg (k + 1) ts).imu u| ≤ 1 := hx.trans (by norm_num)
  have h2 := Real.abs_exp_sub_one_le h1
  linarith

/-- The lever law of the parent shear: along a kinematic parent with the conjugation identity,
`Omega k' = κc Agrad k sin (tauTilt k) · kappaC / (κc conjFactor k)` on `(tk, ts)`. -/
private theorem manR_laws_aux_lever (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (hκ : 0 < κc) (t₁ tk : ℝ)
    (htIn : T'.pl.tIn k ≤ tk) (ts : ℝ) (htks : tk ≤ ts) (hts1 : ts ≤ t₁)
    (hramp : ∀ u, tk ≤ u → T'.pl.ramp k u = 1)
    (R : Layer.NodeRecipeKin κc (T'.pl.P k).M (T'.nbg k t₁)) (hKR : T'.IsKinOnRing k t₁ R)
    (hwf : (T'.nbg k t₁).WellFormed)
    (hσ : (T'.nbg k t₁).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 k)) (hA4 : 0 < T'.pl.Aflat4 k)
    (hxi : ∀ u ∈ Icc tk ts, T'.pl.xiN k u ≠ 0) (hΘ : ∀ u ∈ Icc tk ts, T'.pl.Theta k u < 0)
    (hφ : ∀ u ∈ Icc tk ts, -(Real.pi / 2) < T'.pl.phiAng k u)
    (hconj : ∀ u ∈ Icc (T'.pl.tIn k) t₁, T'.conjFactor k u = Real.exp ((T'.nbg k t₁).imu u)) :
    ∀ u ∈ Ioo tk ts, HasDerivAt (T'.pl.Omega k)
      (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
        ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u := by
  have hk0 : k ≠ 0 := by omega
  have hμ := K2_amp_ode_ring_aux_mu_cont T' k t₁ hwf
  have hprop := Layer.Rtil_prop R hμ
  have hJ : Icc (T'.nbg k t₁).tIn (T'.nbg k t₁).τ = Icc (T'.pl.tIn k) t₁ := rfl
  have hsJ : T'.pl.tIn k ∈ Icc (T'.pl.tIn k) t₁ := ⟨le_rfl, htIn.trans (htks.trans hts1)⟩
  have hReq : ∀ s ∈ Icc (T'.pl.tIn k) t₁, R.Rtil s (T'.pl.tIn k) = T'.pl.Rhat k s (T'.pl.tIn k) :=
    fun s hs ↦ hKR.Rtil_eq (T'.pl.tIn k) hsJ s hs
  have hode : ∀ t ∈ Icc (T'.pl.tIn k) t₁, HasDerivWithinAt (T'.pl.whatD k)
      ((T'.nbg k t₁).sigma κc * R.bc t * T'.pl.growth k t) (Icc (T'.pl.tIn k) t₁) t := by
    intro t ht
    have heqn := hprop.eqn (T'.pl.tIn k) (by rw [hJ]; exact hsJ) t (by rw [hJ]; exact ht)
    rw [hJ] at heqn
    have h1 : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k))
        ((((T'.nbg k t₁).sigma κc • ampGen (R.ac t) (R.bc t)).comp (T'.pl.Rhat k t (T'.pl.tIn k))))
          (Icc (T'.pl.tIn k) t₁) t := by
      rw [← hReq t ht]
      exact heqn.congr_of_mem (fun τ hτ ↦ (hReq τ hτ).symm) ht
    have hvec : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k) (e 0))
        ((((T'.nbg k t₁).sigma κc • ampGen (R.ac t) (R.bc t)).comp
          (T'.pl.Rhat k t (T'.pl.tIn k))) (e 0))
        (Icc (T'.pl.tIn k) t₁) t := by
      simpa using h1.clm_apply (hasDerivWithinAt_const t _ (e 0))
    have h2 := Tower.hasDerivWithinAt_apply_coord hvec 1
    refine h2.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2, mul_assoc]
    rfl
  intro u hu
  have huJ : u ∈ Icc (T'.pl.tIn k) t₁ := ⟨htIn.trans hu.1.le, hu.2.le.trans hts1⟩
  have hnhds : Icc (T'.pl.tIn k) t₁ ∈ 𝓝 u :=
    Icc_mem_nhds (lt_of_le_of_lt htIn hu.1) (lt_of_lt_of_le hu.2 hts1)
  have hW : HasDerivAt (T'.pl.whatD k) ((T'.nbg k t₁).sigma κc * R.bc u * T'.pl.growth k u) u :=
    (hode u huJ).hasDerivAt hnhds
  have hev : T'.pl.Omega k =ᶠ[𝓝 u] fun t ↦
      (Tower.TowerData.sgnAmp * T'.pl.nu k * (T'.pl.P k).thetaSeed) * T'.pl.whatD k t := by
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    unfold Tower.TowerData.Omega
    rw [ite_eq_right hk0, hramp t (le_of_lt ht)]
    ring
  have hΩ : HasDerivAt (T'.pl.Omega k)
      ((Tower.TowerData.sgnAmp * T'.pl.nu k * (T'.pl.P k).thetaSeed) *
        ((T'.nbg k t₁).sigma κc * R.bc u * T'.pl.growth k u)) u :=
    (hW.const_mul _).congr_of_eventuallyEq hev
  refine hΩ.congr_deriv ?_
  have hN : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hnu : T'.pl.nu k = T'.pl.N k * Real.sqrt (κc / T'.pl.Aflat4 k) := rfl
  have hνσ : T'.pl.nu k * (T'.nbg k t₁).sigma κc = T'.pl.N k * κc := by
    rw [hnu, hσ, mul_assoc, ← Real.sqrt_mul (div_pos hκ hA4).le]
    rw [show κc / T'.pl.Aflat4 k * (κc * T'.pl.Aflat4 k) = κc ^ 2 by field_simp]
    rw [Real.sqrt_sq hκ.le]
  have hΘeq : T'.pl.Theta k u =
      Tower.TowerData.sgnAmp * ((T'.pl.P k).thetaSeed * T'.pl.growth k u) := by
    unfold Tower.TowerData.Theta; rw [ite_eq_right hk0, hramp u hu.1.le]; ring
  have hx : T'.pl.xiN k u = Layer.xiN R.Xt u := hKR.xiN_eq u huJ
  have hb0 : R.b0 u = T'.pl.xiN k u 0 := by
    change Layer.xiN R.Xt u 0 = _; rw [← hx]
  have hex := (hKR.exact u (by rw [hJ]; exact huJ)).2
  have hbd : R.bd u = (T'.nbg k t₁).kappaC u * T'.pl.xiN k u 0 / κc := by
    have : κc * R.b u = (T'.nbg k t₁).kappaC u * R.b0 u := hex
    rw [hb0] at this
    change R.b u = _
    field_simp
    linarith [this]
  have hbc : R.bc u = (T'.nbg k t₁).kappaC u * T'.pl.xiN k u 0 / κc * (T'.conjFactor k u)⁻¹ := by
    change R.bd u * Real.exp (-(T'.nbg k t₁).imu u) = _
    rw [hbd, Real.exp_neg, ← hconj u huJ]
  have hkap : (T'.nbg k t₁).kappaC u = (T'.nbg k u).kappaC u :=
    (manR_laws_aux_kread T' k t₁ u huJ.1 huJ.2).1
  have hne := hxi u ⟨hu.1.le, hu.2.le⟩
  obtain ⟨hc, -, htilt⟩ := TowerEstimates.tilt_geometry (T'.pl.xiN k u) hne
  have hτeq : T'.pl.tauTilt k u = T'.pl.phiAng k u - Real.pi / 2 := htilt (hφ u ⟨hu.1.le, hu.2.le⟩)
  have hcos : Real.cos (T'.pl.phiAng k u) = -Real.sin (T'.pl.tauTilt k u) := by
    rw [hτeq, ← Real.cos_add_pi_div_two]; ring_nf
  have hx0 : T'.pl.xiN k u 0 = ‖T'.pl.xiN k u‖ * -Real.sin (T'.pl.tauTilt k u) := by
    rw [← hcos]; exact hc
  have hnorm : ‖T'.pl.xi k u‖ = T'.pl.N k * ‖T'.pl.xiN k u‖ := by
    change ‖T'.pl.N k • T'.pl.xiN k u‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  have hAg : T'.pl.Agrad k u = -T'.pl.Theta k u * (T'.pl.N k * ‖T'.pl.xiN k u‖) := by
    unfold Tower.TowerData.Agrad; rw [hnorm, abs_of_neg (hΘ u ⟨hu.1.le, hu.2.le⟩)]
  have hcpos : 0 < T'.conjFactor k u := by rw [hconj u huJ]; exact Real.exp_pos _
  rw [hbc, hkap, hAg, hx0]
  have hθg : (T'.pl.P k).thetaSeed * T'.pl.growth k u =
      Tower.TowerData.sgnAmp * T'.pl.Theta k u := by
    rw [hΘeq]; unfold Tower.TowerData.sgnAmp; ring
  calc Tower.TowerData.sgnAmp * T'.pl.nu k * (T'.pl.P k).thetaSeed *
        ((T'.nbg k t₁).sigma κc *
          ((T'.nbg k u).kappaC u * (‖T'.pl.xiN k u‖ * -Real.sin (T'.pl.tauTilt k u)) / κc *
          (T'.conjFactor k u)⁻¹) * T'.pl.growth k u)
        = (T'.pl.nu k * (T'.nbg k t₁).sigma κc) *
          (Tower.TowerData.sgnAmp * ((T'.pl.P k).thetaSeed * T'.pl.growth k u)) *
          ((T'.nbg k u).kappaC u * (‖T'.pl.xiN k u‖ * -Real.sin (T'.pl.tauTilt k u)) / κc *
            (T'.conjFactor k u)⁻¹) := by ring
    _ = _ := by grind

/-- The linear system of the child: `growth'` is `√(κc Aflat4 (k + 1))` times the feed
`-⟨perp xiN, G⟩ / (‖xiN‖² Aflat4)` times `whatD`, and `whatD'` is the same rate times the buoyancy
ratio times `xiN 0 · growth`. -/
private theorem manR_laws_aux_child (T' : TowerData g κc Pr) (k : ℕ) (hκ : 0 < κc) (t₁ : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁))
    (hKR : T'.IsKinOnRing (k + 1) t₁ R)
    (hwf : (T'.nbg (k + 1) t₁).WellFormed)
    (hAf : (T'.nbg (k + 1) t₁).Aflat = T'.pl.Aflat4 (k + 1))
    (hσ : (T'.nbg (k + 1) t₁).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 (k + 1)))
    (hconj : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) t₁, T'.conjFactor (k + 1) u =
      Real.exp ((T'.nbg (k + 1) t₁).imu u)) :
    ∀ u ∈ Ioo (T'.pl.tIn (k + 1)) t₁,
      HasDerivAt (T'.pl.growth (k + 1)) (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
        T'.conjFactor (k + 1) u *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
          (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        T'.pl.whatD (k + 1) u) u ∧
      HasDerivAt (T'.pl.whatD (k + 1)) (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
        ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) * (T'.pl.xiN (k + 1) u) 0 *
          T'.pl.growth (k + 1) u) u := by
  have hμ := K2_amp_ode_ring_aux_mu_cont T' (k + 1) t₁ hwf
  have hprop := Layer.Rtil_prop R hμ
  have hJ : Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ = Icc (T'.pl.tIn (k + 1)) t₁ := rfl
  intro u hu
  have huJ : u ∈ Icc (T'.pl.tIn (k + 1)) t₁ := ⟨hu.1.le, hu.2.le⟩
  have hsJ : T'.pl.tIn (k + 1) ∈ Icc (T'.pl.tIn (k + 1)) t₁ := ⟨le_rfl, huJ.1.trans huJ.2⟩
  have hReq : ∀ s ∈ Icc (T'.pl.tIn (k + 1)) t₁, R.Rtil s (T'.pl.tIn (k + 1)) =
      T'.pl.Rhat (k + 1) s (T'.pl.tIn (k + 1)) :=
    fun s hs ↦ hKR.Rtil_eq (T'.pl.tIn (k + 1)) hsJ s hs
  have heqn := hprop.eqn (T'.pl.tIn (k + 1)) (by rw [hJ]; exact hsJ) u (by rw [hJ]; exact huJ)
  rw [hJ] at heqn
  have h1 : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat (k + 1) τ (T'.pl.tIn (k + 1)))
      ((((T'.nbg (k + 1) t₁).sigma κc • ampGen (R.ac u) (R.bc u)).comp
        (T'.pl.Rhat (k + 1) u (T'.pl.tIn (k + 1))))) (Icc (T'.pl.tIn (k + 1)) t₁) u := by
    rw [← hReq u huJ]
    exact heqn.congr_of_mem (fun τ hτ ↦ (hReq τ hτ).symm) huJ
  have hvec : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat (k + 1) τ (T'.pl.tIn (k + 1)) (e 0))
      ((((T'.nbg (k + 1) t₁).sigma κc • ampGen (R.ac u) (R.bc u)).comp
        (T'.pl.Rhat (k + 1) u (T'.pl.tIn (k + 1)))) (e 0))
      (Icc (T'.pl.tIn (k + 1)) t₁) u := by
    simpa using h1.clm_apply (hasDerivWithinAt_const u _ (e 0))
  have hnhds : Icc (T'.pl.tIn (k + 1)) t₁ ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have hG : HasDerivAt (T'.pl.growth (k + 1))
      ((T'.nbg (k + 1) t₁).sigma κc * (R.ac u * T'.pl.whatD (k + 1) u)) u := by
    have h2 := (Tower.hasDerivWithinAt_apply_coord hvec 0).hasDerivAt hnhds
    refine h2.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1]
    rfl
  have hW : HasDerivAt (T'.pl.whatD (k + 1))
      ((T'.nbg (k + 1) t₁).sigma κc * (R.bc u * T'.pl.growth (k + 1) u)) u := by
    have h2 := (Tower.hasDerivWithinAt_apply_coord hvec 1).hasDerivAt hnhds
    refine h2.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2]
    rfl
  have hx : T'.pl.xiN (k + 1) u = Layer.xiN R.Xt u := hKR.xiN_eq u huJ
  obtain ⟨hexa, hexb⟩ := hKR.exact u (by rw [hJ]; exact huJ)
  have hGcl : (T'.nbg (k + 1) t₁).G u = (T'.nbg (k + 1) u).G u :=
    (K0c_nbg_clamp T' (k + 1) t₁ u huJ.2).2
  have hac : R.ac u = -(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
      (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1)) *
      T'.conjFactor (k + 1) u := by
    change R.ad u * Real.exp ((T'.nbg (k + 1) t₁).imu u) = _
    have : R.ad u = R.a0 u := hexa
    rw [this, hconj u huJ]
    change Layer.aCoef (T'.nbg (k + 1) t₁).toBackground R.Xt u * _ = _
    unfold Layer.aCoef
    rw [← hx, hAf, hGcl]
  have hbc : R.bc u = (T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) *
      T'.pl.xiN (k + 1) u 0 := by
    change R.bd u * Real.exp (-(T'.nbg (k + 1) t₁).imu u) = _
    have hb0 : R.b0 u = T'.pl.xiN (k + 1) u 0 := by change Layer.xiN R.Xt u 0 = _; rw [← hx]
    have hb : κc * R.b u = (T'.nbg (k + 1) t₁).kappaC u * R.b0 u := hexb
    have hbd : R.bd u = (T'.nbg (k + 1) t₁).kappaC u * T'.pl.xiN (k + 1) u 0 / κc := by
      change R.b u = _; rw [hb0] at hb; field_simp; linarith [hb]
    rw [hbd, Real.exp_neg, ← hconj u huJ, (manR_laws_aux_kread T' (k + 1) t₁ u huJ.1 huJ.2).1]
    field_simp
  refine ⟨hG.congr_deriv ?_, hW.congr_deriv ?_⟩
  · rw [hσ, hac]; ring
  · rw [hσ, hbc]; ring

/-- The amplitude law of the parent: `Theta k' = conjFactor k · (-⟨perp xi, G⟩ / ‖xi‖²) · Omega k`
on `(tk, ts)`. -/
private theorem manR_laws_aux_theta (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (hκ : 0 < κc) (t₁ tk : ℝ)
    (htIn : T'.pl.tIn k ≤ tk) (ts : ℝ) (htks : tk ≤ ts) (hts1 : ts ≤ t₁)
    (hramp : ∀ u, tk ≤ u → T'.pl.ramp k u = 1)
    (R : Layer.NodeRecipeKin κc (T'.pl.P k).M (T'.nbg k t₁)) (hKR : T'.IsKinOnRing k t₁ R)
    (hwf : (T'.nbg k t₁).WellFormed)
    (hAf : (T'.nbg k t₁).Aflat = T'.pl.Aflat4 k)
    (hσ : (T'.nbg k t₁).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 k)) (hA4 : 0 < T'.pl.Aflat4 k)
    (hxi : ∀ u ∈ Icc tk ts, T'.pl.xiN k u ≠ 0)
    (hconj : ∀ u ∈ Icc (T'.pl.tIn k) t₁, T'.conjFactor k u = Real.exp ((T'.nbg k t₁).imu u)) :
    ∀ u ∈ Ioo tk ts, HasDerivAt (T'.pl.Theta k)
      (T'.conjFactor k u *
        (-(inner ℝ (perp (T'.pl.xi k u)) ((T'.nbg k u).G u)) / ‖T'.pl.xi k u‖ ^ 2) *
        T'.pl.Omega k u) u := by
  have hk0 : k ≠ 0 := by omega
  have hμ := K2_amp_ode_ring_aux_mu_cont T' k t₁ hwf
  have hprop := Layer.Rtil_prop R hμ
  have hJ : Icc (T'.nbg k t₁).tIn (T'.nbg k t₁).τ = Icc (T'.pl.tIn k) t₁ := rfl
  have hsJ : T'.pl.tIn k ∈ Icc (T'.pl.tIn k) t₁ := ⟨le_rfl, htIn.trans (htks.trans hts1)⟩
  have hReq : ∀ s ∈ Icc (T'.pl.tIn k) t₁, R.Rtil s (T'.pl.tIn k) = T'.pl.Rhat k s (T'.pl.tIn k) :=
    fun s hs ↦ hKR.Rtil_eq (T'.pl.tIn k) hsJ s hs
  intro u hu
  have huJ : u ∈ Icc (T'.pl.tIn k) t₁ := ⟨htIn.trans hu.1.le, hu.2.le.trans hts1⟩
  have hnhds : Icc (T'.pl.tIn k) t₁ ∈ 𝓝 u :=
    Icc_mem_nhds (lt_of_le_of_lt htIn hu.1) (lt_of_lt_of_le hu.2 hts1)
  have heqn := hprop.eqn (T'.pl.tIn k) (by rw [hJ]; exact hsJ) u (by rw [hJ]; exact huJ)
  rw [hJ] at heqn
  have h1 : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k))
      ((((T'.nbg k t₁).sigma κc • ampGen (R.ac u) (R.bc u)).comp (T'.pl.Rhat k u (T'.pl.tIn k))))
        (Icc (T'.pl.tIn k) t₁) u := by
    rw [← hReq u huJ]
    exact heqn.congr_of_mem (fun τ hτ ↦ (hReq τ hτ).symm) huJ
  have hvec : HasDerivWithinAt (fun τ ↦ T'.pl.Rhat k τ (T'.pl.tIn k) (e 0))
      ((((T'.nbg k t₁).sigma κc • ampGen (R.ac u) (R.bc u)).comp
        (T'.pl.Rhat k u (T'.pl.tIn k))) (e 0))
      (Icc (T'.pl.tIn k) t₁) u := by
    simpa using h1.clm_apply (hasDerivWithinAt_const u _ (e 0))
  have hG : HasDerivAt (T'.pl.growth k)
      ((T'.nbg k t₁).sigma κc * (R.ac u * T'.pl.whatD k u)) u := by
    have h2 := (Tower.hasDerivWithinAt_apply_coord hvec 0).hasDerivAt hnhds
    refine h2.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1]
    rfl
  have hev : T'.pl.Theta k =ᶠ[𝓝 u] fun t ↦
      (Tower.TowerData.sgnAmp * (T'.pl.P k).thetaSeed) * T'.pl.growth k t := by
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    unfold Tower.TowerData.Theta
    rw [ite_eq_right hk0, hramp t (le_of_lt ht)]
    ring
  have hΘ : HasDerivAt (T'.pl.Theta k)
      ((Tower.TowerData.sgnAmp * (T'.pl.P k).thetaSeed) *
        ((T'.nbg k t₁).sigma κc * (R.ac u * T'.pl.whatD k u))) u :=
    (hG.const_mul _).congr_of_eventuallyEq hev
  refine hΘ.congr_deriv ?_
  have hN : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hΩeq : T'.pl.Omega k u =
      Tower.TowerData.sgnAmp * (T'.pl.nu k * ((T'.pl.P k).thetaSeed * T'.pl.whatD k u)) := by
    unfold Tower.TowerData.Omega; rw [ite_eq_right hk0, hramp u hu.1.le]; ring
  have hnu : T'.pl.nu k = T'.pl.N k * Real.sqrt (κc / T'.pl.Aflat4 k) := rfl
  have hx : T'.pl.xiN k u = Layer.xiN R.Xt u := hKR.xiN_eq u huJ
  have hexa := (hKR.exact u (by rw [hJ]; exact huJ)).1
  have hGcl : (T'.nbg k t₁).G u = (T'.nbg k u).G u := (K0c_nbg_clamp T' k t₁ u huJ.2).2
  have hac : R.ac u = -(inner ℝ (perp (T'.pl.xiN k u)) ((T'.nbg k u).G u)) /
      (‖T'.pl.xiN k u‖ ^ 2 * T'.pl.Aflat4 k) *
      T'.conjFactor k u := by
    change R.ad u * Real.exp ((T'.nbg k t₁).imu u) = _
    have : R.ad u = R.a0 u := hexa
    rw [this, hconj u huJ]
    change Layer.aCoef (T'.nbg k t₁).toBackground R.Xt u * _ = _
    unfold Layer.aCoef
    rw [← hx, hAf, hGcl]
  have hJop : ∀ x : R2, Tower.Jop x = perp x := TowerEstimates.classM_rates_J_aux
  have hxidef : T'.pl.xi k u = T'.pl.N k • T'.pl.xiN k u := rfl
  have hperp : perp (T'.pl.xi k u) = T'.pl.N k • perp (T'.pl.xiN k u) := by
    rw [hxidef, ← hJop, ← hJop, map_smul]
  have hnorm : ‖T'.pl.xi k u‖ = T'.pl.N k * ‖T'.pl.xiN k u‖ := by
    rw [hxidef, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  have hne : ‖T'.pl.xiN k u‖ ≠ 0 := norm_ne_zero_iff.2 (hxi u ⟨hu.1.le, hu.2.le⟩)
  have hsq2 : Real.sqrt (κc * T'.pl.Aflat4 k) =
      T'.pl.Aflat4 k * Real.sqrt (κc / T'.pl.Aflat4 k) := by
    rw [← Real.sqrt_sq hA4.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA4.le]
    congr 1
    field_simp
  rw [hperp, hnorm, inner_smul_left, hΩeq, hnu, hac, hσ, hsq2]
  simp only [conj_trivial]
  unfold Tower.TowerData.sgnAmp
  field_simp

/-- Along a kinematic layer with a well-formed background, `xiN m` is `C¹` on `[a, τ]`. -/
private theorem manR_laws_aux_smoothXi (T' : TowerData g κc Pr) (m : ℕ) (τ : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m τ)) (hK : T'.IsKinOnRing m τ R)
    (hwf : (T'.nbg m τ).WellFormed)
    {a : ℝ} (ha : T'.pl.tIn m ≤ a) (haτ : a < τ) :
    ContDiffOn ℝ 1 (T'.pl.xiN m) (Icc a τ) := by
  have hsub : Icc a τ ⊆ Icc (T'.pl.tIn m) τ := Icc_subset_Icc ha le_rfl
  obtain ⟨htr, -, -⟩ := K1_xiN_transport_ring T' m τ R hK hwf
  have hDc : ContinuousOn (fun u ↦ (T'.nbg m u).D u) (Icc (T'.pl.tIn m) τ) :=
    (manR_laws_aux_smoothDG T' m τ hwf).1.continuousOn
  have hd : ∀ t ∈ Icc a τ, HasDerivWithinAt (T'.pl.xiN m)
      (-(ContinuousLinearMap.adjoint ((T'.nbg m t).D t)) (T'.pl.xiN m t)) (Icc a τ) t :=
    fun t ht ↦ (htr t (hsub ht)).mono hsub
  have hξc : ContinuousOn (T'.pl.xiN m) (Icc a τ) := fun t ht ↦ (hd t ht).continuousWithinAt
  have hadj : ContinuousOn (fun t ↦ ContinuousLinearMap.adjoint ((T'.nbg m t).D t)) (Icc a τ) :=
    (ContinuousLinearMap.adjoint : (R2 →L[ℝ] R2) ≃ₗᵢ⋆[ℝ] (R2 →L[ℝ] R2)).continuous.comp_continuousOn
      (hDc.mono hsub)
  exact Tower.reduced_dressed_prefix_aux_smooth_C1 haτ hd (hadj.clm_apply hξc).neg

/-- Along a kinematic layer with a well-formed background, `growth m` and `whatD m` are `C¹` on
`[a, τ]`. -/
private theorem manR_laws_aux_smoothAmp (T' : TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m)
    (hκ : 0 < κc) (τ : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m τ)) (hK : T'.IsKinOnRing m τ R)
    (hwf : (T'.nbg m τ).WellFormed)
    {a : ℝ} (ha : T'.pl.tIn m ≤ a) (haτ : a < τ) :
    ContDiffOn ℝ 1 (T'.pl.growth m) (Icc a τ) ∧ ContDiffOn ℝ 1 (T'.pl.whatD m) (Icc a τ) := by
  have hIcc : Icc (T'.nbg m τ).tIn (T'.nbg m τ).τ = Icc (T'.pl.tIn m) τ := rfl
  have hsub : Icc a τ ⊆ Icc (T'.pl.tIn m) τ := Icc_subset_Icc ha le_rfl
  have htin : T'.pl.tIn m ∈ Icc (T'.pl.tIn m) τ := ⟨le_rfl, ha.trans haτ.le⟩
  have hμ := K2_amp_ode_ring_aux_mu_cont T' m τ hwf
  have hprop := Layer.Rtil_prop R hμ
  rw [hIcc] at hprop
  obtain ⟨hac, hbc⟩ := manR_laws_aux_coefCont T' m hm hκ τ R hK hwf
  have hgen : ContinuousOn (fun t ↦ (T'.nbg m τ).sigma κc • Layer.ampGen (R.ac t) (R.bc t))
      (Icc (T'.pl.tIn m) τ) := by
    have h1 : ContinuousOn (fun t ↦ R.ac t • Layer.ampGen 1 0) (Icc (T'.pl.tIn m) τ) :=
      hac.smul continuousOn_const
    have h2 : ContinuousOn (fun t ↦ R.bc t • Layer.ampGen 0 1) (Icc (T'.pl.tIn m) τ) :=
      hbc.smul continuousOn_const
    have h12 : ContinuousOn (fun t ↦ R.ac t • Layer.ampGen 1 0 + R.bc t • Layer.ampGen 0 1)
        (Icc (T'.pl.tIn m) τ) := h1.add h2
    have h : ContinuousOn (fun t ↦
        (T'.nbg m τ).sigma κc • (R.ac t • Layer.ampGen 1 0 + R.bc t • Layer.ampGen 0 1))
        (Icc (T'.pl.tIn m) τ) :=
      by simpa only [Pi.smul_def] using h12.const_smul ((T'.nbg m τ).sigma κc)
    exact h.congr fun t _ ↦ by rw [ampGen_eq_smul_add_smul]
  have hd : ∀ t ∈ Icc a τ, HasDerivWithinAt (fun τ' ↦ R.Rtil τ' (T'.pl.tIn m))
      (((T'.nbg m τ).sigma κc • Layer.ampGen (R.ac t) (R.bc t)).comp (R.Rtil t (T'.pl.tIn m)))
        (Icc a τ) t :=
    fun t ht ↦ (hprop.eqn _ htin t (hsub ht)).mono hsub
  have hRc : ContinuousOn (fun τ' ↦ R.Rtil τ' (T'.pl.tIn m)) (Icc a τ) :=
    fun t ht ↦ (hd t ht).continuousWithinAt
  have hC1 : ContDiffOn ℝ 1 (fun τ' ↦ R.Rtil τ' (T'.pl.tIn m)) (Icc a τ) :=
    Tower.reduced_dressed_prefix_aux_smooth_C1 haτ hd ((hgen.mono hsub).clm_comp hRc)
  have hv : ContDiffOn ℝ 1 (fun τ' ↦ R.Rtil τ' (T'.pl.tIn m) (e 0)) (Icc a τ) :=
    hC1.clm_apply contDiffOn_const
  have h0 : ContDiffOn ℝ 1 (fun τ' ↦ R.Rtil τ' (T'.pl.tIn m) (e 0) 0) (Icc a τ) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  have h1 : ContDiffOn ℝ 1 (fun τ' ↦ R.Rtil τ' (T'.pl.tIn m) (e 0) 1) (Icc a τ) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  constructor
  · refine h0.congr fun t ht ↦ ?_
    change T'.pl.Rhat m t (T'.pl.tIn m) (e 0) 0 = R.Rtil t (T'.pl.tIn m) (e 0) 0
    rw [hK.Rtil_eq _ htin _ (hsub ht)]
  · refine h1.congr fun t ht ↦ ?_
    change T'.pl.Rhat m t (T'.pl.tIn m) (e 0) 1 = R.Rtil t (T'.pl.tIn m) (e 0) 1
    rw [hK.Rtil_eq _ htin _ (hsub ht)]

/-- Regularity of the reduced variables on `[tk, ts]`: `Agrad k`, `xiN k` and `xiN (k + 1)` are
`C¹`, and `childC k` is `C¹` wherever the parent and child stay transverse. -/
private theorem manR_laws_aux_smoothRed (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (hκ : 0 < κc) (t₁ tk ts : ℝ)
    (htIn : T'.pl.tIn k ≤ tk) (htIn1 : T'.pl.tIn (k + 1) = tk) (hts : tk < ts) (hts1 : ts ≤ t₁)
    (hramp : ∀ u, tk ≤ u → T'.pl.ramp k u = 1)
    (Rk : Layer.NodeRecipeKin κc (T'.pl.P k).M (T'.nbg k t₁)) (hKk : T'.IsKinOnRing k t₁ Rk)
    (hwfk : (T'.nbg k t₁).WellFormed)
    (Rc : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁))
    (hKc : T'.IsKinOnRing (k + 1) t₁ Rc)
    (hwfc : (T'.nbg (k + 1) t₁).WellFormed)
    (hΘ : ∀ u ∈ Icc tk ts, T'.pl.Theta k u < 0) :
    ContDiffOn ℝ 1 (T'.pl.growth (k + 1)) (Icc tk ts) ∧
    ContDiffOn ℝ 1 (T'.pl.whatD (k + 1)) (Icc tk ts) ∧
    ContDiffOn ℝ 1 (T'.pl.Theta k) (Icc tk ts) ∧ ContDiffOn ℝ 1 (T'.pl.Omega k) (Icc tk ts) ∧
    ContDiffOn ℝ 1 (T'.pl.Agrad k) (Icc tk ts) ∧
    ContDiffOn ℝ 1 (T'.pl.xiN k) (Icc tk ts) ∧ ContDiffOn ℝ 1 (T'.pl.xiN (k + 1)) (Icc tk ts) ∧
    (∀ U ∈ Icc tk ts, (∀ u ∈ Icc tk U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) →
      ContDiffOn ℝ 1 (T'.pl.childC k) (Icc tk U)) := by
  have hk0 : k ≠ 0 := by omega
  have htk1 : tk < t₁ := lt_of_lt_of_le hts hts1
  have hsub : Icc tk ts ⊆ Icc tk t₁ := Icc_subset_Icc le_rfl hts1
  have hξk : ContDiffOn ℝ 1 (T'.pl.xiN k) (Icc tk ts) :=
    (manR_laws_aux_smoothXi T' k t₁ Rk hKk hwfk htIn htk1).mono hsub
  have hξc : ContDiffOn ℝ 1 (T'.pl.xiN (k + 1)) (Icc tk ts) :=
    (manR_laws_aux_smoothXi T' (k + 1) t₁ Rc hKc hwfc (le_of_eq htIn1) htk1).mono hsub
  obtain ⟨hgk, hwk⟩ := manR_laws_aux_smoothAmp T' k hk hκ t₁ Rk hKk hwfk htIn htk1
  obtain ⟨hgc, hwc⟩ := manR_laws_aux_smoothAmp T' (k + 1) (by omega) hκ t₁ Rc hKc hwfc
      (le_of_eq htIn1) htk1
  have hgk' := hgk.mono hsub
  have hwk' := hwk.mono hsub
  have hTheta : ∀ u ∈ Icc tk ts, T'.pl.Theta k u = -((T'.pl.P k).thetaSeed * T'.pl.growth k u) :=
    fun u hu ↦ by
    unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right hk0, hramp u hu.1]; ring
  have hOmega : ∀ u ∈ Icc tk ts, T'.pl.Omega k u =
      -(T'.pl.nu k * ((T'.pl.P k).thetaSeed * T'.pl.whatD k u)) :=
    fun u hu ↦ by
      unfold Tower.TowerData.Omega Tower.TowerData.sgnAmp; rw [ite_eq_right hk0, hramp u hu.1]; ring
  have hΘC : ContDiffOn ℝ 1 (T'.pl.Theta k) (Icc tk ts) :=
    (contDiffOn_const.mul hgk').neg.congr fun u hu ↦ hTheta u hu
  have hΩC : ContDiffOn ℝ 1 (T'.pl.Omega k) (Icc tk ts) :=
    (contDiffOn_const.mul (contDiffOn_const.mul hwk')).neg.congr fun u hu ↦ hOmega u hu
  obtain ⟨-, -, hxik⟩ := K1_xiN_transport_ring T' k t₁ Rk hKk hwfk
  have hxi0 : ∀ u ∈ Icc tk ts, T'.pl.xiN k u ≠ 0 :=
    fun u hu ↦ hxik u ⟨htIn.trans hu.1, hu.2.trans hts1⟩
  have hnorm : ContDiffOn ℝ 1 (fun u ↦ ‖T'.pl.xiN k u‖) (Icc tk ts) := hξk.norm ℝ hxi0
  have hAeq : ∀ u ∈ Icc tk ts, T'.pl.Agrad k u = ((T'.pl.P k).thetaSeed * T'.pl.growth k u) *
      (|T'.pl.N k| * ‖T'.pl.xiN k u‖) :=
    fun u hu ↦ by
      unfold Tower.TowerData.Agrad
      rw [hTheta u hu, abs_neg, abs_of_nonneg, show T'.pl.xi k u =
          T'.pl.N k • T'.pl.xiN k u from rfl, norm_smul,
        Real.norm_eq_abs]
      have := hΘ u hu
      rw [hTheta u hu] at this
      linarith
  have hA : ContDiffOn ℝ 1 (T'.pl.Agrad k) (Icc tk ts) :=
    ((contDiffOn_const.mul hgk').mul (contDiffOn_const.mul hnorm)).congr fun u hu ↦ hAeq u hu
  have hperpC : ContDiff ℝ 1 (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : ContDiff ℝ 1 (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    have h0 : ContDiff ℝ 1 (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  have hC : ∀ U ∈ Icc tk ts,
      (∀ u ∈ Icc tk U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) →
      ContDiffOn ℝ 1 (T'.pl.childC k) (Icc tk U) := by
    intro U hU hlev
    have hsU : Icc tk U ⊆ Icc tk ts := Icc_subset_Icc le_rfl hU.2
    have hunit : ContDiffOn ℝ 1 (fun u ↦ (‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) (Icc tk U) :=
      ((hnorm.mono hsU).inv fun u hu ↦ norm_ne_zero_iff.2 (hxi0 u (hsU hu))).smul (hξk.mono hsU)
    have hnum : ContDiffOn ℝ 1 (fun u ↦
        inner ℝ (T'.pl.xiN (k + 1) u) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u))
        (Icc tk U) := (hξc.mono hsU).inner ℝ hunit
    have hdenC : ContDiffOn ℝ 1 (fun u ↦
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u))
        (Icc tk U) := (hperpC.comp_contDiffOn (hξc.mono hsU)).inner ℝ hunit
    have hden : ∀ u ∈ Icc tk U,
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) ≠ 0 := by
      intro u hu
      rw [inner_smul_right]
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hxi0 u (hsU hu)))) (hlev u hu).ne'
    change ContDiffOn ℝ 1 (fun u ↦
        T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) u) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) /
      inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u)) (Icc tk U)
    exact ((contDiffOn_const (c := T'.pl.psi0 (k + 1))).mul hnum).div hdenC hden
  exact ⟨hgc.mono hsub, hwc.mono hsub, hΘC, hΩC, hA, hξk, hξc, hC⟩

/-- The laws of the ring manoeuvre on the step up to `ts`: the wave vectors are transported by their
background gradients, the parent shear obeys the lever law, the parent amplitude its amplitude law,
the child growth solves its linear system, the buoyancy ratio of the child is within `10⁻⁶` of 1,
the child gradient field is `C¹`, and `childC k` is `C¹` while parent and child are transverse. -/
theorem manR_laws
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (δE δM : ℝ)
    (hδM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1)) ≤ δM ∧
      δM ≤ δE ∧ δM ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧ δM ≤ 1e-12 * T'.pl.psi0 (k + 1))
    (hhessΓ : ∀ m', m' = k ∨ m' = k + 1 → ∀ u ∈ Ioc (T.pl.t k) ts,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m' u),
      DifferentiableAt ℝ (T'.GamFlat m' u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m' u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m' u)) x‖ ≤ T'.gaugeL Cn m')
    (hκC : ∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6)
    (hthrConj : 8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11) :
    0 < κc ∧ 1 ≤ k ∧ T'.pl.t k = T.pl.t k ∧ T.pl.t k < T'.pl.manStart (k + 1) ∧
          T'.pl.tIn k ≤ T.pl.t k ∧ T'.pl.tIn (k + 1) = T.pl.t k ∧
    T'.pl.tIn k + (T'.pl.N (k - 1))⁻¹ ≤ T.pl.t k ∧ 0 < T'.pl.N (k - 1) ∧ 0 < T'.pl.N k ∧
    0 < T'.pl.Aflat4 k ∧ 0 < T'.pl.Aflat4 (k + 1) ∧ (T'.nbg k t₁).WellFormed ∧
          (T'.nbg (k + 1) t₁).WellFormed ∧
    (∃ R : Layer.NodeRecipeKin κc (T'.pl.P k).M (T'.nbg k t₁), T'.IsKinOnRing k t₁ R) ∧
    (∃ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁),
          T'.IsKinOnRing (k + 1) t₁ R) ∧
    (∀ u ∈ Icc (T'.pl.tIn k) t₁, T'.pl.xiN k u ≠ 0) ∧
          (∀ u ∈ Icc (T.pl.t k) ts, T'.pl.Theta k u < 0) ∧
    (∀ u ∈ Icc (T.pl.t k) ts, -(Real.pi / 2) < T'.pl.phiAng k u) ∧
    0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) ∧ 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤
          1 / 100 ∧ 0 < T'.pl.varpiS k ∧
    (∀ u ∈ Icc (T'.pl.tIn k) t₁, HasDerivWithinAt (T'.pl.xiN k)
        (-(ContinuousLinearMap.adjoint ((T'.nbg k u).D u) (T'.pl.xiN k u)))
          (Icc (T'.pl.tIn k) t₁) u) ∧
    (∀ u ∈ Icc (T'.pl.tIn (k + 1)) t₁, HasDerivWithinAt (T'.pl.xiN (k + 1))
        (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) u).D u) (T'.pl.xiN (k + 1) u)))
          (Icc (T'.pl.tIn (k + 1)) t₁) u) ∧
    (∀ u ∈ Icc (T.pl.t k) ts, |T'.conjFactor k u - 1| ≤ 1e-11) ∧
    (∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).G u - T'.pl.Glt k u‖ ≤ δM ∧
          ‖(T'.nbg (k + 1) u).G u - T'.pl.Glt (k + 1) u‖ ≤ δM) ∧
    T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 ∧
    (∀ u ∈ Ioo (T.pl.t k) ts, HasDerivAt (T'.pl.Omega k)
      (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
          ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u) ∧
    (∀ u ∈ Ioo (T.pl.t k) ts, HasDerivAt (T'.pl.Theta k)
      (T'.conjFactor k u *
          (-(inner ℝ (perp (T'.pl.xi k u)) ((T'.nbg k u).G u)) / ‖T'.pl.xi k u‖ ^ 2) *
          T'.pl.Omega k u) u) ∧
    (∀ u ∈ Ioo (T.pl.t k) ts,
      HasDerivAt (T'.pl.growth (k + 1)) (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
          T'.conjFactor (k + 1) u *
        (-(inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((T'.nbg (k + 1) u).G u)) /
          (‖T'.pl.xiN (k + 1) u‖ ^ 2 * T'.pl.Aflat4 (k + 1))) *
        T'.pl.whatD (k + 1) u) u ∧
      HasDerivAt (T'.pl.whatD (k + 1)) (Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) *
        ((T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u)) * (T'.pl.xiN (k + 1) u) 0 *
          T'.pl.growth (k + 1) u) u) ∧
    ContDiffOn ℝ 1 (T'.pl.Agrad k) (Icc (T.pl.t k) ts) ∧
          ContDiffOn ℝ 1 (T'.pl.Omega k) (Icc (T.pl.t k) ts) ∧
    ContDiffOn ℝ 1 (T'.pl.xiN k) (Icc (T.pl.t k) ts) ∧
          ContDiffOn ℝ 1 (T'.pl.xiN (k + 1)) (Icc (T.pl.t k) ts) ∧
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg k u).D u) (Icc (T.pl.t k) ts) ∧
          ContDiffOn ℝ 1 (fun u ↦ (T'.nbg (k + 1) u).D u) (Icc (T.pl.t k) ts) ∧
    ContDiffOn ℝ 1 (T'.pl.growth (k + 1)) (Icc (T.pl.t k) ts) ∧
          ContDiffOn ℝ 1 (T'.pl.whatD (k + 1)) (Icc (T.pl.t k) ts) ∧
    ContDiffOn ℝ 1 (T'.conjFactor k) (Icc (T.pl.t k) ts) ∧
          ContDiffOn ℝ 1 (T'.conjFactor (k + 1)) (Icc (T.pl.t k) ts) ∧
    (∀ u ∈ Icc (T.pl.t k) ts, 0 < T'.conjFactor k u ∧ 0 < T'.conjFactor (k + 1) u) ∧
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg k u).kappaC u) (Icc (T.pl.t k) ts) ∧
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg (k + 1) u).kappaC u) (Icc (T.pl.t k) ts) ∧
    (∀ u ∈ Icc (T.pl.t k) ts, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6 ∧
      |(T'.nbg (k + 1) u).kappaC u / (κc * T'.conjFactor (k + 1) u) - 1| ≤ 1e-6) ∧
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg (k + 1) u).G u) (Icc (T.pl.t k) ts) ∧
    (∀ U ∈ Icc (T.pl.t k) ts,
          (∀ u ∈ Icc (T.pl.t k) U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) →
      ContDiffOn ℝ 1 (T'.pl.childC k) (Icc (T.pl.t k) U)) := by
  obtain ⟨hκ, hk, htk', ht0D, htks, htst, htInk1, htInk, htkm1, hlay, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨-, -, -, -, -, -, -, -, -, _, _, hrampk, -, hψk, -, -, hState⟩ :=
    chainR_drive_exit_s_tr_1_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun ts hts
  have hSR := hD.state.1
  have hk0 : k ≠ 0 := by omega
  have hmst1 : T'.pl.manStart (k + 1) ≤ t₁ := hms.trans htst
  have htIn_le : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  have hltk : T'.pl.tIn k < t₁ := lt_of_le_of_lt htIn_le (htk.trans_le htst)
  have hltk1 : T'.pl.tIn (k + 1) < t₁ := by rw [htInk1]; exact htk.trans_le htst
  have ht0 : 0 ≤ T.pl.t k := by
    have h := hSR.t_mono.monotoneOn (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (Nat.zero_le k)
    rw [hSR.t_zero] at h; exact h
  have hrun' := hrun
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, hψs, -, hPhiR, -, -, hreal, hnk, -⟩ := hrun'
  obtain ⟨Rk, hKk, -⟩ := hreal k hk (by omega)
  obtain ⟨Rc, hKc, -⟩ := hreal (k + 1) (by omega) le_rfl
  obtain ⟨hwfk, hμk, hGck, hκCk⟩ :=
    nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg k hk
    (by omega) hltk
  obtain ⟨hwfc, hμc, hGcc, hκCc⟩ :=
    nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg (k + 1)
    (by omega) le_rfl hltk1
  have hNk1 : 0 < T'.pl.N (k - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (k - 1)
  have hNk : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  obtain ⟨-, hPDEts, -⟩ := hrec ts ⟨htks, le_rfl⟩
  obtain ⟨R', hK', -, Kc', hRH', -⟩ := (hPDEts k hk le_rfl).1
  obtain ⟨Rg, hKg, -, Kg, hRHg, -⟩ := (hgrow ts ⟨htk, le_rfl⟩).1
  have hflat : ∀ u ∈ Icc (0 : ℝ) t₁, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u) :=
    fun u hu ↦ chainR_burnin_aux_flat b T' hB'.GamBar_eq _ (hreg.siteOK u hu)
  have htIn0 : ∀ j, j ≤ k + 1 → 0 ≤ T'.pl.tIn j := fun j hj ↦ hreg.tIn_nonneg j hj
  have hins : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.node j (T'.pl.tIn j) = T'.xc (T'.pl.tIn j) :=
    fun j h1 hj ↦
    hnk.insert j h1 hj ((hreg.tIn_mono j (k + 1) hj le_rfl).trans
      (by rw [htInk1]; exact htks.trans htst))
  have hθdiff : ∀ m, m ≤ k + 1 → ∀ u ∈ Icc (T'.pl.tIn m) t₁, ∀ i < m,
      DifferentiableAt ℝ (T'.pl.θL i u) 0 := by
    intro m hm u hu i hi
    exact manR_AgradHalf_aux_sliceDiff (hreg.thL i (by omega)) u
        ⟨(hreg.tIn_mono i m hi.le hm).trans hu.1, hu.2⟩ 0
  have hK0e : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m < t₁ → ∀ τ', T'.pl.tIn m ≤ τ' →
      (T'.nbg m τ').Aflat = T'.pl.Aflat4 m ∧ (T'.nbg m τ').sigma κc =
        Real.sqrt (κc * T'.pl.Aflat4 m) ∧
      (∀ N, (T'.nbg m τ').nu κc N = N * Real.sqrt (κc / T'.pl.Aflat4 m)) := by
    intro m h1 hm hlt τ' hτ'
    have hI : T'.pl.tIn m ∈ Icc (0 : ℝ) t₁ := ⟨htIn0 m hm, hlt.le⟩
    exact K0e_nbg_Aflat T' m τ' hτ' (hflat _ hI).fderiv (hflat _ hI).differentiableAt
      (hθdiff m hm _ ⟨le_rfl, hlt.le⟩) (hins m h1 hm)
  obtain ⟨hAfk, hσk, hνk⟩ := hK0e k hk (by omega) hltk t₁ hltk.le
  obtain ⟨hAfc, hσc, hνc⟩ := hK0e (k + 1) (by omega) le_rfl hltk1 t₁ hltk1.le
  have hA4k : 0 < T'.pl.Aflat4 k := by
    have h := hRH'.gauge.Aflat.1
    rw [(hK0e k hk (by omega) hltk ts (htIn_le.trans htks)).1] at h; linarith
  have hA4c : 0 < T'.pl.Aflat4 (k + 1) := by
    have h := hRHg.gauge.Aflat.1
    rw [(hK0e (k + 1) (by omega) le_rfl hltk1 ts (by rw [htInk1]; exact htks)).1] at h; linarith
  have hψ01 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := by
    have h := hRHg.gauge.psi0_le; change (T'.pl.P (k + 1)).psi0 ≤ 1 / 100; linarith
  have hgauge0 : ∀ j, Real.exp 1 ≤ (T'.pl.P j).N → 0 ≤ T'.gaugeL Cn j := by
    intro j he
    have h1 : 1 ≤ Real.log (T'.pl.P j).N := by
      rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) he)]; exact he
    change 0 ≤ (T'.pl.P j).gauge (Cn (T'.pl.P j).β)
    unfold Layer.LayerParams.gauge
    exact Real.rpow_nonneg (by linarith) _
  have hconjk : ∀ u ∈ Icc (T'.pl.tIn k) t₁, T'.conjFactor k u = Real.exp ((T'.nbg k t₁).imu u) :=
    conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg k (by omega) t₁
      ⟨hltk.le, le_rfl⟩
  have hconjc : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) t₁, T'.conjFactor (k + 1) u =
      Real.exp ((T'.nbg (k + 1) t₁).imu u) :=
    conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg (k + 1) le_rfl
      t₁ ⟨hltk1.le, le_rfl⟩
  have hramp : ∀ u, T.pl.t k ≤ u → T'.pl.ramp k u = 1 := by
    intro u hu
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hre' : (T'.pl.N (k - 1))⁻¹ ≤ u - T'.pl.tIn k := by rw [htk'] at hrampk; linarith
    calc (1 : ℝ) = T'.pl.N (k - 1) * (T'.pl.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNk1.ne']
      _ ≤ T'.pl.N (k - 1) * (u - T'.pl.tIn k) := mul_le_mul_of_nonneg_left hre' hNk1.le
  have hxik : ∀ u ∈ Icc (T'.pl.tIn k) t₁, T'.pl.xiN k u ≠ 0 :=
    (K1_xiN_transport_ring T' k t₁ Rk hKk hwfk).2.2
  have hΘneg : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.Theta k u < 0 := by
    intro u hu
    have huE : u ∈ Icc (T'.pl.tIn k) ts := ⟨htIn_le.trans hu.1, hu.2⟩
    have hg : 0 < T'.pl.growth k u := by
      rw [(K0h_growth_eq T' k ts R' hK' u huE).1]; exact hRH'.growth_pos u huE
    have hseed : 0 < (T'.pl.P k).thetaSeed := by
      unfold Layer.LayerParams.thetaSeed Layer.LayerParams.N; exact Real.rpow_pos_of_pos
          (Real.exp_pos _) _
    unfold Tower.TowerData.Theta; rw [ite_eq_right hk0, hramp u hu.1]; unfold Tower.TowerData.sgnAmp
    have h3 := mul_pos hseed hg
    linarith
  have hτlt : ∀ u ∈ Icc (T.pl.t k) ts, |T'.pl.tauTilt k u| < Real.pi / 2 := by
    intro u hu
    rcases le_or_gt u (T'.pl.manStart (k + 1)) with h | h
    · rw [(hexc u hu).1 h, abs_zero]; positivity
    · exact (hexc u hu).2 h.le
  have hφ : ∀ u ∈ Icc (T.pl.t k) ts, -(Real.pi / 2) < T'.pl.phiAng k u := by
    intro u hu
    have hne := hxik u ⟨htIn_le.trans hu.1, hu.2.trans htst⟩
    have hz : T'.pl.zc k u ≠ 0 := TowerEstimates.TowerData.angle_rates_aux_zc_ne T'.pl k u hne
    have h := (Tower.chain_drive_man_budget_aux_arg_tilt (T'.pl.zc k u) hz (hτlt u hu)).1
    change -(Real.pi / 2) < Complex.arg (T'.pl.zc k u)
    linarith [h.1, Real.pi_pos]
  have hAwin : ∀ u ∈ Icc (T.pl.t k) ts, Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad k u / T'.pl.Aflat k :=
    fun u hu ↦
    ((hrec ts ⟨htks, le_rfl⟩).1.2.2.2.2.1 u hu).1
  have hAflatk : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
  have hApos : ∀ u ∈ Icc (T.pl.t k) ts, 0 < T'.pl.Agrad k u := by
    intro u hu
    have h := hAwin u hu
    have h1 : 0 < T'.pl.Agrad k u / T'.pl.Aflat k := lt_of_lt_of_le (Real.exp_pos _) h
    exact (div_pos_iff_of_pos_right hAflatk).1 h1
  have hAms : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) := hApos _ ⟨ht0D.le, hms⟩
  have hϖ : 0 < T'.pl.varpiS k := mul_pos hψ0 (Real.sqrt_pos.2 (mul_pos hκ hAms))
  have hξk : ∀ u ∈ Icc (T'.pl.tIn k) t₁, HasDerivWithinAt (T'.pl.xiN k)
      (-(ContinuousLinearMap.adjoint ((T'.nbg k u).D u) (T'.pl.xiN k u)))
        (Icc (T'.pl.tIn k) t₁) u := by
    intro u hu
    have h := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
        k hk (by omega) hltk u hu
    rwa [chainR_drive_window_aux_nbgD T' k t₁ u hu.1 hu.2] at h
  have hξc : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) t₁, HasDerivWithinAt (T'.pl.xiN (k + 1))
      (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) u).D u) (T'.pl.xiN (k + 1) u)))
        (Icc (T'.pl.tIn (k + 1)) t₁) u := by
    intro u hu
    have h := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
        (k + 1) (by omega) le_rfl hltk1 u hu
    rwa [chainR_drive_window_aux_nbgD T' (k + 1) t₁ u hu.1 hu.2] at h
  have hlawΩ := manR_laws_aux_lever T' k hk hκ t₁ (T.pl.t k) htIn_le ts htks htst hramp Rk
      hKk hwfk hσk hA4k
    (fun u hu ↦ hxik u ⟨htIn_le.trans hu.1, hu.2.trans htst⟩) hΘneg hφ hconjk
  have hlawΘ := manR_laws_aux_theta T' k hk hκ t₁ (T.pl.t k) htIn_le ts htks htst hramp Rk hKk
      hwfk hAfk hσk hA4k
    (fun u hu ↦ hxik u ⟨htIn_le.trans hu.1, hu.2.trans htst⟩) hconjk
  have hlawC : ∀ u ∈ Ioo (T.pl.t k) ts, _ := fun u hu ↦
    manR_laws_aux_child T' k hκ t₁ Rc hKc hwfc hAfc hσc hconjc u
      ⟨by rw [htInk1]; exact hu.1, hu.2.trans_le htst⟩
  have hΩtk : T'.pl.Omega k (T.pl.t k) = 0 := by
    obtain ⟨tv, -, -, -, -, -, hw, -, -⟩ := hD.state.2.birth k hk le_rfl
    obtain ⟨_, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
    have htInk' : T'.pl.tIn k = T.pl.tIn k := by cas
    have hleT : T.pl.tIn k ≤ T.pl.t k := htkm1.le
    have hw' : T'.pl.whatD k (T.pl.t k) = 0 := by
      unfold Tower.TowerData.whatD
      rw [htInk', (hA.pl.kin k le_rfl (T.pl.tIn k) hleT (T.pl.t k) le_rfl).2]; exact hw
    simp [Tower.TowerData.Omega, hk0, hw']
  have hΩms : T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 := by
    have hcont : ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))) :=
      (K3_reduced_continuity_ring T' k hk t₁ Rk hKk hwfk hμk).2.2.2.2.1.mono
        (Icc_subset_Icc htIn_le hmst1)
    have hd : ∀ u ∈ Ioo (T.pl.t k) (T'.pl.manStart (k + 1)), ∃ r, HasDerivAt (T'.pl.Omega k) r u ∧
        (0 : ℝ) ≤ r ∧ r ≤ 0 := by
      intro u hu
      have hτ0 : T'.pl.tauTilt k u = 0 := (hexc u ⟨hu.1.le, hu.2.le.trans hms⟩).1 hu.2.le
      refine ⟨_, hlawΩ u ⟨hu.1, lt_of_lt_of_le hu.2 hms⟩, ?_, ?_⟩ <;>
        · rw [hτ0, Real.sin_zero, mul_zero, zero_mul]
    obtain ⟨h1, h2⟩ := TowerEstimates.increment_of_rate (T'.pl.Omega k) (T.pl.t k)
        (T'.pl.manStart (k + 1)) 0 0 hcont hd
      (T'.pl.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
    have : T'.pl.Omega k (T'.pl.manStart (k + 1)) - T'.pl.Omega k (T.pl.t k) = 0 := by linarith
    linarith [hΩtk]
  set Dk : ℝ := T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k
  set D1 : ℝ := T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1
  have hdistk : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel k u‖ ≤ Dk := fun u hu ↦
    ((hcar ts ⟨htks, le_rfl⟩).2.1 k hk le_rfl).dist u ⟨htIn_le.trans hu.1, hu.2⟩
  have hDk0 : 0 ≤ Dk := (norm_nonneg _).trans (hdistk ts ⟨htks, le_rfl⟩)
  have hxcont : ContinuousOn T'.xcDot (Icc 0 t₁) := hnk.centre_cont
  have hdmono : ∀ u v, 0 ≤ u → u ≤ v → v ≤ t₁ → T'.dTot 0 u ≤ T'.dTot 0 v := by
    intro u v h0 huv hv
    unfold Tower.TowerData.dTot
    refine intervalIntegral.integral_mono_interval le_rfl h0 huv ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦ norm_nonneg _
    · exact (hxcont.norm.mono
          ((Set.uIcc_of_le (h0.trans huv)).subset.trans
            (Icc_subset_Icc_right hv))).intervalIntegrable
  have hdTot : T'.dTot 0 ts ≤ D1 := (hcar ts ⟨htks, le_rfl⟩).2.2.2.2.2.2.1
  have hsiteD : ∀ u ∈ Icc (0 : ℝ) ts, ‖T'.xc u‖ ≤ D1 := by
    intro u hu
    have hC1 : ContDiffOn ℝ 1 T'.xc (Icc 0 u) :=
      (hreg.site.of_le (by simp)).mono (Icc_subset_Icc_right (hu.2.trans htst))
    exact ((site_within_dTot T' u hu.1 hB'.xc_zero hC1).1.trans
        (hdmono u ts hu.1 hu.2 htst)).trans hdTot
  have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hsiteD ts ⟨ht0.trans htks, le_rfl⟩)
  have hr0 : 0 < g.r₀ := g.r₀_pos
  have hDsmall : 8 * (Dk + D1) ≤ 1e-11 * g.r₀ := by
    have h := mul_le_mul_of_nonneg_right hthrConj hr0.le
    rw [mul_assoc, inv_mul_cancel₀ hr0.ne', mul_one] at h
    linarith
  have hconjB : ∀ u ∈ Icc (T.pl.t k) ts, |T'.conjFactor k u - 1| ≤ 1e-11 := by
    intro u hu
    have hu0 : u ∈ Icc (0 : ℝ) ts := ⟨ht0.trans hu.1, hu.2⟩
    have htIn0k : (0 : ℝ) ≤ T'.pl.tIn k := htIn0 k (by omega)
    have hrad : ∀ x : R2, g.rad x = g.r₀ + x 1 := fun x ↦ rfl
    have hcomp : ∀ x : R2, |x 1| ≤ ‖x‖ := fun x ↦ by
      have h := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at h
    have hnode_u : ‖T'.node k u‖ ≤ Dk + D1 := by
      have : T'.node k u = T'.nodeRel k u + T'.xc u := by unfold Tower.TowerData.nodeRel; abel
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (hdistk u hu) (hsiteD u hu0))
    have hnode_in : ‖T'.node k (T'.pl.tIn k)‖ ≤ D1 := by
      rw [hins k hk (by omega)]
      exact hsiteD _ ⟨htIn0k, htIn_le.trans htks⟩
    have hden : g.r₀ / 2 ≤ g.rad (T'.node k (T'.pl.tIn k)) := by
      rw [hrad]
      have h1 := hcomp (T'.node k (T'.pl.tIn k))
      have h2 : |T'.node k (T'.pl.tIn k) 1| ≤ D1 := h1.trans hnode_in
      have : D1 ≤ g.r₀ / 2 := by linarith [hDsmall, hDk0, hD10, hr0]
      linarith [(abs_le.1 h2).1]
    have hnum : |g.rad (T'.node k u) - g.rad (T'.node k (T'.pl.tIn k))| ≤ Dk + 2 * D1 := by
      rw [hrad, hrad]
      have h1 := (hcomp _).trans hnode_u
      have h2 := (hcomp _).trans hnode_in
      rw [show g.r₀ + T'.node k u 1 - (g.r₀ + T'.node k (T'.pl.tIn k) 1) =
          T'.node k u 1 - T'.node k (T'.pl.tIn k) 1 by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hdenpos : 0 < g.rad (T'.node k (T'.pl.tIn k)) := by linarith
    unfold Tower.TowerData.conjFactor
    rw [div_sub_one hdenpos.ne', abs_div, abs_of_pos hdenpos, div_le_iff₀ hdenpos]
    calc |g.rad (T'.node k u) - g.rad (T'.node k (T'.pl.tIn k))| ≤ Dk + 2 * D1 := hnum
      _ ≤ 1e-11 * (g.r₀ / 2) := by linarith [hDsmall, hDk0, hD10]
      _ ≤ 1e-11 * g.rad (T'.node k (T'.pl.tIn k)) := by linarith [hden]
  have hdistc : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel (k + 1) u‖ ≤
      T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) := fun u hu ↦
    (hcar ts ⟨htks, le_rfl⟩).2.2.1 u ⟨by rw [htInk1]; exact hu.1, hu.2⟩
  have hGres : ∀ u ∈ Ioc (T.pl.t k) ts, ‖(T'.nbg k u).G u - T'.pl.Glt k u‖ ≤ δM ∧
      ‖(T'.nbg (k + 1) u).G u - T'.pl.Glt (k + 1) u‖ ≤ δM := by
    intro u hu
    have huI : u ∈ Icc (T.pl.t k) ts := ⟨hu.1.le, hu.2⟩
    have hu0 : u ∈ Icc (0 : ℝ) t₁ := ⟨ht0.trans hu.1.le, hu.2.trans htst⟩
    have hG1 : 0 ≤ T'.gaugeL Cn k := hgauge0 k hRH'.gauge.N_ge
    have hG2 : 0 ≤ T'.gaugeL Cn (k + 1) := hgauge0 (k + 1) hRHg.gauge.N_ge
    have hN1 : 0 ≤ T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) := Real.rpow_nonneg hNk.le _
    have hN2 : 0 ≤ T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) :=
      Real.rpow_nonneg (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (k + 1)).le _
    have hA1le : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) ≤ δM := by
      have : 0 ≤ T'.gaugeL Cn (k + 1) *
          (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)) :=
        mul_nonneg hG2 (mul_nonneg hN2 hG2)
      linarith
    have hA2le : T'.gaugeL Cn (k + 1) *
        (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)) ≤ δM := by
      have : 0 ≤ T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) :=
        mul_nonneg hG1 (mul_nonneg hN1 hG1)
      linarith
    constructor
    · obtain ⟨E, hE, hEn⟩ := K0d_nbg_G T' k u u (htIn_le.trans huI.1) le_rfl (hflat u hu0).fderiv
          (hflat u hu0).differentiableAt
        (hθdiff k (by omega) u ⟨htIn_le.trans huI.1, hu0.2⟩) (T'.gaugeL Cn k)
          (hhessΓ k (Or.inl rfl) u hu)
      rw [hE, add_sub_cancel_left]
      exact hEn.trans ((mul_le_mul_of_nonneg_left (hdistk u huI) hG1).trans hA1le)
    · obtain ⟨E, hE, hEn⟩ := K0d_nbg_G T' (k + 1) u u (by rw [htInk1]; exact huI.1) le_rfl
          (hflat u hu0).fderiv
        (hflat u hu0).differentiableAt
          (hθdiff (k + 1) le_rfl u ⟨by rw [htInk1]; exact huI.1, hu0.2⟩) (T'.gaugeL Cn (k + 1))
        (hhessΓ (k + 1) (Or.inr rfl) u hu)
      rw [hE, add_sub_cancel_left]
      refine hEn.trans ((mul_le_mul_of_nonneg_left (hdistc u huI) hG2).trans ?_)
      exact le_of_eq_of_le (by unfold Tower.TowerData.betaL; ring) hA2le
  obtain ⟨hDk1, -⟩ := manR_laws_aux_smoothDG T' k t₁ hwfk
  obtain ⟨hDc1, hGc1⟩ := manR_laws_aux_smoothDG T' (k + 1) t₁ hwfc
  have hsubk : Icc (T.pl.t k) ts ⊆ Icc (T'.pl.tIn k) t₁ := Icc_subset_Icc htIn_le htst
  have hsubc : Icc (T.pl.t k) ts ⊆ Icc (T'.pl.tIn (k + 1)) t₁ := by
    rw [htInk1]; exact Icc_subset_Icc le_rfl htst
  have hth : ∀ j, j ≤ k + 1 →
      ∀ i < j, ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.pl.θL i p.1 p.2)
      (Icc (T'.pl.tIn j) t₁ ×ˢ univ) :=
    fun j hj i hi ↦ (hreg.thL i (by omega)).mono
      (Set.prod_mono (Icc_subset_Icc (hreg.tIn_mono i j hi.le hj) le_rfl) le_rfl)
  obtain ⟨hcfk1, hcfkpos, hκk1⟩ :=
    manR_laws_aux_smoothK T' k t₁ (hreg.nodes k (by omega)) (hreg.nodesOK k (by omega))
    (hreg.site.mono (Icc_subset_Icc (htIn0 k (by omega)) le_rfl)) hreg.gamBar (hth k (by omega))
  obtain ⟨hcfc1, hcfcpos, hκc1⟩ :=
    manR_laws_aux_smoothK T' (k + 1) t₁ (hreg.nodes (k + 1) le_rfl) (hreg.nodesOK (k + 1) le_rfl)
    (hreg.site.mono (Icc_subset_Icc (htIn0 (k + 1) le_rfl) le_rfl)) hreg.gamBar (hth (k + 1) le_rfl)
  obtain ⟨hg1, hw1, -, hΩ1, hAg1, hξk1, hξc1, hC1⟩ :=
    manR_laws_aux_smoothRed T' k hk hκ t₁ (T.pl.t k) ts htIn_le htInk1 htk htst
    hramp Rk hKk hwfk Rc hKc hwfc hΘneg
  exact ⟨hκ, hk, htk', ht0D, htIn_le, htInk1, by rw [← htk']; exact hrampk, hNk1, hNk, hA4k, hA4c,
      hwfk, hwfc, ⟨Rk, hKk⟩, ⟨Rc, hKc⟩,
    hxik, hΘneg, hφ, hAms, hψ0, hψ01, hϖ, hξk, hξc, hconjB, hGres, hΩms, hlawΩ, hlawΘ, hlawC,
    hAg1, hΩ1, hξk1, hξc1, hDk1.mono hsubk, hDc1.mono hsubc, hg1, hw1, hcfk1.mono hsubk,
      hcfc1.mono hsubc,
    fun u hu ↦ ⟨hcfkpos u (hsubk hu), hcfcpos u (hsubc hu)⟩, hκk1.mono hsubk, hκc1.mono hsubc, hκC,
      hGc1.mono hsubc, hC1⟩

end Chain
end Tower
end EulerBlowup.Ring
