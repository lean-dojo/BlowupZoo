/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.Original.ReducedSystem.FlatInterface
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.Landing.Selection.SlopeFloor

/-!
# The selection hypothesis of a selected run

Before the manoeuvre the landed member's coefficients are bounded too: after the ramp
`whatD ≥ 0.619 growth`, and on the ramp the coefficients `a` and `b` are at most `3/2`, by a
comparison for the amplitude system. With the slope floor this shows that the run selected by the
first zero of the landing function satisfies the selection hypothesis of Proposition 4.9, the
amplitude hypotheses `Hab` and `HabSel` for every matching recipe of its child
(`hab_of_selected_run`). The slope floor `flat_dressed_slope_floor` and the coefficients on the
manoeuvre are in `BoussinesqBlowup.StageStep.Landing.Selection.SlopeFloor`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- A tower that agrees with `T` up to stage `k` has the same flat value at `k`. -/
private theorem hab_aux_window_aux_aflat {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateRed k) : T'.Aflat k = T.Aflat k := by
  have hk0 : k ≠ 0 := by omega
  have ht : ∀ m, m ≤ k → T'.t m = T.t m := fun m hm ↦ (hA.times m hm).1
  have hP : T'.P k = T.P k := (hA.params k le_rfl).1
  have hN : T'.N k = T.N k := by simp [TowerData.N, hk0, hP]
  have htIn : T'.tIn k = T.tIn k := ht (k - 1) (Nat.sub_le k 1)
  have htIn_le : T.tIn k ≤ T.t k := (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.sub_le k 1)
  have hNp : T'.N (k - 1) = T.N (k - 1) := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · simp [TowerData.N, h0, hA.base]
    · simp [TowerData.N, hpos.ne', (hA.params (k - 1) (Nat.sub_le k 1)).1]
  have hX : T'.X k (T.t k) = T.X k (T.t k) := (hA.fields k le_rfl (T.t k) le_rfl).2.2.2
  have hxiN : T'.xiN k (T.t k) = T.xiN k (T.t k) := by simp [TowerData.xiN, hk0, hX]
  have hRhat : T'.Rhat k (T.t k) (T.tIn k) = T.Rhat k (T.t k) (T.tIn k) :=
    (hA.kin k le_rfl (T.tIn k) htIn_le (T.t k) le_rfl).2
  have hgrowth : T'.growth k (T.t k) = T.growth k (T.t k) := by
    change T'.Rhat k (T.t k) (T'.tIn k) (e 0) 0 = T.Rhat k (T.t k) (T.tIn k) (e 0) 0
    rw [htIn, hRhat]
  have hramp : T'.ramp k (T.t k) = T.ramp k (T.t k) := by
    change Pr.wb (T'.N (k - 1) * (T.t k - T'.tIn k)) = Pr.wb (T.N (k - 1) * (T.t k - T.tIn k))
    rw [hNp, htIn]
  have hΘ : T'.Theta k (T.t k) = T.Theta k (T.t k) := by
    simp [TowerData.Theta, hk0, hP, hgrowth, hramp]
  change T'.Agrad k (T'.t k) = T.Agrad k (T.t k)
  rw [ht k le_rfl]
  change |T'.Theta k (T.t k)| * ‖T'.N k • T'.xiN k (T.t k)‖ =
      |T.Theta k (T.t k)| * ‖T.N k • T.xiN k (T.t k)‖
  rw [hΘ, hN, hxiN]

/-- A comparison for the amplitude system: from `(1, 0)` with nonnegative coefficients, `f ≥ 1` and
`g ≥ 0` on the whole interval. -/
private theorem hab_aux_window_aux_boot {a b : ℝ} (hab : a ≤ b) {f g A B : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b)) (hfa : f a = 1)
    (hga : g a = 0)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (A x * g x) x)
    (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (B x * f x) x)
    (hA : ∀ x ∈ Ioo a b, 0 ≤ A x) (hB : ∀ x ∈ Ioo a b, 0 ≤ B x) :
    ∀ x ∈ Icc a b, 1 ≤ f x ∧ 0 ≤ g x := by
  have key : ∀ z ∈ Icc a b, (∀ x ∈ Ico a z, 0 < f x) → ∀ x ∈ Icc a z, 1 ≤ f x ∧ 0 ≤ g x := by
    intro z hz hpos
    have hsub : Icc a z ⊆ Icc a b := Icc_subset_Icc le_rfl hz.2
    have hgm : MonotoneOn g (Icc a z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a z) (hgc.mono hsub) ?_ ?_
      · rw [interior_Icc]; exact fun x hx ↦
            (hgd x ⟨hx.1, hx.2.trans_le hz.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro x hx
        rw [(hgd x ⟨hx.1, hx.2.trans_le hz.2⟩).deriv]
        exact mul_nonneg (hB x ⟨hx.1, hx.2.trans_le hz.2⟩) (hpos x ⟨hx.1.le, hx.2⟩).le
    have hg0 : ∀ x ∈ Icc a z, 0 ≤ g x := fun x hx ↦ by
      have := hgm ⟨le_rfl, hz.1⟩ hx hx.1; rwa [hga] at this
    have hfm : MonotoneOn f (Icc a z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a z) (hfc.mono hsub) ?_ ?_
      · rw [interior_Icc]; exact fun x hx ↦
            (hfd x ⟨hx.1, hx.2.trans_le hz.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro x hx
        rw [(hfd x ⟨hx.1, hx.2.trans_le hz.2⟩).deriv]
        exact mul_nonneg (hA x ⟨hx.1, hx.2.trans_le hz.2⟩) (hg0 x ⟨hx.1.le, hx.2.le⟩)
    intro x hx
    exact ⟨by have := hfm ⟨le_rfl, hz.1⟩ hx hx.1; rwa [hfa] at this, hg0 x hx⟩
  have hpos : ∀ x ∈ Ico a b, 0 < f x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hfx₀⟩ := hcon
    set Z := Icc a b ∩ f ⁻¹' (Iic 0)
    have hZc : IsClosed Z := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hne : Z.Nonempty := ⟨x₀, ⟨hx₀.1, hx₀.2.le⟩, hfx₀⟩
    have hbdd : BddBelow Z := ⟨a, fun x hx ↦ hx.1.1⟩
    have hzmem := hZc.csInf_mem hne hbdd
    have hz : sInf Z ∈ Icc a b := hzmem.1
    have hfz : f (sInf Z) ≤ 0 := hzmem.2
    have hbefore : ∀ x ∈ Ico a (sInf Z), 0 < f x := by
      intro x hx
      by_contra h
      push Not at h
      have : sInf Z ≤ x := csInf_le hbdd ⟨⟨hx.1, hx.2.le.trans hz.2⟩, h⟩
      exact absurd hx.2 (not_lt.2 this)
    have := (key (sInf Z) hz hbefore (sInf Z) ⟨hz.1, le_rfl⟩).1
    exact absurd hfz (not_le.2 (by linarith))
  intro x hx
  exact key b ⟨hab, le_rfl⟩ hpos x hx

/-- On the free window the feed coefficient is at most `1.32`. -/
private theorem hab_aux_window_aux_abound {ψ₀ lam ϖ σc kh fd e : ℝ} (hψ : 0 < ψ₀) (hσ : 0 < σc)
    (hk : 0.991 ≤ kh)
    (hfd : ψ₀ ^ 2 ≤ fd) (he : 1 + e ≤ 1.0015) (hϖ0 : 0 ≤ ϖ) (hϖσ : ϖ ≤ ψ₀ * (1.0067 * σc))
    (hlam : ψ₀ * lam = ϖ / (kh * σc)) :
    (1 + e) * ψ₀ * lam * ϖ / (σc * fd) ≤ 1.32 := by
  have hkpos : 0 < kh := by linarith
  have hfdpos : 0 < fd := lt_of_lt_of_le (by positivity) hfd
  have hϖ2 : ϖ ^ 2 ≤ ψ₀ ^ 2 * (1.0067 ^ 2 * σc ^ 2) := by nlinarith
  have e1 : (1 + e) * ψ₀ * lam * ϖ / (σc * fd) = (1 + e) * ϖ ^ 2 / (kh * σc ^ 2 * fd) := by grind
  rw [e1, div_le_iff₀ (by positivity)]
  have hpos : 0 ≤ ψ₀ ^ 2 * σc ^ 2 := by positivity
  have hkfd : 0.991 * ψ₀ ^ 2 ≤ kh * fd := mul_le_mul hk hfd (by positivity) hkpos.le
  have h := mul_le_mul_of_nonneg_left hkfd (sq_nonneg σc)
  calc (1 + e) * ϖ ^ 2 ≤ 1.0015 * (ψ₀ ^ 2 * (1.0067 ^ 2 * σc ^ 2)) :=
        mul_le_mul he hϖ2 (sq_nonneg _) (by norm_num)
    _ ≤ 1.32 * (σc ^ 2 * (0.991 * ψ₀ ^ 2)) := by nlinarith [hpos]
    _ ≤ 1.32 * (σc ^ 2 * (kh * fd)) := by gcongr
    _ = 1.32 * (kh * σc ^ 2 * fd) := by ring

/-- The landed member's coefficients before the manoeuvre: after the ramp, `whatD ≥ 0.619 growth`,
and on the ramp the coefficients `a` and `b` are at most `3/2`. -/
private theorem hab_aux_window {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State Cg k) (βnext : ℝ) (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hdr : RunDressed T k run)
    (cstar : ControlMember flatScheme) (hW : LandingWindowsW)
    (hcond : ∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)), StageRecords Cg Cε T (run cstar) k s)
    (hwin : ∀ u ∈ Icc (T.t k) ((run cstar).manStart (k + 1)),
      0 < (run cstar).xiN (k + 1) u 0 ∧
      0 < (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ∧
      (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ≤ 1.32 ∧
      (u ≤ T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) →
        (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ≤ 3 / 2 ∧
        |(run cstar).xiN (k + 1) u 0| ≤ 3 / 2) ∧
      (run cstar).whatD (k + 1) u ≤
        (0.32 / (run cstar).psi0 (k + 1)) * (run cstar).growth (k + 1) u ∧
      (T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤ u →
        0.619 * (run cstar).growth (k + 1) u ≤ (run cstar).whatD (k + 1) u))
    (hA4 : 0 < (run cstar).Aflat4 (k + 1))
    (hsig : Real.exp (-0.0033) * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) ≤
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ∧
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤
        Real.exp 1e-6 * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)))
    (hwfc : ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).WellFormed)
    (hkhat : ∀ u ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)), 0.991 ≤
      (run cstar).khat k u ∧ (run cstar).khat k u ≤ 1.002)
    (hpark : (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0) (hDstar : cstar.D ≤ 1.556)
    (hDsmall : 2 ≤ k → cstar.D ≤ rsD2) :
    ∃ tv : ℝ, T.t k < tv ∧ tv < (run cstar).t (k + 1) ∧ ((run cstar).manStart (k + 1)) < tv ∧
      (run cstar).xiN (k + 1) tv 0 = 0 ∧ (∀ u ∈ Ico (T.t k) tv, 0 < (run cstar).xiN (k + 1) u 0) ∧
      T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤ tv ∧
      ContinuousOn (fun u ↦
        -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) (Icc (T.t k)
            ((run cstar).t (k + 1))) ∧
      ContinuousOn (fun u ↦ (run cstar).xiN (k + 1) u 0) (Icc (T.t k) ((run cstar).t (k + 1))) ∧
      (∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)),
        0 < -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
            (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ∧
        -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
            (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ≤ 1.32 ∧
        0 < (run cstar).growth (k + 1) u) ∧
      (∀ u ∈ Icc (T.t k) tv, (run cstar).whatD (k + 1) u ≤
        (0.32 / (run cstar).psi0 (k + 1)) * (run cstar).growth (k + 1) u) ∧
      (∀ u ∈ Icc (T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1))) tv,
        0.619 * (run cstar).growth (k + 1) u ≤ (run cstar).whatD (k + 1) u) ∧
      (∀ u ∈ Icc (T.t k) (T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1))),
        -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
            (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ≤ 3 / 2 ∧
            |(run cstar).xiN (k + 1) u 0| ≤ 3 / 2) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨hψ800, c₀, Θ₀, w, hbox, d, hd1, hbig, hsmall, M, hMD, htraj⟩ := hdr cstar
  have hψ0 : 0 < (run cstar).psi0 (k + 1) := hbox.1.ψ₀_pos
  have hψ01 : (run cstar).psi0 (k + 1) ≤ 1 / 100 := hbox.1.ψ₀_le
  have hψ001 : (run cstar).psi0 (k + 1) ≤ 0.01 := hψ800.trans (by norm_num)
  obtain ⟨ψref, _, _, sv, σv, hsv, hbefore, hcross, _, _, hSD⟩ := (hrun cstar).manoeuvre
  have hD : 0 < cstar.D := cstar.pos
  have hσc : 0 < Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := Real.sqrt_pos.2 (mul_pos hκ hA4)
  have hϖ : 0 < (run cstar).varpiS k := (div_pos_iff_of_pos_right hψ0).1
    ((mul_pos_iff_of_pos_left (Real.exp_pos _)).1 (hσc.trans_le hsig.2))
  have hms_tD : (run cstar).manStart (k + 1) < (run cstar).t (k + 1) := (hrun cstar).tD_gt.2
  have htk_ms : T.t k < (run cstar).manStart (k + 1) := (hrun cstar).win_pos
  have htIn : (run cstar).tIn (k + 1) = T.t k := by
    change (run cstar).t (k + 1 - 1) = T.t k
    simpa using ((hrun cstar).agrees.times k le_rfl).1
  have hslowEq : ∀ u, (run cstar).slow k u =
      (run cstar).varpiS k * (u - (run cstar).manStart (k + 1)) := fun u ↦ rfl
  have hslow_of : ∀ s, (run cstar).slow k ((run cstar).ofSlow k s) = s := fun s ↦ by
    rw [hslowEq, TowerData.ofSlow, add_sub_cancel_left, mul_div_cancel₀ _ hϖ.ne']
  have hof_slow : ∀ u, (run cstar).ofSlow k ((run cstar).slow k u) = u := fun u ↦ by
    rw [hslowEq, TowerData.ofSlow, mul_div_cancel_left₀ _ hϖ.ne', add_sub_cancel]
  have hslow_mono : ∀ a b, a ≤ b → (run cstar).slow k a ≤ (run cstar).slow k b := fun a b hab ↦ by
    rw [hslowEq, hslowEq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hofs_lt : ∀ a b, a < b → (run cstar).ofSlow k a < (run cstar).ofSlow k b := by
    intro a b h
    unfold TowerData.ofSlow
    have := div_lt_div_of_pos_right h hϖ
    linarith
  have hofs_le : ∀ a b, a ≤ b → (run cstar).ofSlow k a ≤ (run cstar).ofSlow k b := by
    intro a b h
    unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right h hϖ.le
    linarith
  have hofs0 : (run cstar).ofSlow k 0 = (run cstar).manStart (k + 1) := by
    unfold TowerData.ofSlow; simp
  have htD : (run cstar).ofSlow k (sv + cstar.D) = (run cstar).t (k + 1) := by rw [← hSD, hof_slow]
  have htv' : (run cstar).manStart (k + 1) < (run cstar).ofSlow k sv := by
    have := hofs_lt 0 sv hsv; rwa [hofs0] at this
  have hofs_mem : ∀ s ∈ Ioo 0 (sv + cstar.D), (run cstar).ofSlow k s ∈
      Ioo ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) := by
    intro s hs
    rw [htIn]
    constructor
    · have := hofs_lt 0 s hs.1; rw [hofs0] at this; linarith
    · have := hofs_lt s _ hs.2; rwa [htD] at this
  have hsizes : (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) ∧
      (∀ s, |d.Λ s| ≤ 0.00032) ∧
      ∀ s, |d.ηadd s| ≤ 0.002 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have h1 : k = 1 := by omega
      have hb := hbig h1
      exact ⟨fun s ↦ ⟨hb.eps1 s, hb.eps2 s, hb.eps3 s⟩, hb.lam, fun s ↦
          (hb.eta s).trans (by norm_num)⟩
    · have hb := hsmall h2
      exact ⟨fun s ↦ ⟨(hb.eps1 s).trans (by norm_num), (hb.eps2 s).trans (by norm_num),
          (hb.eps3 s).trans (by norm_num)⟩,
        fun s ↦ (hb.lam s).trans (by norm_num), fun s ↦ (hb.eta s).trans (by norm_num)⟩
  have hε2 : ∀ s, 1 + d.ε₂ s ≤ 1.0015 ∧ 0 < 1 + d.ε₂ s := fun s ↦ by
    have := (hsizes.1 s).2.1; rw [abs_le] at this; constructor <;> linarith
  have hε3 : ∀ s, 1 + d.ε₃ s ≤ 1.0015 ∧ 0 < 1 + d.ε₃ s := fun s ↦ by
    have := (hsizes.1 s).2.2; rw [abs_le] at this; constructor <;> linarith
  have hzC : ∀ s, ((run cstar).zOf k s).C = (run cstar).childC k ((run cstar).ofSlow k s) :=
    fun s ↦ by simp [TowerData.zOf, St.C]
  have hzΘ : ∀ s, ((run cstar).zOf k s).Θ = (run cstar).growth (k + 1) ((run cstar).ofSlow k s) :=
    fun s ↦ by simp [TowerData.zOf, St.Θ]
  have hzV : ∀ s, ((run cstar).zOf k s).V = (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
      (run cstar).whatD (k + 1) ((run cstar).ofSlow k s) := fun s ↦ by
    rfl
  have hMSD : M.SD = M.R.sv + cstar.D := by rw [← hMD]; rfl
  have hxz : ∀ s ∈ Icc 0 M.R.sv, M.R.x s = (run cstar).zOf k s := by
    intro s hs
    have h := htraj s ⟨hs.1, by rw [hMSD]; exact hs.2.trans (le_add_of_nonneg_right hD.le)⟩
    unfold FlatManoeuvre.traj at h
    rwa [ite_eq_left hs.2] at h
  have hOTtraj := M.overTilt
  have hyz : ∀ s ∈ Icc M.R.sv (M.R.sv + cstar.D), M.y s = (run cstar).zOf k s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hOTtraj.1]; exact hxz _ ⟨M.R.sv_pos.le, le_rfl⟩
    · have h' := htraj s ⟨M.R.sv_pos.le.trans hs.1, by rw [hMSD]; exact hs.2⟩
      unfold FlatManoeuvre.traj at h'
      rw [ite_eq_right (not_le.2 h), ite_eq_left (by rw [hMD]; exact hs.2)] at h'
      exact h'
  have hMsv : M.R.sv = sv := by
    rcases lt_trichotomy M.R.sv sv with h | h | h
    · exfalso
      have h1 := hbefore M.R.sv ⟨M.R.sv_pos.le, h⟩
      have h2 := M.R.crossing
      rw [hxz _ ⟨M.R.sv_pos.le, le_rfl⟩, hzC] at h2
      linarith
    · exact h
    · exfalso
      have h1 := M.R.before sv ⟨hsv.le, h⟩
      rw [hxz _ ⟨hsv.le, h.le⟩, hzC] at h1
      linarith [hcross]
  obtain ⟨hsv1, hCsv, -, -, hΦsv1, hσMpos, hCvpos, -⟩ :=
    stretch_bound_run_aux ⟨hbox.1, hbox.2⟩ d hd1 hsizes.1 hsizes.2.1 hsizes.2.2 M.R
  rw [hMD] at hOTtraj
  have hOTraw := hOTtraj
  set σM := ReducedSystem.dressedCoastSigma ((run cstar).psi0 (k + 1)) d M.R.sv
      (M.R.x M.R.sv) with hσMdef
  rw [hMsv] at hOTtraj hxz hyz hsv1 hCsv
  obtain ⟨Rc, hKc⟩ := (hrun cstar).kin (k + 1) (by omega) le_rfl
  obtain ⟨hk1, hk2⟩ := hkhat ((run cstar).manStart (k + 1)) ⟨le_rfl, hms_tD.le⟩
  have hkpos : 0 < (run cstar).khat k ((run cstar).manStart (k + 1)) :=
    lt_of_lt_of_le (by norm_num) hk1
  have hAms : 0 < Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) :=
    (mul_pos_iff_of_pos_left hψ0).1 hϖ
  have hlamdef : (run cstar).levelScale k =
      Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) /
      (Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
        (run cstar).khat k ((run cstar).manStart (k + 1))) := rfl
  have hlampos : 0 < (run cstar).levelScale k := by
    rw [hlamdef]; exact div_pos hAms (mul_pos hσc hkpos)
  have hlamϖ : (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) =
      (run cstar).varpiS k / (run cstar).khat k ((run cstar).manStart (k + 1)) := by
    rw [hlamdef]
    change _ = (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) / _
    field_simp
  have hK : (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) * ((run cstar).varpiS k)⁻¹ *
      (run cstar).khat k ((run cstar).manStart (k + 1)) = 1 := by
    rw [hlamϖ]; field_simp
  obtain ⟨htan0, _, htan2⟩ := excursion_le_aux_tan _ hψ0 hψ001
  have hCv0 : 0 < (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) :=
    div_pos hψ0 htan0
  have hCv1 : (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) *
      (Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1)) = 1 := by
    field_simp
  have hCvlo : 1 / 1.0001 ≤ (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) htan0]; linarith only [htan2]
  have hfloor : ∀ u ∈ Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)),
      (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) ≤ (run cstar).childC k u := by
    intro u hu
    have hms_u : (run cstar).manStart (k + 1) ≤ u := htv'.le.trans hu.1
    have hdrv := (hcond u ⟨htk_ms.le.trans (htv'.le.trans hu.1), hu.2⟩).2.1
    refine hdrv.2.2.1 hms_u ⟨sv, ⟨hsv.le, ?_⟩, hcross⟩
    have := hslow_mono _ _ hu.1
    rwa [hslow_of] at this
  have hCpos : ∀ u ∈ Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)), 0 <
      (run cstar).childC k u := fun u hu ↦ hCv0.trans_le (hfloor u hu)
  have hDm : cstar.D ∈ Ioc 0 rbD2 := ⟨hD, hDstar.trans (by unfold rbD2; norm_num)⟩
  have hΘy : ∀ s ∈ Icc M.R.sv (M.R.sv + cstar.D), 0 < (M.y s).Θ := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have h1 : k = 1 := by omega
      exact (realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd1
          (hbig h1) M.R hDm hOTraw).1
    · exact (realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd1 (hsmall h2) M.R
        ⟨hD, hDsmall h2⟩ hOTraw).1
  rw [hMsv] at hΘy
  have hΘot : ∀ s ∈ Icc sv (sv + cstar.D), 0 < ((run cstar).zOf k s).Θ := fun s hs ↦ by
    have := hΘy s hs; rwa [hyz s hs] at this
  have hsIcc : ∀ s ∈ Icc sv (sv + cstar.D), (run cstar).ofSlow k s ∈
      Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)) :=
    fun s hs ↦ ⟨hofs_le _ _ hs.1, by rw [← htD]; exact hofs_le _ _ hs.2⟩
  have hGs : ∀ s ∈ Icc sv (sv + cstar.D), 0 < (run cstar).growth (k + 1) ((run cstar).ofSlow k s) :=
    fun s hs ↦ by
    have := hΘot s hs; rwa [hzΘ] at this
  have hOT : ∀ s ∈ Ioo sv (sv + cstar.D),
      (run cstar).xiN (k + 1) ((run cstar).ofSlow k s) 0 = (1 + d.ε₃ s) *
          ((run cstar).childC k ((run cstar).ofSlow k s) *
            (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
              ((run cstar).childC k ((run cstar).ofSlow k s))) /
            otDen ((run cstar).psi0 (k + 1))
              (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
                ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
              ((run cstar).childC k ((run cstar).ofSlow k s))) *
                (run cstar).khat k ((run cstar).manStart (k + 1)) ∧
      ((run cstar).whatD (k + 1) ((run cstar).ofSlow k s) ≠ 0 →
        -(inner ℝ (perp ((run cstar).xiN (k + 1) ((run cstar).ofSlow k s)))
          ((run cstar).Glt (k + 1) ((run cstar).ofSlow k s))) /
            (‖(run cstar).xiN (k + 1) ((run cstar).ofSlow k s)‖ ^ 2 * (run cstar).Aflat4 (k + 1)) =
          (1 + d.ε₂ s) * (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
            (run cstar).varpiS k /
            (Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) * feedDen ((run cstar).psi0 (k + 1))
              ((run cstar).childC k ((run cstar).ofSlow k s)))) ∧
      HasDerivAt (fun s ↦ ((run cstar).zOf k s).V) ((1 + d.ε₃ s) *
          ((run cstar).childC k ((run cstar).ofSlow k s) *
            (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
              ((run cstar).childC k ((run cstar).ofSlow k s))) /
            otDen ((run cstar).psi0 (k + 1))
              (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
                ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
              ((run cstar).childC k ((run cstar).ofSlow k s)) * (run cstar).growth (k + 1)
                ((run cstar).ofSlow k s))) s ∧
      HasDerivAt (fun s ↦ ((run cstar).zOf k s).Θ)
        ((1 + d.ε₂ s) * (((run cstar).zOf k s).V / feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).childC k ((run cstar).ofSlow k s)))) s := by
    intro s hs
    have hd' : HasDerivAt ((run cstar).zOf k)
        (flatOverTiltField ((run cstar).psi0 (k + 1)) σM cstar.D sv d s
          ((run cstar).zOf k s)) s := by
      have h := hOTtraj.2.2 s hs
      rw [hyz s ⟨hs.1.le, hs.2.le⟩] at h
      exact h.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' ↦
          (hyz s' ⟨hs'.1.le, hs'.2.le⟩).symm)
    obtain ⟨h2, h3⟩ := hab_aux_landing_aux_route (run cstar) k _ Rc hKc s
        (hofs_mem s ⟨hsv.trans hs.1, hs.2⟩) _ hd'
    have e3 : flatOverTiltField ((run cstar).psi0 (k + 1)) σM cstar.D sv d s ((run cstar).zOf k s)
        3 = (1 + d.ε₃ s) *
        (((run cstar).zOf k s).C *
          (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv) ((run cstar).zOf k s).C) /
          otDen ((run cstar).psi0 (k + 1))
            (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv) ((run cstar).zOf k s).C - 1)
            ((run cstar).zOf k s).C *
          ((run cstar).zOf k s).Θ) := rfl
    have e2 : flatOverTiltField ((run cstar).psi0 (k + 1)) σM cstar.D sv d s
        ((run cstar).zOf k s) 2 =
        (1 + d.ε₂ s) * (((run cstar).zOf k s).V / feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).zOf k s).C) := rfl
    rw [e3, hzC, hzΘ] at h3
    rw [e2, hzC, hzV] at h2
    have hG : (run cstar).growth (k + 1) ((run cstar).ofSlow k s) ≠ 0 :=
      (hGs s ⟨hs.1.le, hs.2.le⟩).ne'
    refine ⟨hab_aux_landing_aux_solve hG hK h3.symm, fun hw ↦ ?_, ?_, ?_⟩
    · have hfd : feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).childC k ((run cstar).ofSlow k s)) ≠ 0 := by
        unfold feedDen; positivity
      exact hab_aux_landing_aux_solve_a hw hσc.ne' hϖ.ne' hfd h2.symm
    · have := (hasDerivAt_pi.1 hd') 3
      rw [e3, hzC, hzΘ] at this
      exact this
    · have := (hasDerivAt_pi.1 hd') 2
      rw [e2, hzC] at this
      exact this
  have hexp : Real.exp (0.0033 : ℝ) ≤ 1.0067 := by cega
  have hτC : ∀ u ∈ Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)),
      1 ≤ (run cstar).childC k u *
        (Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1)) :=
    fun u hu ↦ hCv1.ge.trans (mul_le_mul_of_nonneg_right (hfloor u hu) (div_pos htan0 hψ0).le)
  have hβge : ∀ s ∈ Icc sv (sv + cstar.D),
      1 ≤ flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
        ((run cstar).childC k ((run cstar).ofSlow k s)) := by
    intro s hs
    exact (flat_parking_exists_beta_aux hCv1 (div_pos htan0 hψ0).le hσMpos.le hD (sub_nonneg.2 hs.1)
        (by linarith only [hs.2])
      (hfloor _ (hsIcc s hs))).1
  have hβgt : ∀ s ∈ Ioo sv (sv + cstar.D),
      1 < flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
        ((run cstar).childC k ((run cstar).ofSlow k s)) :=
    fun s hs ↦ hab_aux_landing_aux_beta_gt (hτC _ (hsIcc s ⟨hs.1.le, hs.2.le⟩)) hσMpos
      (sub_pos.2 hs.1) (by linarith only [hs.2])
  have hVcont : ContinuousOn (fun s ↦ ((run cstar).zOf k s).V) (Icc sv (sv + cstar.D)) :=
    (continuous_apply 3).comp_continuousOn (hOTtraj.2.1.congr fun s hs ↦ (hyz s hs).symm)
  have hVd : ∀ s ∈ Ioo sv (sv + cstar.D), deriv (fun s ↦ ((run cstar).zOf k s).V) s < 0 := by
    intro s hs
    rw [(hOT s hs).2.2.1.deriv]
    have hC := hCpos _ (hsIcc s ⟨hs.1.le, hs.2.le⟩)
    have hβ := hβgt s hs
    have hden : 0 < otDen ((run cstar).psi0 (k + 1))
        (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
          ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
        ((run cstar).childC k ((run cstar).ofSlow k s)) := by
      unfold otDen; exact Real.sqrt_pos.2 (by positivity)
    have h1 : (run cstar).childC k ((run cstar).ofSlow k s) *
        (1 - flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
          ((run cstar).childC k ((run cstar).ofSlow k s))) /
        otDen ((run cstar).psi0 (k + 1))
          (flatBeta ((run cstar).psi0 (k + 1)) σM cstar.D (s - sv)
            ((run cstar).childC k ((run cstar).ofSlow k s)) - 1)
          ((run cstar).childC k ((run cstar).ofSlow k s)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hC (sub_neg.2 hβ)) hden
    exact mul_neg_of_pos_of_neg (hε3 s).2 (mul_neg_of_neg_of_pos h1 (hGs s ⟨hs.1.le, hs.2.le⟩))
  have hVanti : StrictAntiOn (fun s ↦ ((run cstar).zOf k s).V) (Icc sv (sv + cstar.D)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hVcont (by rw [interior_Icc]; exact hVd)
  have hVend : ((run cstar).zOf k (sv + cstar.D)).V = 0 := by rw [hzV, htD, hpark, mul_zero]
  have hVpos : ∀ s ∈ Ico sv (sv + cstar.D), 0 < ((run cstar).zOf k s).V := by
    intro s hs
    have := hVanti ⟨hs.1, hs.2.le⟩ ⟨by linarith only [hs.1, hs.2], le_rfl⟩ hs.2
    dsimp only at this
    rwa [hVend] at this
  have hwpos' : ∀ s ∈ Ico sv (sv + cstar.D), 0 <
      (run cstar).whatD (k + 1) ((run cstar).ofSlow k s) := by
    intro s hs
    have := hVpos s hs
    rw [hzV] at this
    exact (mul_pos_iff_of_pos_left (mul_pos hψ0 hlampos)).1 this
  have hsol := M.R.solves
  rw [hMsv] at hsol
  obtain ⟨_, hxd⟩ := hsol
  have hzd0 : ∀ s ∈ Ioo 0 sv, HasDerivAt ((run cstar).zOf k)
      (dressedRsField ((run cstar).psi0 (k + 1)) d s (flatControl s) ((run cstar).zOf k s)) s := by
    intro s hs
    have h := hxd s hs
    rw [hxz s ⟨hs.1.le, hs.2.le⟩] at h
    exact h.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' ↦
        (hxz s' ⟨hs'.1.le, hs'.2.le⟩).symm)
  have hslow_lt : ∀ a b, a < b → (run cstar).slow k a < (run cstar).slow k b := fun a b hab ↦ by
    rw [hslowEq, hslowEq]; exact mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) hϖ
  have hslow_ms : (run cstar).slow k ((run cstar).manStart (k + 1)) = 0 := by
    unfold TowerData.slow; simp
  have htkD : T.t k < (run cstar).t (k + 1) := htk_ms.trans hms_tD
  have hϖσ : (run cstar).varpiS k ≤
      (run cstar).psi0 (k + 1) * (1.0067 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1))) := by
    rw [← div_le_iff₀' hψ0]
    calc (run cstar).varpiS k / (run cstar).psi0 (k + 1)
        = Real.exp 0.0033 * (Real.exp (-0.0033) *
          ((run cstar).varpiS k / (run cstar).psi0 (k + 1))) := by
          rw [← mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ 1.0067 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) :=
          mul_le_mul hexp hsig.1 (by positivity) (by norm_num)
  have hψlam : (run cstar).psi0 (k + 1) * (run cstar).levelScale k =
      (run cstar).varpiS k / ((run cstar).khat k ((run cstar).manStart (k + 1)) *
        Real.sqrt (κ * (run cstar).Aflat4 (k + 1))) :=
    (eq_div_of_mul_eq hσc.ne' hlamϖ).trans (div_div _ _ _)
  have hpre := dressedRun_pos_unique_a_aux _ c₀ Θ₀ w ⟨hbox.1, hbox.2⟩ d hd1 hsizes.1 M.R
  rw [hMsv] at hpre
  have hΘVpre : ∀ s ∈ Ioc 0 sv, 0 < ((run cstar).zOf k s).Θ ∧ 0 < ((run cstar).zOf k s).V := by
    intro s hs
    have h := hpre s hs
    rwa [hxz s ⟨hs.1.le, hs.2⟩] at h
  have hΘ0 : 0 < ((run cstar).zOf k 0).Θ := by
    rw [← hxz 0 ⟨le_rfl, hsv.le⟩, M.R.init]
    simp only [St.Θ, rsInit, Fin.isValue, Matrix.cons_val]
    exact hbox.2
  have hGman : ∀ u ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)), 0 <
      (run cstar).growth (k + 1) u := by
    intro u hu
    have hs0 : 0 ≤ (run cstar).slow k u := by have := hslow_mono _ _ hu.1; rwa [hslow_ms] at this
    have hsD : (run cstar).slow k u ≤ sv + cstar.D := by
      have := hslow_mono _ _ hu.2; rwa [hSD] at this
    rw [← hof_slow u, ← hzΘ]
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← h0]; exact hΘ0
    rcases le_or_gt ((run cstar).slow k u) sv with h1 | h1
    · exact (hΘVpre _ ⟨h0, h1⟩).1
    · exact hΘot _ ⟨h1.le, hsD⟩
  have hpreI : ∀ s ∈ Ioo 0 sv, 0 < (run cstar).xiN (k + 1) ((run cstar).ofSlow k s) 0 ∧
      0 < -(inner ℝ (perp ((run cstar).xiN (k + 1) ((run cstar).ofSlow k s)))
        ((run cstar).Glt (k + 1) ((run cstar).ofSlow k s))) /
          (‖(run cstar).xiN (k + 1) ((run cstar).ofSlow k s)‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ∧
      -(inner ℝ (perp ((run cstar).xiN (k + 1) ((run cstar).ofSlow k s)))
        ((run cstar).Glt (k + 1) ((run cstar).ofSlow k s))) /
          (‖(run cstar).xiN (k + 1) ((run cstar).ofSlow k s)‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ≤
            1.32 := by
    intro s hs
    have hu : (run cstar).ofSlow k s ∈ Ioo ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) :=
      hofs_mem s ⟨hs.1, by linarith only [hs.2, hD]⟩
    obtain ⟨h2, h3⟩ := hab_aux_landing_aux_route (run cstar) k _ Rc hKc _ hu _ (hzd0 _ hs)
    have e3 : dressedRsField ((run cstar).psi0 (k + 1)) d s (flatControl s) ((run cstar).zOf k s)
        3 = (1 + d.ε₃ s) *
        (torque ((run cstar).psi0 (k + 1)) (flatControl s) ((run cstar).zOf k s).C *
          ((run cstar).zOf k s).Θ) := rfl
    have e2 : dressedRsField ((run cstar).psi0 (k + 1)) d s (flatControl s)
        ((run cstar).zOf k s) 2 =
        (1 + d.ε₂ s) * (((run cstar).zOf k s).V / feedDen ((run cstar).psi0 (k + 1))
          ((run cstar).zOf k s).C) := rfl
    rw [e3, hzC, hzΘ] at h3
    rw [e2, hzC, hzV] at h2
    obtain ⟨hΘs, hVs⟩ := hΘVpre s ⟨hs.1, hs.2.le⟩
    rw [hzΘ] at hΘs
    rw [hzV] at hVs
    have hws : (run cstar).whatD (k + 1) ((run cstar).ofSlow k s) ≠ 0 :=
      ((mul_pos_iff_of_pos_left (mul_pos hψ0 hlampos)).1 hVs).ne'
    have hb := hab_aux_landing_aux_solve hΘs.ne' hK h3.symm
    have hβ : overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s)) < 1 := by
      have := hbefore s ⟨hs.1.le, hs.2⟩; dsimp only at this; exact this
    obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux s
    have hcos : 0 < Real.cos ((run cstar).psi0 (k + 1) * flatControl s) := by
      unfold flatControl
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith only [Real.pi_gt_three, mul_nonneg hψ0.le hH0]
      · have h1 := mul_le_mul_of_nonneg_left hH1 hψ0.le
        rw [mul_one] at h1
        linarith only [Real.pi_gt_three, h1, hψ01]
    have htq : 0 < torque ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s)) := by
      rw [ReducedSystem.hab_h1_signs_torque_aux _ _ _ hψ0.ne' hcos.ne']; exact mul_pos
          hcos (sub_pos.2 hβ)
    have hfd0 : 0 < feedDen ((run cstar).psi0 (k + 1))
        ((run cstar).childC k ((run cstar).ofSlow k s)) := by
      unfold feedDen; positivity
    have ha := hab_aux_landing_aux_solve_a hws hσc.ne' hϖ.ne' hfd0.ne' h2.symm
    refine ⟨by rw [hb]; exact mul_pos (mul_pos (hε3 _).2 htq) hkpos, ?_, ?_⟩
    · rw [ha]; exact div_pos (mul_pos (mul_pos (mul_pos (hε2 _).2 hψ0) hlampos) hϖ)
          (mul_pos hσc hfd0)
    · rw [ha]
      have hfd : (run cstar).psi0 (k + 1) ^ 2 ≤
          feedDen ((run cstar).psi0 (k + 1)) ((run cstar).childC k ((run cstar).ofSlow k s)) := by
        unfold feedDen; nlinarith only [sq_nonneg ((run cstar).childC k ((run cstar).ofSlow k s))]
      exact hab_aux_window_aux_abound hψ0 hσc hk1 hfd (hε2 _).1 hϖ.le hϖσ hψlam
  have hξC : ContinuousOn ((run cstar).xiN (k + 1)) (Icc (T.t k) ((run cstar).t (k + 1))) :=
    (reduced_dressed_prefix_aux_smooth_xi (run cstar) (k + 1) (by omega) _ Rc hKc hwfc
      (a := T.t k) htIn.le htkD).continuousOn
  have hGC : ContinuousOn (fun u ↦ (run cstar).Glt (k + 1) u)
      (Icc (T.t k) ((run cstar).t (k + 1))) :=
    (reduced_dressed_prefix_aux_smooth_G (run cstar) (k + 1) _ hwfc
      (a := T.t k) htIn.le).continuousOn
  obtain ⟨hgrC1, hwhC1⟩ := reduced_dressed_prefix_aux_smooth_amp (run cstar) (k + 1) _ Rc hKc hwfc
      (a := T.t k) htIn.le htkD
  have hgrC := hgrC1.continuousOn
  have hwhC := hwhC1.continuousOn
  have hxi_ne : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), (run cstar).xiN (k + 1) u ≠ 0 := by
    intro u hu h0
    have hlev := ((hcond u hu).2.1).2.2.2.1
    rw [h0] at hlev
    simp [perp] at hlev
  have hcontb : ContinuousOn (fun u ↦ (run cstar).xiN (k + 1) u 0)
      (Icc (T.t k) ((run cstar).t (k + 1))) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hξC
  have hconta : ContinuousOn (fun u ↦
      -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
      (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) (Icc (T.t k)
        ((run cstar).t (k + 1))) :=
    ((frame2D_facts_aux_perp_continuous.comp_continuousOn hξC).inner hGC).neg.div
      ((hξC.norm.pow 2).mul continuousOn_const)
      (fun u hu ↦ mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hxi_ne u hu))) hA4.ne')
  have hσB : ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).sigma κ =
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) :=
    (hab_aux_reads (run cstar) k _ Rc hKc (by rw [htIn]; exact htkD.le)).2.2.1
  have htkmem : T.t k ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) := ⟨htIn.le, htkD.le⟩
  have hR0 : (run cstar).Rhat (k + 1) (T.t k) (T.t k) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hKc.Rhat_eq (T.t k) htkmem (T.t k) htkmem]
    exact Rc.prop.init (T.t k) htkmem
  have hG1 : (run cstar).growth (k + 1) (T.t k) = 1 := by
    change (run cstar).Rhat (k + 1) (T.t k) ((run cstar).tIn (k + 1)) (e 0) 0 = 1
    rw [htIn, hR0]; simp [e]
  have hW0 : (run cstar).whatD (k + 1) (T.t k) = 0 := by
    change (run cstar).Rhat (k + 1) (T.t k) ((run cstar).tIn (k + 1)) (e 0) 1 = 0
    rw [htIn, hR0]; simp [e]
  have hIms : Icc (T.t k) ((run cstar).manStart (k + 1)) ⊆ Icc (T.t k) ((run cstar).t (k + 1)) :=
    Icc_subset_Icc le_rfl hms_tD.le
  have hchild := fun x (hx : x ∈ Ioo (T.t k) ((run cstar).manStart (k + 1))) ↦
    reduced_dressed_prefix_aux_child (run cstar) k _ Rc hKc x
      ⟨by rw [htIn]; exact hx.1, hx.2.trans hms_tD⟩
  have hboot := hab_aux_window_aux_boot htk_ms.le (hgrC.mono hIms) (hwhC.mono hIms) hG1 hW0
    (A := fun u ↦ Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
      (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))))
    (B := fun u ↦ Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) * (run cstar).xiN (k + 1) u 0)
    (fun x hx ↦ by have h := (hchild x hx).1; rw [hσB] at h; exact h)
    (fun x hx ↦ by have h := (hchild x hx).2; rw [hσB] at h; exact h)
    (fun x hx ↦ mul_nonneg hσc.le (hwin x ⟨hx.1.le, hx.2.le⟩).2.1.le)
    (fun x hx ↦ mul_nonneg hσc.le (hwin x ⟨hx.1.le, hx.2.le⟩).1.le)
  have hSR := hS.1
  have hAfl : (run cstar).Aflat k = T.Aflat k :=
    hab_aux_window_aux_aflat T (run cstar) k hk (hrun cstar).agrees hSR
  have hrec := hcond ((run cstar).t (k + 1)) ⟨htkD.le, le_rfl⟩
  have hAw : Real.exp (-(1e-6 : ℝ)) ≤ (run cstar).Agrad k ((run cstar).manStart (k + 1)) /
      (run cstar).Aflat k :=
    (hrec.1.2.2.2.2.1 _ ⟨htk_ms.le, hms_tD.le⟩).1
  have hwl : T.t k + 0.7 / T.sigmaFlat (k - 1) ≤ (run cstar).manStart (k + 1) :=
    hrec.2.1.2.2.2.2.2.1 hk hms_tD.le
  have hρ : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk le_rfl
  have hAk1 : 0 < T.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (Nat.sub_le k 1)
  have hAk : 0 < T.Aflat k := hSR.Aflat_pos k le_rfl
  have hAA : 1e10 * T.Aflat (k - 1) ≤ T.Aflat k := by
    unfold TowerData.rho at hρ; rwa [le_div_iff₀ hAk1] at hρ
  have hAms' : Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤
      (run cstar).Agrad k ((run cstar).manStart (k + 1)) := by
    rw [hAfl] at hAw; rwa [le_div_iff₀ hAk] at hAw
  have hσf : 0 < T.sigmaFlat (k - 1) := Real.sqrt_pos.2 (mul_pos hκ hAk1)
  have hϖψ : (run cstar).varpiS k / (run cstar).psi0 (k + 1) =
      Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) := by
    unfold TowerData.varpiS; field_simp
  have hσc_ge : Real.exp (-0.0033) *
      Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) ≤
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := by rw [← hϖψ]; exact hsig.1
  have hkey : 2 * T.sigmaFlat (k - 1) ≤ 0.7 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := by
    have h1 : κ * (Real.exp (-(1e-6 : ℝ)) * (1e10 * T.Aflat (k - 1))) ≤
        κ * (run cstar).Agrad k ((run cstar).manStart (k + 1)) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hAA (Real.exp_pos _).le).trans hAms') hκ.le
    have h2 := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * (1e10 * T.Aflat (k - 1)))) =
        Real.sqrt (Real.exp (-(1e-6 : ℝ)) * 1e10) * T.sigmaFlat (k - 1) := by
      unfold TowerData.sigmaFlat
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have h4 : (9e4 : ℝ) ≤ Real.sqrt (Real.exp (-(1e-6 : ℝ)) * 1e10) := by cega
    have h5 : (0.99 : ℝ) ≤ Real.exp (-0.0033) := by cega
    calc 2 * T.sigmaFlat (k - 1) ≤
          0.7 * (0.99 * ((9e4 : ℝ) * T.sigmaFlat (k - 1))) := by linarith only [hσf]
      _ ≤ 0.7 * (Real.exp (-0.0033) *
          (Real.sqrt (Real.exp (-(1e-6 : ℝ)) * 1e10) * T.sigmaFlat (k - 1))) := by gcongr
      _ = 0.7 * (Real.exp (-0.0033) *
          Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * (1e10 * T.Aflat (k - 1))))) := by rw [h3]
      _ ≤ 0.7 * (Real.exp (-0.0033) *
          Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1)))) := by gcongr
      _ ≤ 0.7 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := by linarith only [hσc_ge]
  have hburn_ms : T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤
      (run cstar).manStart (k + 1) := by
    have : 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤ 0.7 / T.sigmaFlat (k - 1) := by
      rw [div_le_div_iff₀ hσc hσf]; linarith only [hkey]
    linarith only [this, hwl]
  have hrsup : ∀ s ∈ Icc 0 sv, ((run cstar).zOf k s).V / ((run cstar).zOf k s).Θ ≤ 0.3015 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have h1 : k = 1 := by omega
      have hc := (hW.realizedBig.crossing _ c₀ Θ₀ w hbox d hd1 (hbig h1) M.R).2.2.2
      intro s hs
      have := hc s (by rw [hMsv]; exact hs)
      rwa [hxz s hs] at this
    · have hr := hsmall h2
      have heps8 : ∀ s, |d.ε₁ s| ≤ 0.0008 ∧ |d.ε₂ s| ≤ 0.0008 ∧ |d.ε₃ s| ≤ 0.0008 :=
        fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
      obtain ⟨Cfun, R', hx, hsv', hm1, hm2, -, -⟩ :=
        realized_firstRoot_exists_fold_aux hbox hd1 heps8 hr.lam hr.eta
        (by norm_num) (by norm_num) (by norm_num)
          (by norm_num : (4e-12 : ℝ) * 6 + 1e-10 ≤ 0.0002) M.R hDm hOTraw
      have hc := (hW.dressedSmall.crossing _ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R').2.2.2
      intro s hs
      have := hc s (by rw [hsv', hMsv]; exact hs)
      rw [hx, hxz s hs] at this
      linarith only [this]
  have hηadd : ∀ s, |d.ηadd s| ≤ 1e-10 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · exact (hbig (by omega)).eta
    · exact (hsmall h2).eta
  obtain ⟨Cfun, R', hxR', hsvR', hm1, hm2, -, -⟩ :=
    realized_firstRoot_exists_fold_aux hbox hd1 hsizes.1 hsizes.2.1 hηadd
    le_rfl le_rfl (by norm_num) (by norm_num : (0.00032 : ℝ) * 6 + 1e-10 ≤ 0.002) M.R hDm hOTraw
  have hfl := flat_dressed_slope_floor _ c₀ Θ₀ w hbox (d.fold Cfun) hm1 0.0015 0.002 hm2
      le_rfl le_rfl R'
  have hrfloor : ∀ s ∈ Icc 0 sv,
      min (((run cstar).zOf k 0).V / ((run cstar).zOf k 0).Θ) (0.63 * (run cstar).psi0 (k + 1)) ≤
      ((run cstar).zOf k s).V / ((run cstar).zOf k s).Θ := by
    intro s hs
    have := hfl s (by rw [hsvR', hMsv]; exact hs)
    rw [hxR', hxz s hs, hxz 0 ⟨le_rfl, hsv.le⟩] at this
    exact this
  have hlam_le : (run cstar).levelScale k ≤ 1.0067 / 0.991 := by
    rw [hlamdef, div_le_div_iff₀ (mul_pos hσc hkpos) (by norm_num)]
    have h1 : Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) ≤
        1.0067 * Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) := le_of_mul_le_mul_left hϖσ hψ0
    exact (mul_le_mul h1 hk1 (by norm_num) (by positivity)).trans_eq (by ring)
  have hlam_ge : 0.997 ≤ (run cstar).levelScale k := by
    rw [hlamdef, le_div_iff₀ (mul_pos hσc hkpos)]
    have h1 : Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤
        Real.exp 1e-6 * Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) := by
      rw [← hϖψ]; exact hsig.2
    have he6 : Real.exp (1e-6 : ℝ) ≤ 1.000002 := by cega
    have h2 : Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤
        1.000002 * Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) :=
      h1.trans (mul_le_mul_of_nonneg_right he6 hAms.le)
    linarith only [mul_le_mul h2 hk2 hkpos.le (by positivity), hAms.le]
  have hsl0 : ∀ u ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).ofSlow k sv),
      (run cstar).slow k u ∈ Icc 0 sv ∧ (run cstar).ofSlow k ((run cstar).slow k u) = u := by
    intro u hu
    refine ⟨⟨?_, ?_⟩, hof_slow u⟩
    · have := hslow_mono _ _ hu.1; rwa [hslow_ms] at this
    · have := hslow_mono _ _ hu.2; rwa [hslow_of] at this
  have hr0 : ((run cstar).zOf k 0).V / ((run cstar).zOf k 0).Θ =
      (run cstar).psi0 (k + 1) * (run cstar).levelScale k *
        ((run cstar).whatD (k + 1) ((run cstar).manStart (k + 1)) / (run cstar).growth (k + 1)
          ((run cstar).manStart (k + 1))) := by
    rw [hzV, hzΘ, hofs0]; ring
  have hwms := hwin ((run cstar).manStart (k + 1)) ⟨htk_ms.le, le_rfl⟩
  have hGms : 0 < (run cstar).growth (k + 1) ((run cstar).manStart (k + 1)) :=
    hGman _ ⟨le_rfl, hms_tD.le⟩
  have hratio : 0.619 ≤ (run cstar).whatD (k + 1) ((run cstar).manStart (k + 1)) /
      (run cstar).growth (k + 1) ((run cstar).manStart (k + 1)) := by
    rw [le_div_iff₀ hGms]; exact hwms.2.2.2.2.2 hburn_ms
  have htvD : (run cstar).ofSlow k sv < (run cstar).t (k + 1) := by
    rw [← htD]; exact hofs_lt _ _ (by linarith only [hD])
  have hbot : ∀ u ∈ Ioo ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)),
      (run cstar).xiN (k + 1) u 0 ≤ 0 := by
    intro u hu
    have hs : (run cstar).slow k u ∈ Ioo sv (sv + cstar.D) :=
      ⟨by have := hslow_lt _ _ hu.1; rwa [hslow_of] at this,
        by have := hslow_lt _ _ hu.2; rwa [hSD] at this⟩
    have hb := (hOT _ hs).1
    rw [hof_slow] at hb
    have hC := hCpos u ⟨hu.1.le, hu.2.le⟩
    have hβ1 := hβge _ ⟨hs.1.le, hs.2.le⟩
    rw [hof_slow] at hβ1
    rw [hb]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hε3 _).2.le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC.le (sub_nonpos.2 hβ1))
        (Real.sqrt_nonneg _))) hkpos.le
  have hbap : ∀ u ∈ Ioo ((run cstar).manStart (k + 1)) ((run cstar).ofSlow k sv), 0 <
      (run cstar).xiN (k + 1) u 0 := by
    intro u hu
    have hs : (run cstar).slow k u ∈ Ioo 0 sv :=
      ⟨by have := hslow_lt _ _ hu.1; rwa [hslow_ms] at this,
        by have := hslow_lt _ _ hu.2; rwa [hslow_of] at this⟩
    have := (hpreI _ hs).1
    rwa [hof_slow] at this
  have hbtv : (run cstar).xiN (k + 1) ((run cstar).ofSlow k sv) 0 = 0 := by
    have hcl1 : closure (Ioo ((run cstar).manStart (k + 1)) ((run cstar).ofSlow k sv)) =
        Icc ((run cstar).manStart (k + 1)) ((run cstar).ofSlow k sv) := closure_Ioo htv'.ne
    have hcl2 : closure (Ioo ((run cstar).ofSlow k sv) ((run cstar).t (k + 1))) =
        Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)) := closure_Ioo htvD.ne
    have hge : (fun _ : ℝ ↦ (0 : ℝ)) ((run cstar).ofSlow k sv) ≤
        (run cstar).xiN (k + 1) ((run cstar).ofSlow k sv) 0 :=
      le_on_closure (f := fun _ : ℝ ↦ (0 : ℝ))
        (g := fun u ↦ (run cstar).xiN (k + 1) u 0) (fun u hu ↦ (hbap u hu).le)
        continuousOn_const (hcontb.mono (by rw [hcl1]; exact Icc_subset_Icc htk_ms.le htvD.le))
        (by rw [hcl1]; exact ⟨htv'.le, le_rfl⟩)
    have hle : (run cstar).xiN (k + 1) ((run cstar).ofSlow k sv) 0 ≤
        (fun _ : ℝ ↦ (0 : ℝ)) ((run cstar).ofSlow k sv) :=
      le_on_closure (f := fun u ↦ (run cstar).xiN (k + 1) u 0) (g := fun _ : ℝ ↦ (0 : ℝ)) hbot
        (hcontb.mono (by rw [hcl2]; exact Icc_subset_Icc (htk_ms.trans htv').le le_rfl))
          continuousOn_const
        (by rw [hcl2]; exact ⟨le_rfl, htvD.le⟩)
    exact le_antisymm hle hge
  have hzcOT : ContinuousOn ((run cstar).zOf k) (Icc sv (sv + cstar.D)) :=
    hOTtraj.2.1.congr fun s hs ↦ (hyz s hs).symm
  have hslowC : Continuous ((run cstar).slow k) := by
    unfold TowerData.slow; exact continuous_const.mul (continuous_id.sub continuous_const)
  have hmaps : MapsTo ((run cstar).slow k) (Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)))
      (Icc sv (sv + cstar.D)) := by
    intro u hu
    exact ⟨by have := hslow_mono _ _ hu.1; rwa [hslow_of] at this,
        by have := hslow_mono _ _ hu.2; rwa [hSD] at this⟩
  have hCc : ContinuousOn (fun u ↦ ((run cstar).zOf k ((run cstar).slow k u)).C)
      (Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1))) :=
    (continuous_apply 0).comp_continuousOn (hzcOT.comp hslowC.continuousOn hmaps)
  have hFc : ContinuousOn (fun u ↦ (1 + d.ε₂ ((run cstar).slow k u)) * (run cstar).psi0 (k + 1) *
      (run cstar).levelScale k *
      (run cstar).varpiS k / (Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
        feedDen ((run cstar).psi0 (k + 1)) (((run cstar).zOf k ((run cstar).slow k u)).C)))
      (Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1))) := by
    have h2 : Continuous (fun u ↦ 1 + d.ε₂ ((run cstar).slow k u)) :=
      continuous_const.add (hd1.2.1.continuous.comp hslowC)
    have hfd : ContinuousOn (fun u ↦
        feedDen ((run cstar).psi0 (k + 1)) (((run cstar).zOf k ((run cstar).slow k u)).C))
        (Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1))) := by
      unfold feedDen; exact continuousOn_const.add (hCc.pow 2)
    refine ((((h2.continuousOn).mul continuousOn_const).mul continuousOn_const).mul
        continuousOn_const).div
      (continuousOn_const.mul hfd) fun u _ ↦ ?_
    exact mul_ne_zero hσc.ne' (by unfold feedDen; positivity)
  have hEqI : EqOn (fun u ↦
      -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)))
      (fun u ↦ (1 + d.ε₂ ((run cstar).slow k u)) * (run cstar).psi0 (k + 1) *
        (run cstar).levelScale k *
        (run cstar).varpiS k / (Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) *
          feedDen ((run cstar).psi0 (k + 1)) (((run cstar).zOf k ((run cstar).slow k u)).C)))
      (Ioo ((run cstar).ofSlow k sv) ((run cstar).t (k + 1))) := by
    intro u hu
    have hs : (run cstar).slow k u ∈ Ioo sv (sv + cstar.D) :=
      ⟨by have := hslow_lt _ _ hu.1; rwa [hslow_of] at this,
        by have := hslow_lt _ _ hu.2; rwa [hSD] at this⟩
    have hw : (run cstar).whatD (k + 1) u ≠ 0 := by
      have := hwpos' _ ⟨hs.1.le, hs.2⟩; rw [hof_slow] at this; exact this.ne'
    have h := (hOT _ hs).2.1
    rw [hof_slow] at h
    beta_reduce
    rw [h hw, hzC, hof_slow]
  have hEq := hEqI.of_subset_closure (hconta.mono (Icc_subset_Icc (htk_ms.trans htv').le le_rfl))
      hFc Ioo_subset_Icc_self
    (by rw [closure_Ioo htvD.ne])
  have haot : ∀ u ∈ Icc ((run cstar).ofSlow k sv) ((run cstar).t (k + 1)),
      0 < -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ∧
      -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) ≤ 1.32 := by
    intro u hu
    have e : -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) = _ := hEq hu
    rw [e]
    beta_reduce
    rw [hzC, hof_slow]
    have hCf := hfloor u hu
    have hC := hCpos u hu
    have hfd0 : 0 < feedDen ((run cstar).psi0 (k + 1)) ((run cstar).childC k u) := by
      unfold feedDen; positivity
    refine ⟨div_pos (mul_pos (mul_pos (mul_pos (hε2 _).2 hψ0) hlampos) hϖ) (mul_pos hσc hfd0), ?_⟩
    have hClo : 1 / 1.0001 ≤ (run cstar).childC k u := hCvlo.trans hCf
    have hfd : (1 / 1.0001) ^ 2 ≤ feedDen ((run cstar).psi0 (k + 1)) ((run cstar).childC k u) := by
      unfold feedDen
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 1.0001) hClo 2,
          sq_nonneg ((run cstar).psi0 (k + 1))]
    have h := hab_aux_landing_aux_abound hσc hk1 hfd (hε2 ((run cstar).slow k u)).1 hϖ.le hϖσ hψlam
    have hψsq : 1.3 * (run cstar).psi0 (k + 1) ^ 2 ≤ 1.32 := by nlinarith only [hψ0, hψ01]
    exact h.trans hψsq
  refine ⟨(run cstar).ofSlow k sv, htk_ms.trans htv', htvD, htv', hbtv, ?_, hburn_ms.trans htv'.le,
      hconta, hcontb, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases le_or_gt u ((run cstar).manStart (k + 1)) with h | h
    · exact (hwin u ⟨hu.1, h⟩).1
    · exact hbap u ⟨h, hu.2⟩
  · intro u hu
    rcases le_or_gt u ((run cstar).manStart (k + 1)) with h | h
    · obtain ⟨-, ha, ha', -⟩ := hwin u ⟨hu.1, h⟩
      exact ⟨ha, ha', by linarith only [(hboot u ⟨hu.1, h⟩).1]⟩
    · rcases lt_or_ge u ((run cstar).ofSlow k sv) with h' | h'
      · have hs : (run cstar).slow k u ∈ Ioo 0 sv :=
          ⟨by have := hslow_lt _ _ h; rwa [hslow_ms] at this,
            by have := hslow_lt _ _ h'; rwa [hslow_of] at this⟩
        have := hpreI _ hs
        rw [hof_slow] at this
        exact ⟨this.2.1, this.2.2, hGman u ⟨h.le, hu.2⟩⟩
      · exact ⟨(haot u ⟨h', hu.2⟩).1, (haot u ⟨h', hu.2⟩).2, hGman u ⟨h.le, hu.2⟩⟩
  · intro u hu
    rcases le_or_gt u ((run cstar).manStart (k + 1)) with h | h
    · exact (hwin u ⟨hu.1, h⟩).2.2.2.2.1
    · obtain ⟨hs, hus⟩ := hsl0 u ⟨h.le, hu.2⟩
      have hr := hrsup _ hs
      rw [hzV, hzΘ, hus] at hr
      have hG := hGman u ⟨h.le, hu.2.trans htvD.le⟩
      rw [div_le_iff₀ hG] at hr
      have hw0 : 0 < (run cstar).whatD (k + 1) u := by
        have hs' : (run cstar).slow k u ∈ Ioc 0 sv :=
          ⟨by have := hslow_lt _ _ h; rwa [hslow_ms] at this, hs.2⟩
        have := (hΘVpre _ hs').2
        rw [hzV, hus] at this
        exact (mul_pos_iff_of_pos_left (mul_pos hψ0 hlampos)).1 this
      have h1 : (run cstar).psi0 (k + 1) * (run cstar).whatD (k + 1) u * 0.997 ≤
          (run cstar).psi0 (k + 1) * (run cstar).levelScale k * (run cstar).whatD (k + 1) u := by
        have := mul_le_mul_of_nonneg_left hlam_ge (mul_pos hψ0 hw0).le
        linarith only [this]
      rw [div_mul_eq_mul_div, le_div_iff₀ hψ0]
      nlinarith only [hr, h1, hG.le]
  · intro u hu
    have hu0 : T.t k ≤ u :=
      le_trans (by linarith only [div_pos (by norm_num : (0 : ℝ) < 2) hσc]) hu.1
    rcases le_or_gt u ((run cstar).manStart (k + 1)) with h | h
    · exact (hwin u ⟨hu0, h⟩).2.2.2.2.2 hu.1
    · obtain ⟨hs, hus⟩ := hsl0 u ⟨h.le, hu.2⟩
      have hr := hrfloor _ hs
      rw [hr0, hzV, hzΘ, hus] at hr
      have hG := hGman u ⟨h.le, hu.2.trans htvD.le⟩
      have hpl0 : 0 < (run cstar).psi0 (k + 1) * (run cstar).levelScale k := mul_pos hψ0 hlampos
      have hmin : 0.619 * ((run cstar).psi0 (k + 1) * (run cstar).levelScale k) ≤
          min ((run cstar).psi0 (k + 1) * (run cstar).levelScale k *
            ((run cstar).whatD (k + 1) ((run cstar).manStart (k + 1)) / (run cstar).growth (k + 1)
              ((run cstar).manStart (k + 1))))
            (0.63 * (run cstar).psi0 (k + 1)) :=
        le_min (by nlinarith only [hratio, hpl0]) (by nlinarith only [hlam_le, hψ0, hlampos])
      have h2 := hmin.trans hr
      rw [le_div_iff₀ hG] at h2
      nlinarith only [h2, hpl0]
  · intro u hu
    exact (hwin u ⟨hu.1, hu.2.trans hburn_ms⟩).2.2.2.1 hu.2

/-- The landed member satisfies the amplitude hypotheses `Hab` and `HabSel` of chapter 07 for every
matching recipe of its child: there is a time `tv` with the coefficient bounds and the sign pattern
of the growth and `whatD` up to `t (k + 1)`. -/
theorem hab_of_selected_run {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State Cg k) (βnext : ℝ) (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hdr : RunDressed T k run)
    (cstar : ControlMember flatScheme)
    (hW : LandingWindowsW)
    (hcond : ∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)), StageRecords Cg Cε T (run cstar) k s)
    (hvert : (run cstar).xiN (k + 1) ((run cstar).t (k + 1)) 0 = 0) (hDstar : cstar.D ≤ 1.556)
    (hDsmall : 2 ≤ k → cstar.D ≤ rsD2)
    (hpark : (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0)
    (hA4 : 0 < (run cstar).Aflat4 (k + 1))
    (hsig : Real.exp (-0.0033) * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)) ≤
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ∧
      Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤
        Real.exp 1e-6 * ((run cstar).varpiS k / (run cstar).psi0 (k + 1)))
    (hwfc : ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).WellFormed)
    (hkhat : ∀ u ∈ Icc ((run cstar).manStart (k + 1)) ((run cstar).t (k + 1)), 0.991 ≤
      (run cstar).khat k u ∧ (run cstar).khat k u ≤ 1.002)
    (hβex : ∀ sv σv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s)) < 1) →
      overTilt ((run cstar).psi0 (k + 1)) (flatControl sv)
        ((run cstar).childC k ((run cstar).ofSlow k sv)) = 1 →
      HasDerivWithinAt (fun s ↦
        overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s))) σv
        (Iic sv) sv →
      ∀ s ∈ Icc sv (sv + cstar.D),
        ReducedSystem.flatBeta ((run cstar).psi0 (k + 1)) σv cstar.D (s - sv)
        ((run cstar).childC k ((run cstar).ofSlow k s)) ≤ 1.35)
    (hwin : ∀ u ∈ Icc (T.t k) ((run cstar).manStart (k + 1)),
      0 < (run cstar).xiN (k + 1) u 0 ∧
      0 < (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ∧
      (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ≤ 1.32 ∧
      (u ≤ T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) →
        (-(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
          (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1))) ≤ 3 / 2 ∧
        |(run cstar).xiN (k + 1) u 0| ≤ 3 / 2) ∧
      (run cstar).whatD (k + 1) u ≤
        (0.32 / (run cstar).psi0 (k + 1)) * (run cstar).growth (k + 1) u ∧
      (T.t k + 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) ≤ u →
        0.619 * (run cstar).growth (k + 1) u ≤ (run cstar).whatD (k + 1) u)) :
    ∃ tv : ℝ, T.t k < tv ∧ tv < (run cstar).t (k + 1) ∧
      ∀ R : RecipeKin κ ((run cstar).P (k + 1)).M ((run cstar).bg (k + 1) ((run cstar).t (k + 1))),
        (run cstar).IsKinOn (k + 1) ((run cstar).t (k + 1)) R →
          Layer.Hab R ((run cstar).psi0 (k + 1)) ((1e4 / (run cstar).psi0 (k + 1)) ^ 2) tv
            ((run cstar).t (k + 1)) ((run cstar).t (k + 1)) ∧
          Layer.HabSel R tv ((run cstar).t (k + 1)) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨tv, htk, htD, hmstv, hbtv, hbpos, hburn, hconta, hcontb, hglob, hsup, hinf, hh1'⟩ :=
    hab_aux_window Cg Cε T k hk hS βnext run hrun hdr cstar hW hcond hwin hA4 hsig hwfc hkhat
      hpark hDstar hDsmall
  obtain ⟨hb_le, hsize, hdur, hmono, hwpos, hparks⟩ :=
    hab_aux_landing Cg Cε T k hk hκ βnext run hrun hdr cstar hcond tv ⟨hmstv, htD⟩ hbtv hbpos hvert
      hDstar hpark hA4 hsig hkhat hβex
      (fun u hu ↦ (hglob u hu).2.2) hconta
  obtain ⟨hψ800, _, _, _, hbox, -⟩ := hdr cstar
  have hψ0 : 0 < (run cstar).psi0 (k + 1) := hbox.1.ψ₀_pos
  have hψ01 : (run cstar).psi0 (k + 1) ≤ 0.01 := hψ800.trans (by norm_num)
  refine ⟨tv, htk, htD, fun R hK ↦ ?_⟩
  have htIn : (run cstar).tIn (k + 1) = T.t k := by
    change (run cstar).t (k + 1 - 1) = T.t k
    simpa using ((hrun cstar).agrees.times k le_rfl).1
  obtain ⟨hBtIn, hBτ, hσ, hreads⟩ :=
    hab_aux_reads (run cstar) k ((run cstar).t (k + 1)) R hK
        (by rw [htIn]; exact htk.le.trans htD.le)
  have hIcc : ∀ u, u ∈ Icc (T.t k) ((run cstar).t (k + 1)) →
      u ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)) := fun u hu ↦ by
    rw [htIn]; exact hu
  have ha : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), R.a u =
      -(inner ℝ (perp ((run cstar).xiN (k + 1) u)) ((run cstar).Glt (k + 1) u)) /
        (‖(run cstar).xiN (k + 1) u‖ ^ 2 * (run cstar).Aflat4 (k + 1)) :=
    fun u hu ↦ (hreads u (hIcc u hu)).1
  have hb : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), R.b u = (run cstar).xiN (k + 1) u 0 :=
    fun u hu ↦ (hreads u (hIcc u hu)).2.1
  have hg : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), R.growth u = (run cstar).growth (k + 1) u :=
    fun u hu ↦ (hreads u (hIcc u hu)).2.2.1
  have hw : ∀ u ∈ Icc (T.t k) ((run cstar).t (k + 1)), R.whatD u = (run cstar).whatD (k + 1) u :=
    fun u hu ↦ (hreads u (hIcc u hu)).2.2.2
  have hσpos : 0 < ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).sigma κ := by
    rw [hσ]; exact Real.sqrt_pos.2 (mul_pos hκ hA4)
  have hρ : (1e4 / (run cstar).psi0 (k + 1)) ^ 2 =
      ((1e4 / (run cstar).psi0 (k + 1)) ^ (2 : ℝ)) := by norm_cast
  have hbase : 1e6 ≤ 1e4 / (run cstar).psi0 (k + 1) := by
    rw [le_div_iff₀ hψ0]; nlinarith
  have hρge : 42 ≤ (1e4 / (run cstar).psi0 (k + 1)) ^ 2 := by nlinarith
  have hρhalf : ((1e4 / (run cstar).psi0 (k + 1)) ^ 2) ^ (-(1 / 2 : ℝ)) =
      (run cstar).psi0 (k + 1) / 1e4 := by
    have hpos : 0 < 1e4 / (run cstar).psi0 (k + 1) := by positivity
    rw [hρ, ← Real.rpow_mul hpos.le]; norm_num
    rw [Real.rpow_neg_one, inv_div]
  have hsmall : 36 * ((1e4 / (run cstar).psi0 (k + 1)) ^ 2) ^ (-(1 / 2 : ℝ)) /
      (run cstar).psi0 (k + 1) +
      0.018 * (run cstar).psi0 (k + 1) ≤ Real.log 2 / 2 := by
    rw [hρhalf, show 36 * ((run cstar).psi0 (k + 1) / 1e4) / (run cstar).psi0 (k + 1) =
        36 / 1e4 by field_simp]
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hI0 : ∀ f : ℝ → ℝ, ∫ t in ((run cstar).t (k + 1))..((run cstar).t (k + 1)), f t = 0 :=
    fun f ↦ intervalIntegral.integral_same
  have hEq : ∀ u, u ∈ Icc (((run cstar).bg (k + 1) ((run cstar).t (k + 1))).tIn)
      (((run cstar).bg (k + 1) ((run cstar).t (k + 1))).τ) →
      u ∈ Icc (T.t k) ((run cstar).t (k + 1)) := by
    intro u hu; rw [hBtIn, htIn, hBτ] at hu; exact hu
  refine ⟨⟨?_, ?_, ⟨hψ0, hψ01⟩, hσpos, hρge, hsmall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hBtIn, htIn, hBτ]; exact ⟨htk, htD, le_rfl, le_rfl⟩
  · rw [hBtIn, htIn, hσ]; exact hburn
  · rw [hBtIn, htIn, hBτ]
    exact ⟨hconta.congr fun u hu ↦ ha u hu, hcontb.congr fun u hu ↦ hb u hu⟩
  · intro u hu; rw [ha u (hEq u hu)]; exact (hglob u (hEq u hu)).1
  · intro u hu; rw [ha u (hEq u hu)]; exact (hglob u (hEq u hu)).2.1
  · intro u hu; rw [hg u (hEq u hu)]; exact (hglob u (hEq u hu)).2.2
  · intro u hu; rw [hBtIn, htIn] at hu; rw [ha u ⟨hu.1, hu.2.trans htD.le⟩]
    exact (hglob u ⟨hu.1, hu.2.trans htD.le⟩).1
  · refine ⟨fun u hu ↦ ?_, ?_⟩
    · rw [hBtIn, htIn] at hu; rw [hb u ⟨hu.1, hu.2.le.trans htD.le⟩]; exact hbpos u hu
    · rw [hb tv ⟨htk.le, htD.le⟩]; exact hbtv
  · intro u hu; rw [hBtIn, htIn] at hu
    rw [hw u ⟨hu.1, hu.2.trans htD.le⟩, hg u ⟨hu.1, hu.2.trans htD.le⟩]; exact hsup u hu
  · intro u hu; rw [hBtIn, htIn, hσ] at hu
    have hu' : u ∈ Icc (T.t k) ((run cstar).t (k + 1)) :=
      ⟨by linarith [hu.1, show 0 ≤ 2 / Real.sqrt (κ * (run cstar).Aflat4 (k + 1)) by positivity],
          hu.2.trans htD.le⟩
    rw [hw u hu', hg u hu']; exact hinf u hu
  · intro u hu; rw [hBtIn, htIn, hσ] at hu
    have hu' : u ∈ Icc (T.t k) ((run cstar).t (k + 1)) := ⟨hu.1, hu.2.trans (hburn.trans htD.le)⟩
    rw [ha u hu', hb u hu']; exact hh1' u hu
  · intro u hu; rw [hb u ⟨htk.le.trans hu.1, hu.2⟩]; exact hb_le u hu
  · intro u hu; rw [ha u ⟨htk.le.trans hu.1, hu.2⟩, hb u ⟨htk.le.trans hu.1, hu.2⟩];
        exact hsize u hu
  · rw [hσ]; exact hdur
  · intro u hu
    have hu' : u = (run cstar).t (k + 1) := le_antisymm hu.2 hu.1
    rw [hu', hb _ ⟨htk.le.trans htD.le, le_rfl⟩]; exact hvert
  · rw [hI0, mul_zero]; positivity
  · rw [hBτ, hI0, mul_zero]; positivity
  · rw [hBτ, hI0, mul_zero]; positivity
  · rw [hBτ, hI0, mul_zero]; positivity
  · rw [hBτ, hI0, mul_zero]; positivity
  · exact hmono.congr fun u hu ↦ (hg u ⟨htk.le.trans hu.1, hu.2⟩).symm
  · intro u hu; rw [hw u ⟨htk.le.trans hu.1, hu.2.le⟩]; exact hwpos u hu
  · rw [hw _ ⟨htk.le.trans htD.le, le_rfl⟩]; exact hparks

end Tower
end BoussinesqBlowup
