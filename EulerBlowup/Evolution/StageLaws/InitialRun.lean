/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Evolution.StageLaws.Laws
import CAS.CEGA

/-!
# The initial partial run of a stage

We prove `initial_partialRun`, the partial run on the first step of a stage, with the facts it
needs: the centre weights are admissible (`cwt_centreWeightOK`) and the crossing time is unique
(`crossed_unique`). We also define `RingRepack`, `RunsAgreeUpTo` and `PhaseConsistent`, which the
repacking of a step uses.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC bound_lipschitz_mul)

/-- The centre weights `cwt` of a ring tower are admissible weights in the sense of
`CentreWeightOK`. -/
theorem cwt_centreWeightOK {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : Tower.TowerData g κc Pr) :
    CentreWeightOK (Tower.TowerData.cwt T') := by
  classical
  refine ⟨fun i t ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hi : i = 0
    · simp [Tower.TowerData.cwt, hi]
    · simp only [Tower.TowerData.cwt, hi, ite_false]
      exact T'.chiK_mem_Icc (i - 1) t
  · by_cases hi : i = 0
    · have : Tower.TowerData.cwt T' i = fun _ ↦ (1 : ℝ) := by
        funext t; simp [Tower.TowerData.cwt, hi]
      rw [this]; exact contDiff_const
    · have : Tower.TowerData.cwt T' i = fun t ↦ T'.chiK (i - 1) t := by
        funext t; simp [Tower.TowerData.cwt, hi]
      rw [this]; exact T'.chiK_contDiff (i - 1)
  · by_cases hi : i = 0
    · have : Tower.TowerData.cwt T' i = fun _ ↦ (1 : ℝ) := by
        funext t; simp [Tower.TowerData.cwt, hi]
      rw [this]
      refine ⟨1, zero_le_one, fun t ↦ ?_⟩
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; simp
      · rw [iteratedDeriv_const]
        simp [Nat.pos_iff_ne_zero.1 hj]
    · have : Tower.TowerData.cwt T' i = fun t ↦ T'.chiK (i - 1) t := by
        funext t; simp [Tower.TowerData.cwt, hi]
      rw [this]
      obtain ⟨C, hC0, hC⟩ := Tower.TowerData.chiK_iteratedDeriv_le (g := g) (κc := κc) (Pr := Pr) j
      exact ⟨C * |4 * T'.pl.varpiS (i - 1)| ^ j, by positivity, fun t ↦ hC T' (i - 1) t⟩

variable {g : RingGeom} (F : Frame g)

/-- `|(1 + flatHump σv D u) flatStep (u / u0)| ≤ 1 + S Dhi` for `|σv| ≤ S` and `0 < D ≤ Dhi`. -/
theorem dPsiC_box_bound_aux_P (S Dhi σv D u : ℝ) (hσ : |σv| ≤ S) (hD0 : 0 < D) (hD : D ≤ Dhi) :
    |(1 + flatHump σv D u) * flatStep (u / u0)| ≤ 1 + S * Dhi := by
  have hS : 0 ≤ S := (abs_nonneg _).trans hσ
  have hDhi : 0 ≤ Dhi := hD0.le.trans hD
  have hH := flatRealizedControl_smooth_step_aux (u / u0)
  have hu0 : 0 < u0 := by unfold u0; norm_num
  rcases le_or_gt u 0 with hu | hu
  · rw [flatStep_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hu hu0.le)];
        simp only [mul_zero, abs_zero, ge_iff_le]; positivity
  rcases le_or_gt D u with huD | huD
  · have h1 : flatStep ((u - D + u0) / u0) = 1 :=
      flatStep_of_one_le _ (by rw [le_div_iff₀ hu0]; linarith)
    unfold flatHump; rw [h1]; simp only [sub_self, mul_zero, add_zero, one_mul, ge_iff_le]
    rw [abs_of_nonneg hH.1]; nlinarith [hH.2]
  · have hH2 := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
    have hb : |bProfile σv D u| ≤ S * Dhi := by
      unfold bProfile
      have h1 : 0 ≤ 1 - u / D := by rw [sub_nonneg, div_le_one hD0]; exact huD.le
      have h2 : 1 - u / D ≤ 1 := by have := div_nonneg hu.le hD0.le; linarith
      rw [abs_mul, abs_mul, abs_of_nonneg hu.le, abs_of_nonneg (sq_nonneg (1 - u / D))]
      calc |σv| * u * (1 - u / D) ^ 2 ≤ S * Dhi * 1 := by
            apply mul_le_mul (mul_le_mul hσ (huD.le.trans hD) hu.le hS) _ (sq_nonneg _)
                (by positivity)
            nlinarith
        _ = S * Dhi := mul_one _
    have hh : |flatHump σv D u| ≤ S * Dhi := by
      unfold flatHump
      rw [abs_mul]
      calc |bProfile σv D u| * |1 - flatStep ((u - D + u0) / u0)| ≤ S * Dhi * 1 :=
            mul_le_mul hb (by rw [abs_le]; constructor <;> linarith [hH2.1, hH2.2]) (abs_nonneg _)
              (by positivity)
        _ = S * Dhi := mul_one _
    rw [abs_mul, abs_of_nonneg hH.1]
    calc |1 + flatHump σv D u| * flatStep (u / u0) ≤ (1 + S * Dhi) * 1 :=
          mul_le_mul ((abs_add_le _ _).trans (by rw [abs_one]; linarith)) hH.2 hH.1 (by positivity)
      _ = 1 + S * Dhi := mul_one _

/-- The phase data of stage `k` read off a tower: `psi0`, `varpiS`, the manoeuvre start, the
crossing time of the slow time `sv`, the crossing slope, the over-tilt length and the clamp
floors. -/
@[expose]
def phaseDataOf {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (sv σv D Cfloor Chi levFloor : ℝ) : PhaseData :=
  ⟨T'.pl.psi0 (k + 1), T'.pl.varpiS k, T'.pl.manStart (k + 1), T'.pl.ofSlow k sv, σv, D,
    Cfloor, Chi, levFloor⟩

/-- How the repacked tower `T''` relates to the old run `T'` and the solution `f`: it keeps the old
centre, stirrer and nodes up to `t₀`, reads its centre and nodes off `f` on `[0, τ]`, and its
stirrer off the tower system after `t₀`. -/
@[expose] def RingRepack {g : RingGeom} {κc : ℝ} {Pr : Profiles} (F : Frame g)
    (T' T'' : Tower.TowerData g κc Pr) (f : ℝ → E F)
    (υ : ℝ → ℝ) (t₀ τ : ℝ) : Prop :=
  T''.GamBar = T'.GamBar ∧
  (∀ t, t ≤ t₀ → T''.xc t = T'.xc t ∧ T''.vSt t = T'.vSt t ∧ T''.omSt t = T'.omSt t ∧
    ∀ j, T''.node j t = T'.node j t) ∧
  (∀ t ∈ Icc 0 τ, T''.xc t = xcOf F f t ∧ ∀ j : Fin (F.k + 2), F.tIn j.val ≤ t →
    T''.node j.val t = nodeOf F f j t) ∧
  (∀ t ∈ Icc t₀ τ, ∀ y, T''.vSt t y = vStAt F f υ t y ∧ T''.omSt t y = omStAt F f υ t y)

/-- Two ring towers agree up to time `τ` at stage `k`: the planar runs agree, the base swirl is the
same, and the centre, stirrer and born nodes coincide up to `τ`. -/
@[expose]
def RunsAgreeUpTo {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T'' T' : Tower.TowerData g κc Pr) (k : ℕ)
    (τ : ℝ) : Prop :=
  Tower.RunsAgreeUpTo T''.pl T'.pl k τ ∧ T''.GamBar = T'.GamBar ∧
  ∀ t, t ≤ τ → T''.xc t = T'.xc t ∧ T''.vSt t = T'.vSt t ∧ T''.omSt t = T'.omSt t ∧
    ∀ j, j ≤ k + 1 → T''.pl.tIn j ≤ t → T''.node j t = T'.node j t

/-- A run crosses at most once: two crossing slow times are equal. -/
theorem crossed_unique {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T'' : Tower.TowerData g κc Pr) (k : ℕ)
    {sv sv' : ℝ} (h : Crossed T'' k sv)
    (h' : Crossed T'' k sv') : sv = sv' := by
  rcases lt_trichotomy sv sv' with hlt | heq | hgt
  · exact absurd h.2.2 (ne_of_lt (h'.2.1 sv ⟨h.1.le, hlt⟩))
  · exact heq
  · exact absurd h'.2.2 (ne_of_lt (h.2.1 sv' ⟨h'.1.le, hgt⟩))

/-- The phase data `pd` are consistent with the run at time `t₀`: they read the run's `psi0`,
`varpi`, manoeuvre start and crossing once these have happened, and put them after `t₀ + η`
otherwise. -/
structure PhaseConsistent {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : Tower.TowerData g κc Pr)
    (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (t₀ η : ℝ) (B : PhaseBox) (pd : PhaseData) : Prop where
  /-- Once the manoeuvre has begun, `pd.psi0` is the run's `psi0`. -/
  psi0 : T'.pl.manStart (k + 1) ≤ t₀ → pd.psi0 = T'.pl.psi0 (k + 1)
  /-- Once the manoeuvre has begun, `pd.varpi` is the run's `varpiS`. -/
  varpi : T'.pl.manStart (k + 1) ≤ t₀ → pd.varpi = T'.pl.varpiS k
  /-- The over-tilt length is the member's. -/
  D : pd.D = c.D
  /-- The clamp floors are those of the phase box. -/
  clamps : pd.Cfloor = B.Cfloor ∧ pd.Chi = B.Chi ∧ pd.levFloor = B.levFloor
  /-- Once the manoeuvre has begun, its start time is the run's. -/
  man_begun : T'.pl.manStart (k + 1) ≤ t₀ → pd.manStart = T'.pl.manStart (k + 1)
  /-- If the manoeuvre has not begun, it starts after `t₀ + η`. -/
  man_future : t₀ < T'.pl.manStart (k + 1) → t₀ + η ≤ pd.manStart
  /-- If the run has crossed by `t₀`, `pd` records the crossing time and slope. -/
  crossed : ∀ sv σv : ℝ, Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₀ →
    HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
      σv (Iic sv) sv →
    pd.tCross = T'.pl.ofSlow k sv ∧ pd.sigv = σv
  /-- If the run has not crossed by `t₀`, the crossing in `pd` comes after `t₀ + η`. -/
  uncrossed : (∀ sv : ℝ, Crossed T' k sv → t₀ < T'.pl.ofSlow k sv) → t₀ + η ≤ pd.tCross

/-- The phase data of a partial run are consistent, and at `t₀` the run is in exactly one phase:
before the manoeuvre, in the open loop below the over-tilt threshold, in the over-tilt, or in the
hold. -/
theorem local_step_aux_phase {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η : ℝ) (hη : 0 < η)
    (ht₀ : T.pl.t k ≤ t₀)
    (hroom : t₀ + η < Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hSF : StepFacts Kop χ₀ hχ T T' b k pn c t₀ Γ) :
    ∃ pd : PhaseData, pd.InBox Γ.box ∧ 1 ≤ svOf pd ∧
    PhaseConsistent T' k c t₀ η Γ.box pd ∧ 0 < pd.varpi ∧
      0 < pd.psi0 ∧ pd.psi0 < Real.pi / 2 ∧ pd.manStart ≤ pd.tCross ∧
      (pd.tCross ≤ t₀ → ∃ sv : ℝ, Crossed T' k sv ∧ pd.tCross = T'.pl.ofSlow k sv ∧ svOf pd = sv) ∧
      ((t₀ + η < pd.manStart ∧ t₀ < T'.pl.manStart (k + 1) ∧
          T'.pl.childC k t₀ < Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∨
        (pd.manStart ≤ t₀ ∧ t₀ + η < pd.tCross ∧ T'.pl.manStart (k + 1) ≤ t₀ ∧
          overTilt pd.psi0 (flatControl (slowOf pd t₀)) (T'.pl.childC k t₀) < 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ < pd.tCross + pd.D / pd.varpi) ∨
        (pd.tCross + pd.D / pd.varpi ≤ t₀)) := by
  have hOK := hSF.boxOK
  have hk : 1 ≤ k := hSF.hk
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k := hSF.tmono
  have hstpos : 0 < (T'.pl.P (k + 1)).steer := hSF.steer_pos
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set B := Γ.box
  set ms := T'.pl.manStart (k + 1) with hms_def
  have hψrun : 0 < T'.pl.psi0 (k + 1) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0
    exact mul_pos hstpos (Real.rpow_pos_of_pos (T'.pl.P (k + 1)).aPrev_pos _)
  have hϖnn : 0 ≤ T'.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψrun.le (Real.sqrt_nonneg _)
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.pl.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖnn; rw [hms_def]; linarith
  obtain ⟨hψlo, hψhi⟩ := hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ _ (mem_closedBall_self hSF.r_pos.le)
  set ψsw := (T'.pl.P (k + 1)).steer *
    (κc * AgradOf (frameOf T b k pn B.Tera) (historyOf T T' b k pn B.Tera t₀)) ^ (-(1 / 3 : ℝ))
  have hvlo : 0 < B.varpiLo := hOK.varpi
  have hivlo : 0 < 1 / B.varpiLo := one_div_pos.mpr hvlo
  by_cases hW : t₀ < ms
  · refine ⟨⟨ψsw, B.varpiLo, B.Tera, B.Tera + 1 / B.varpiLo, B.sigLo, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hvlo, lt_of_lt_of_le hOK.psi hψlo, by linarith [hOK.psiHi],
        by change B.Tera ≤ B.Tera + 1 / B.varpiLo; linarith,
      fun h ↦ absurd h (by change ¬ (B.Tera + 1 / B.varpiLo ≤ t₀); push Not; linarith),
        Or.inl ⟨hroom, hW, ?_⟩⟩
    · exact ⟨⟨hψlo, hψhi⟩, ⟨le_rfl, hOK.varpiLoHi⟩, ⟨hOK.T, le_rfl⟩, ⟨by linarith [hOK.T], hOK.Tx⟩,
          ⟨le_rfl, hOK.sig⟩,
        hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ B.varpiLo * (B.Tera + 1 / B.varpiLo - B.Tera)
      rw [show B.Tera + 1 / B.varpiLo - B.Tera = 1 / B.varpiLo by ring, mul_one_div_cancel hvlo.ne']
    · refine ⟨fun h ↦ absurd h (not_le.mpr hW), fun h ↦ absurd h (not_le.mpr hW), rfl,
          ⟨rfl, rfl, rfl⟩,
        fun h ↦ absurd h (not_le.mpr hW), fun _ ↦ hroom.le, fun sv σv hcr hle _ ↦ ?_, fun _ ↦ ?_⟩
      · exact absurd (hle.trans_lt hW) (not_lt.mpr (hofSlow_ge sv hcr.1.le))
      · change t₀ + η ≤ B.Tera + 1 / B.varpiLo; linarith
    · exact hrun.2.2.2.2.2.2.2.2.2.1 hk t₀ ⟨ht₀, le_rfl⟩ hW
  push Not at hW
  obtain ⟨hψb1, hψb2⟩ := hSF.psi0 hW
  obtain ⟨hϖb1, hϖb2⟩ := hSF.varpi hW
  have hms0 : 0 ≤ ms := hSF.manStart hW
  have hϖ : 0 < T'.pl.varpiS k := lt_of_lt_of_le hvlo hϖb1
  have hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [hOK.psiHi]
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
        s / T'.pl.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.pl.ofSlow k (T'.pl.slow k u) = u := by grind
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.pl.ofSlow k s ≤ T'.pl.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hlev : ∀ t' ∈ Icc (T.pl.t k) t₀,
      inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0 := by
    intro t' ht'
    have h := hSF.level t' ht' _ (mem_closedBall_self hSF.r_pos.le)
    have hr :=
      historyOf_reads T T' b k pn B.Tera t' (by unfold Tower.TowerData.tIn; simpa using ht'.1)
      (by unfold Tower.TowerData.tIn; exact hmono.trans ht'.1)
    rw [hr.2.2.1] at h
    exact (hOK.lev.trans h).ne'
  have hdich := cross_dichotomy Kop hK χ₀ hχ ηc T T' b k hk pn c t₀ hrun hmono hψrun hψ' hϖ t₀
      ⟨hW, le_rfl⟩ hlev
  have hTxb : B.Tera + 1 / T'.pl.varpiS k ≤ B.TcrossHi := by
    have : 1 / T'.pl.varpiS k ≤ 1 / B.varpiLo := one_div_le_one_div_of_le hvlo hϖb1
    linarith [hOK.Tx]
  by_cases hX : ∃ sv, Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t₀
  · obtain ⟨sv, hcr, hsvle⟩ := hX
    have hcoast : 1 ≤ sv := hSF.svCoast sv hcr hsvle
    obtain ⟨ψref, pe, C, SD, _, _, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hW
    have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
        (∀ s ∈ Ico 0 sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s) < 1) ∧
        overTilt (T'.pl.psi0 (k + 1)) (flatControl sv') (C sv') = 1 ∧
        HasDerivWithinAt (fun s ↦ overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s)) σv
          (Iic sv') sv' ∧
        (∀ s, 0 ≤ s → pe s = T'.pl.psi0 (k + 1) * flatRealizedControl
          (T'.pl.psi0 (k + 1)) σv c.D sv' C s) ∧
        SD = sv' + c.D := hexc
    obtain ⟨sv', σv, hsv'0, hb', h1', hd', -, -⟩ := hexc'
    have hCC : ∀ s, 0 ≤ s → T'.pl.ofSlow k s ≤ t₀ → C s = T'.pl.childC k (T'.pl.ofSlow k s) := by
      grind
    have hsv_eq : sv' = sv := by
      rcases lt_trichotomy sv' sv with h | h | h
      · have a := hcr.2.1 sv' ⟨hsv'0.le, h⟩
        rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvle)] at a
        linarith [h1']
      · exact h
      · have a := hb' sv ⟨hcr.1.le, h⟩
        rw [hCC sv hcr.1.le hsvle] at a
        linarith [hcr.2.2]
    subst hsv_eq
    have hslope : HasDerivWithinAt (fun s ↦
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
        σv (Iic sv') sv' := by
      refine hd'.congr_of_eventuallyEq ?_ (by rw [← hCC sv' hsv'0.le hsvle])
      have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
      filter_upwards [hmem] with s hs
      rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvle)]
    obtain ⟨hσ1, hσ2⟩ := hSF.slope sv' σv hcr hsvle hslope
    have hsvOf : T'.pl.varpiS k * (T'.pl.ofSlow k sv' - ms) = sv' := by grind
    refine ⟨⟨T'.pl.psi0 (k + 1), T'.pl.varpiS k, ms, T'.pl.ofSlow k sv', σv, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', hofSlow_ge sv' hsv'0.le, fun _ ↦ ⟨sv', hcr, rfl, hsvOf⟩, ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩,
        ⟨hms0.trans (hofSlow_ge sv' hsv'0.le), by linarith [hOK.Tx]⟩, ⟨hσ1, hσ2⟩,
          hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.pl.varpiS k * (T'.pl.ofSlow k sv' - ms); rw [hsvOf]; exact hcoast
    · refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv₂ σv₂ hcr₂ hle₂ hder₂ ↦ ?_, fun h ↦ absurd (h sv' hcr) (not_lt.mpr hsvle)⟩
      have hsv₂ : sv' = sv₂ := crossed_unique T' k hcr hcr₂
      subst hsv₂
      exact ⟨rfl, (uniqueDiffOn_Iic sv' sv' self_mem_Iic).eq_deriv _ hslope hder₂⟩
    · by_cases hV : t₀ < T'.pl.ofSlow k sv' + c.D / T'.pl.varpiS k
      · exact Or.inr (Or.inr (Or.inl ⟨hsvle, hV⟩))
      · exact Or.inr (Or.inr (Or.inr (not_lt.mp hV)))
  · push Not at hX
    have hivpos : 0 < 1 / T'.pl.varpiS k := one_div_pos.mpr hϖ
    have hβ : overTilt (T'.pl.psi0 (k + 1)) (flatControl (T'.pl.varpiS k * (t₀ - ms)))
        (T'.pl.childC k t₀) < 1 := by
      rcases hdich with hno | ⟨sv, hcr, hle⟩
      · have h :=
          hno (T'.pl.slow k t₀) ⟨by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith), le_rfl⟩
        rw [hos, hslow_eq] at h
        exact h
      · exact absurd hle (not_le.mpr (hX sv hcr))
    refine ⟨⟨T'.pl.psi0 (k + 1), T'.pl.varpiS k, ms, B.Tera + 1 / T'.pl.varpiS k, B.sigLo, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', by change ms ≤ B.Tera + 1 / T'.pl.varpiS k; linarith,
      fun h ↦ absurd h (by change ¬ (B.Tera + 1 / T'.pl.varpiS k ≤ t₀); push Not; linarith), ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩, ⟨by linarith [hOK.T], hTxb⟩,
          ⟨le_rfl, hOK.sig⟩,
        hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.pl.varpiS k * (B.Tera + 1 / T'.pl.varpiS k - ms)
      have e : T'.pl.varpiS k * (B.Tera + 1 / T'.pl.varpiS k - ms) =
          T'.pl.varpiS k * (B.Tera - ms) + 1 := by
        cas
      rw [e]
      have : 0 ≤ T'.pl.varpiS k * (B.Tera - ms) := mul_nonneg hϖ.le (by linarith)
      linarith
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv σv hcr hle _ ↦ absurd hle (not_le.mpr (hX sv hcr)),
        fun _ ↦ by change t₀ + η ≤ B.Tera + 1 / T'.pl.varpiS k; linarith⟩
    · refine Or.inr (Or.inl ⟨hW, by change t₀ + η < B.Tera + 1 / T'.pl.varpiS k; linarith, hW, ?_⟩)
      change overTilt (T'.pl.psi0 (k + 1)) (flatControl (T'.pl.varpiS k * (t₀ - ms)))
          (T'.pl.childC k t₀) < 1
      exact hβ

/-- The tower field with the steering law `lawU` is a Volterra field on the region of the frame,
with constants `L` and `M` from the step facts. -/
theorem local_step_aux_field {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (Γ : StepConsts k) (hF : FrameOK (frameOf T b k pn Γ.box.Tera) κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀)
    (hbox : Γ.box.Valid)
    (hR : 0 ≤ Γ.R) (hc : 0 < Γ.c) (hRJ : 0 ≤ Γ.RJ) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ (cw : ℕ → ℝ → ℝ), CentreWeightOK cw →
    ∀ pd : PhaseData, pd.InBox Γ.box → 1 ≤ svOf pd →
      ∀ (t₀ T₁ : ℝ) (h : ℝ → E (frameOf T b k pn Γ.box.Tera)) (υh : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T₁ →
      T₁ ≤ Γ.box.Tera →
        ContinuousOn h (Icc 0 t₀) →
        (∀ s ∈ Icc 0 t₀, h s ∈ (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)) →
        HistOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) h υh t₀ Γ.R →
        υh t₀ = rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) h υh t₀ →
        Kit.IsVolterraField (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) cw t₀ υh)
          0 t₀ T₁ h (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) L M := by
  obtain ⟨Lφ, Mφ, -, -, hU⟩ :=
    lawU_reg (frameOf T b k pn Γ.box.Tera) Γ.box hbox Γ.R Γ.γ Γ.c Γ.r₀ hR hc hRJ
  obtain ⟨L, M, RJ', hL, hM, -, hfield⟩ :=
    tower_field (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) hK Γ.box.Tera Γ.R
      Γ.γ Γ.c Γ.r₀ hF Lφ Mφ
  refine ⟨L, M, hL, hM, fun cw hcw pd hpd hsv t₀ T₁ h υh h0 h1 h2 hcont hmem hhist hυ ↦ ?_⟩
  exact (hfield (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (hU pd hpd hsv) cw hcw t₀ T₁ h υh h0 h1
      h2 hcont hmem hhist hυ).1

/-- The tower system has an admissible solution on `[t₀, t₀ + η]` that stays in the ball of radius
`r` around the state at `t₀`. -/
theorem local_step_aux_solve {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η L M : ℝ) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (hη : 0 < η)
    (hηM : M * η ≤ Γ.r) (hηL : L * η < 1) (ht₀ : T.pl.t k ≤ t₀)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (pd : PhaseData)
    (hVF : Kit.IsVolterraField (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T')) 0 t₀
      (t₀ + η) (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) L M) :
    ∃ f : ℝ → E (frameOf T b k pn Γ.box.Tera),
      Kit.VolterraAdm 0 t₀ (t₀ + η) (historyOf T T' b k pn Γ.box.Tera)
        (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f ∧
      (∀ t ∈ Icc t₀ (t₀ + η), f t ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r) ∧
      ∀ t ∈ Icc t₀ (t₀ + η), HasDerivWithinAt f
        (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀
            (rateHist T') t f)
        (Icc t₀ (t₀ + η)) t := by
  set F := frameOf T b k pn Γ.box.Tera
  set h := historyOf T T' b k pn Γ.box.Tera
  set S : Set (E F) := closedBall (h t₀) Γ.r
  have h0 : 0 ≤ t₀ := hSF.tk_nonneg.trans ht₀
  have hsub : S ⊆ Region F Γ.R Γ.γ Γ.c Γ.r₀ := hSF.mem t₀ ⟨h0, le_rfl⟩
  have hT : t₀ ≤ t₀ + η := by linarith
  have hR2 : CompleteSpace R2 := inferInstance
  have hCLM : CompleteSpace (R2 →L[ℝ] R2) := inferInstance
  have hLay : ∀ i : Fin (F.k + 1),
      CompleteSpace (Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) :=
        fun i ↦ inferInstance
  have hPi : CompleteSpace ((i : Fin (F.k + 1)) →
      Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2)) := inferInstance
  have hNod : CompleteSpace (Fin (F.k + 2) → R2) := inferInstance
  have : CompleteSpace (E F) :=
    show CompleteSpace (ℝ × ℝ × ℝ × R2 × (Fin (F.k + 2) → R2) × ((i : Fin (F.k + 1)) →
      Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))) from inferInstance
  have hVFS : Kit.IsVolterraField
      (G F Kop Pr κc (recipeOps g Pr κc χ₀ hχ) (lawU F pd Γ.RJ)
        (Tower.TowerData.cwt T') t₀ (rateHist T'))
      0 t₀ (t₀ + η) h S L M := hVF.mono hsub le_rfl le_rfl
  have hMT : M * (t₀ + η - t₀) ≤ Γ.r := by rw [add_sub_cancel_left]; exact hηM
  have hLT : L * (t₀ + η - t₀) < 1 := by rw [add_sub_cancel_left]; exact hηL
  obtain ⟨f, hadm, hode⟩ := Kit.volterra_exists_local h0 hT hSF.cont hSF.r_pos.le hL hM hVFS hMT hLT
  exact ⟨f, hadm.mono le_rfl hsub, hadm.mem, hode⟩

/-- At the start of a stage the new layer has the constant node recipe: frozen phase datum, identity
propagators, and dressing coefficients equal to their base values. -/
private theorem initial_partialRun_aux_singleton {g : RingGeom} (κc : ℝ) (hκ : κc ≠ 0) (M : ℕ)
    (B : Layer.NodeBackground g)
    (hB : B.τ = B.tIn) :
    ∃ R : Layer.NodeRecipeKin κc M B, (∀ t, R.Xt t = Layer.phaseDatum B.toBackground M) ∧
      (∀ t s, R.Phi t s = ContinuousLinearMap.id ℝ R2) ∧
      (∀ t s, R.Rhat t s = ContinuousLinearMap.id ℝ R2) ∧
      (∀ t, R.a t = R.a0 t ∧ κc * R.b t = B.kappaC t * R.b0 t) := by
  have hsub : (Icc B.tIn B.τ).Subsingleton := by
    rw [hB, Icc_self]; exact subsingleton_singleton
  refine ⟨⟨fun _ ↦ Layer.phaseDatum B.toBackground M, fun _ _ ↦ ContinuousLinearMap.id ℝ R2,
    fun t ↦ Layer.aCoef B.toBackground (fun _ ↦ Layer.phaseDatum B.toBackground M) t,
    fun t ↦ B.kappaC t / κc * Layer.bCoef (fun _ ↦ Layer.phaseDatum B.toBackground M) t,
    fun _ _ ↦ ContinuousLinearMap.id ℝ R2, ⟨fun t _ ↦ ?_, rfl⟩, ⟨fun _ _ ↦ rfl, fun s _ t _ ↦ ?_⟩,
    ⟨fun _ _ ↦ rfl, fun s _ t _ ↦ ?_⟩⟩, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦
      rfl, fun t ↦ ⟨rfl, ?_⟩⟩
  · exact BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t
  · exact BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t
  · exact BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t
  · change κc * (B.kappaC t / κc * Layer.bCoef (fun _ ↦ Layer.phaseDatum B.toBackground M) t) =
      B.kappaC t * Layer.bCoef (fun _ ↦ Layer.phaseDatum B.toBackground M) t
    field_simp

/-- The conjugated amplitude propagator is the identity at the entry time. -/
theorem initial_partialRun_aux_Rtil {g : RingGeom} {κc : ℝ} {M : ℕ} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κc M B)
    (hR : R.Rhat B.tIn B.tIn = ContinuousLinearMap.id ℝ R2) : R.Rtil B.tIn B.tIn =
      ContinuousLinearMap.id ℝ R2 := by
  have h0 : B.imu B.tIn = 0 := by
    unfold Layer.NodeBackground.imu; exact intervalIntegral.integral_same
  unfold Layer.NodeRecipeKin.Rtil
  rw [hR, h0, neg_zero, Real.exp_zero, one_smul]
  ext v i
  fin_cases i <;> simp [e]

/-- A velocity law with the interface sends the zero source to zero. -/
private theorem initial_partialRun_aux_K0 {r₀ : ℝ} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ Kop) (y : R2) :
    Kop (fun _ ↦ (0 : ℝ)) y = 0 := by
  have hz : Ring3D.AdmSrc r₀ (fun _ : R2 ↦ (0 : ℝ)) := by
    refine ⟨contDiff_const, ?_, ?_⟩
    · change HasCompactSupport (0 : R2 → ℝ)
      rw [HasCompactSupport, tsupport, Function.support_zero, closure_empty]; exact isCompact_empty
    · change tsupport (0 : R2 → ℝ) ⊆ _
      rw [tsupport, Function.support_zero, closure_empty]; exact empty_subset _
  have h := hK.linear _ _ 0 0 hz hz
  simp only [zero_smul, add_zero] at h
  change Kop (0 : R2 → ℝ) y = 0
  rw [h]; rfl

/-- The new layer of the initial run is realised on the ring up to `τ`. -/
theorem initial_partialRun_aux_kin {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (T' : Tower.TowerData g κc Pr) (m : ℕ) (τ : ℝ) (p : LayerParams)
    (B : Layer.NodeBackground g) (Nn : ℝ)
    (hp : T'.pl.P m = p) (hB : T'.nbg m τ = B) (hN : T'.pl.N (m - 1) = Nn)
    (R : Layer.NodeRecipeKin κc p.M B)
    (hX : ∀ t' ∈ Icc (T'.pl.tIn m) τ, ∀ x, R.X t' x = T'.pl.X m t' x)
    (hPhi : ∀ s ∈ Icc (T'.pl.tIn m) τ, ∀ t' ∈ Icc (T'.pl.tIn m) τ, R.Phi t' s = T'.pl.Phi m t' s)
    (hRtil : ∀ s ∈ Icc (T'.pl.tIn m) τ, ∀ t' ∈ Icc (T'.pl.tIn m) τ, R.Rtil t' s = T'.pl.Rhat m t' s)
    (hxi : ∀ t' ∈ Icc (T'.pl.tIn m) τ, T'.pl.xiN m t' = R.xiN t') (hex : Layer.ExactSiteCoeffs p R)
    (hf : ∀ t' ∈ Icc (T'.pl.tIn m) τ, ∀ x,
      T'.pl.θL m t' x = Layer.gamLayer Pr p R Nn t' (x - T'.nodeRel m t') ∧
        T'.pl.omL m t' x = Layer.omegaLayerR Pr p R Nn χ₀ t' (x - T'.nodeRel m t') ∧
        T'.pl.uL m t' x = Layer.vLayer Kop Pr p R Nn χ₀ t' (x - T'.nodeRel m t'))
    (hsig : T'.pl.t m ≤ τ → Layer.sigmaNext κc Pr p R Nn (T'.pl.t m) = T'.pl.sigmaFlat m)
    (hOm : 1 ≤ m → ∀ t' ∈ Icc (T'.pl.tIn m) τ,
      T'.pl.Omega m t' = Tower.TowerData.sgnAmp * Real.exp (-(B.imu t')) *
        R.Omega p.N (Layer.ramp Pr B Nn) p.thetaSeed t')
    (hsm : ∀ t' ∈ Icc (T'.pl.tIn m) τ, ContDiff ℝ ∞ (Layer.gamLayer Pr p R Nn t') ∧
      ContDiff ℝ ∞ (Layer.omegaLayerR Pr p R Nn χ₀ t') ∧
      ContDiffOn ℝ ∞ (Layer.vLayer Kop Pr p R Nn χ₀ t') (Layer.halfPlaneN g (B.xc t'))) :
    T'.RealisedAtRing Kop χ₀ m τ := by
  subst hp hB hN
  exact ⟨R, ⟨hX, hPhi, hRtil, hxi, hex⟩, fun t' ht' x ↦ (hf t' ht' x).1, fun t' ht' x ↦
      (hf t' ht' x).2.1,
    fun t' ht' x ↦ (hf t' ht' x).2.2, hsig, hOm, hsm⟩

/-- The initial partial run of stage `k`: a tower `T'` that is a partial run up to the stage time
`t_k`, keeps the base, and starts its manoeuvre one time unit later, with stage time
`t_{k+1} = t_k + 1`. -/
theorem initial_partialRun {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (hB : T.BaseOKRing Cg b)
    (hk0 : k = 0 → pn = T.pl.P 1)
    (hsteer : pn.steer = T.pl.steerSched (k + 1)) (hsteer_pos : 0 < T.pl.steerSched (k + 1))
    (hk : 1 ≤ k → T.pl.xiN k (T.pl.t k) ≠ 0)
    (hψs : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t k)))
    (hψd : DifferentiableAt ℝ T.pl.ψ (T.pl.t k))
    (hψ' : deriv T.pl.ψ (T.pl.t k) = -(T.StrueR k (T.pl.t k)))
    (hkc : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun p : ℝ × ℝ ↦ T.pl.Phi m p.1 p.2)
        (Icc (T.pl.tIn m) (T.pl.t k) ×ˢ Icc (T.pl.tIn m) (T.pl.t k)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T.pl.Rhat m p.1 p.2)
        (Icc (T.pl.tIn m) (T.pl.t k) ×ˢ Icc (T.pl.tIn m) (T.pl.t k)) ∧
      ∀ s ∈ Icc (T.pl.tIn m) (T.pl.t k), ∀ t' ∈ Icc (T.pl.tIn m) (T.pl.t k),
        IsUnit (T.pl.Phi m s (T.pl.tIn m)) ∧
        T.pl.Phi m t' s = (T.pl.Phi m t' (T.pl.tIn m)).comp
          (Ring.inverse (T.pl.Phi m s (T.pl.tIn m))) ∧
        IsUnit (T.pl.Rhat m s (T.pl.tIn m)) ∧
        T.pl.Rhat m t' s = (T.pl.Rhat m t' (T.pl.tIn m)).comp
          (Ring.inverse (T.pl.Rhat m s (T.pl.tIn m))))
    (hkin : ∀ m, 1 ≤ m → m ≤ k →
      (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).realised T m (T.pl.t k))
      (hst : (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).steering T (T.pl.t k))
    (hnk : k = 0 ∨ T.NodeKinematics (k - 1) (T.pl.t k))
    (huK : (∀ m, m ≤ k → ∀ t ∈ Icc 0 (T.pl.t k), T.pl.tIn m ≤ t → ∀ y ∈ g.halfPlane,
        T.pl.uL m t (y - T.xc t) = Kop (fun y' ↦ T.pl.omL m t (y' - T.xc t)) y) ∧
      (∀ t ∈ Icc 0 (T.pl.t k), ∀ y ∈ g.halfPlane, T.vSt t y = Kop (T.omSt t) y))
    (hnode : T.node (k + 1) (T.pl.t k) = T.xc (T.pl.t k))
    (hnk0 : k = 0 → HasDerivWithinAt T.xc 0 (Ici 0) 0) :
    ∃ T' : Tower.TowerData g κc Pr,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      T' k c pn.β pn.Λ pn.aPrev (T.pl.t k) ∧ T'.BaseOKRing Cg b ∧
      (1 ≤ k → T'.pl.manStart (k + 1) = T.pl.t k + 1) ∧
      (k = 0 → T'.pl.manStart 1 = T.pl.manStart 1) ∧
      T'.pl.t (k + 1) = T.pl.t k + 1 := by
  classical
  have hκ : κc ≠ 0 := fun h0 ↦ by
    have h1 : (1e5 : ℝ) = 0 := by rw [← hB.normalisation]; exact mul_eq_zero_of_left h0 _
    norm_num at h1
  have hM : 1 ≤ pn.M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := pn.β_pos; positivity)
  set tk := T.pl.t k with htk
  set B₀ : Layer.NodeBackground g := T.nbg (k + 1) tk with hB₀
  have hB₀τ : B₀.τ = B₀.tIn := by rfl
  have hB₀tIn : B₀.tIn = tk := by
    change T.pl.tIn (k + 1) = tk; unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel]
  obtain ⟨R₀, hR₀X, hR₀Phi, hR₀Rhat, hR₀ex⟩ := initial_partialRun_aux_singleton κc hκ pn.M B₀ hB₀τ
  let pl' : BoussinesqBlowup.Tower.TowerData κc Pr :=
    { base := T.pl.base, P := Function.update T.pl.P (k + 1) pn,
       t := Function.update T.pl.t (k + 1) (tk + 1),
      manStart := fun m ↦ if m = k + 1 ∧ 1 ≤ k then tk + 1 else T.pl.manStart m,
      ψ := T.pl.ψ, Dsel := T.pl.Dsel,
      θL := Function.update T.pl.θL (k + 1)
        (fun t x ↦ Layer.gamLayer Pr pn R₀ (T.pl.N k) t (x - T.nodeRel (k + 1) t)),
      omL := Function.update T.pl.omL (k + 1)
        (fun t x ↦ Layer.omegaLayerR Pr pn R₀ (T.pl.N k) χ₀ t (x - T.nodeRel (k + 1) t)),
      uL := Function.update T.pl.uL (k + 1)
        (fun t x ↦ Layer.vLayer Kop Pr pn R₀ (T.pl.N k) χ₀ t (x - T.nodeRel (k + 1) t)),
      X := Function.update T.pl.X (k + 1) (fun t x ↦ R₀.X t x),
      Phi := Function.update T.pl.Phi (k + 1) (fun _ _ ↦ ContinuousLinearMap.id ℝ R2),
      Rhat := Function.update T.pl.Rhat (k + 1)
        (fun t s ↦ if t = tk ∧ s = tk then ContinuousLinearMap.id ℝ R2 else T.pl.Rhat (k + 1) t s) }
  let T' : Tower.TowerData g κc Pr := ⟨pl', T.GamBar, T.vSt, T.omSt, T.xc, T.node⟩
  have hT'pl : T'.pl = pl' := rfl
  have hne : ∀ m, m ≤ k → m ≠ k + 1 := fun m hm ↦ by omega
  have hP : ∀ m, m ≤ k → T'.pl.P m = T.pl.P m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have ht' : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have htInEq : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact ht' (m - 1) (by omega)
  have hP1 : T'.pl.P (k + 1) = pn := Function.update_self _ _ _
  have htk1 : T'.pl.t (k + 1) = tk + 1 := Function.update_self _ _ _
  have hθ : ∀ m, m ≤ k → T'.pl.θL m = T.pl.θL m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hom : ∀ m, m ≤ k → T'.pl.omL m = T.pl.omL m :=
    fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have huL : ∀ m, m ≤ k → T'.pl.uL m = T.pl.uL m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hX : ∀ m, m ≤ k → T'.pl.X m = T.pl.X m := fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hPhi : ∀ m, m ≤ k → T'.pl.Phi m = T.pl.Phi m :=
    fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hRhat : ∀ m, m ≤ k → T'.pl.Rhat m = T.pl.Rhat m :=
    fun m hm ↦ Function.update_of_ne (hne m hm) _ _
  have hθ1 : T'.pl.θL (k + 1) = fun t x ↦
      Layer.gamLayer Pr pn R₀ (T.pl.N k) t (x - T.nodeRel (k + 1) t) :=
    Function.update_self _ _ _
  have hom1 : T'.pl.omL (k + 1) = fun t x ↦
      Layer.omegaLayerR Pr pn R₀ (T.pl.N k) χ₀ t (x - T.nodeRel (k + 1) t) :=
    Function.update_self _ _ _
  have huL1 : T'.pl.uL (k + 1) = fun t x ↦
      Layer.vLayer Kop Pr pn R₀ (T.pl.N k) χ₀ t (x - T.nodeRel (k + 1) t) :=
    Function.update_self _ _ _
  have hX1 : T'.pl.X (k + 1) = fun t x ↦ R₀.X t x := Function.update_self _ _ _
  have hPhi1 : T'.pl.Phi (k + 1) = fun _ _ ↦ ContinuousLinearMap.id ℝ R2 :=
    Function.update_self _ _ _
  have hRhat1 : T'.pl.Rhat (k + 1) =
      fun t s ↦ if t = tk ∧ s = tk then ContinuousLinearMap.id ℝ R2 else T.pl.Rhat (k + 1) t s :=
    Function.update_self _ _ _
  have hms : ∀ m, m ≤ k → T'.pl.manStart m = T.pl.manStart m := fun m hm ↦ by
    change (if m = k + 1 ∧ 1 ≤ k then tk + 1 else T.pl.manStart m) = T.pl.manStart m
    rw [ite_eq_right]; rintro ⟨h, -⟩; omega
  have hnodeRel : ∀ m, T'.nodeRel m = T.nodeRel m := fun m ↦ rfl
  have hagree_pl : T.pl.AgreesUpTo T'.pl k :=
    ⟨rfl, fun m hm ↦ ⟨hP m hm, fun _ ↦ rfl⟩, fun m hm ↦ ⟨ht' m hm, hms m hm⟩, fun _ _ ↦ rfl, rfl,
      fun m hm t' _ ↦ ⟨by rw [hθ m hm], by rw [hom m hm], by rw [huL m hm], by rw [hX m hm]⟩,
      fun m hm s _ t' _ ↦ ⟨by rw [hPhi m hm], by rw [hRhat m hm]⟩⟩
  have hagree : T.AgreesUpTo T' k :=
    ⟨hagree_pl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl, fun _ _ _ _ ↦
      rfl, fun _ _ _ ↦ rfl, rfl⟩
  have hfrA : ∀ m, m ≤ k + 1 → T'.pl.frameAt m = T.pl.frameAt m := by
    intro m hm
    unfold Tower.TowerData.frameAt
    rw [htInEq m hm]
    by_cases hm1 : m ≤ 1
    · rw [ite_eq_left hm1, ite_eq_left hm1]
    · rw [ite_eq_right hm1, ite_eq_right hm1, hX (m - 1) (by omega)]
  have hbg : ∀ m, m ≤ k + 1 → ∀ τ', T'.pl.bg m τ' = T.pl.bg m τ' := by
    intro m hm τ'
    have hlt : ∀ i ∈ Finset.range m, i ≤ k := fun i hi ↦ by
      have := Finset.mem_range.1 hi; omega
    have hU : T'.pl.Ult m = T.pl.Ult m := by
      funext t x
      change T'.pl.uSt t x + ∑ i ∈ Finset.range m, T'.pl.uL i t x =
          T.pl.uSt t x + ∑ i ∈ Finset.range m, T.pl.uL i t x
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by rw [huL i (hlt i hi)])
    have hTh : T'.pl.Thlt m = T.pl.Thlt m := by
      funext t x
      change ∑ i ∈ Finset.range m, T'.pl.θL i t x = ∑ i ∈ Finset.range m, T.pl.θL i t x
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hθ i (hlt i hi)]
    have hOm : T'.pl.Omlt m = T.pl.Omlt m := by
      funext t x
      change T'.pl.omSt t x + ∑ i ∈ Finset.range m, T'.pl.omL i t x =
          T.pl.omSt t x + ∑ i ∈ Finset.range m, T.pl.omL i t x
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by rw [hom i (hlt i hi)])
    simp only [Tower.TowerData.bg, hU, hTh, hOm, hfrA m hm, htInEq m hm]
    rfl
  have hVlt : ∀ m, m ≤ k + 1 → T'.Vlt m = T.Vlt m := by
    intro m hm; funext t x
    change T'.vStS t x + ∑ i ∈ Finset.range m, T'.pl.uL i t x =
        T.vStS t x + ∑ i ∈ Finset.range m, T.pl.uL i t x
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by
      rw [huL i (by have := Finset.mem_range.1 hi; omega)])
  have hGam : ∀ m, m ≤ k + 1 → T'.GamFlat m = T.GamFlat m := by
    intro m hm; funext t x
    change T'.GamBarS t x + ∑ i ∈ Finset.range m, T'.pl.θL i t x =
        T.GamBarS t x + ∑ i ∈ Finset.range m, T.pl.θL i t x
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by
      rw [hθ i (by have := Finset.mem_range.1 hi; omega)])
  have hWlt : ∀ m, m ≤ k + 1 → T'.Wlt m = T.Wlt m := by
    intro m hm; funext t x
    change T'.omStS t x + ∑ i ∈ Finset.range m, T'.pl.omL i t x =
        T.omStS t x + ∑ i ∈ Finset.range m, T.pl.omL i t x
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi ↦ by
      rw [hom i (by have := Finset.mem_range.1 hi; omega)])
  have hnbg : ∀ m, m ≤ k + 1 → ∀ τ, T'.nbg m τ = T.nbg m τ := by
    intro m hm τ
    simp only [Tower.TowerData.nbg, hVlt m hm, hGam m hm, hWlt m hm, hfrA m hm, htInEq m hm]
    rfl
  have hN : ∀ m, m ≤ k → T'.pl.N m = T.pl.N m := fun m hm ↦ by
    unfold Tower.TowerData.N; rw [hP m hm]
  have hxiNeq : ∀ m, m ≤ k → ∀ t, T'.pl.xiN m t = T.pl.xiN m t := fun m hm t ↦ by
    unfold Tower.TowerData.xiN; by_cases h0 : m = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, hX m hm]
  have hcwEq : ∀ m, m ≤ k → ∀ s, T'.cwt m s = T.cwt m s := by
    intro m hm s
    unfold Tower.TowerData.cwt
    by_cases hm0 : m = 0
    · rw [ite_eq_left hm0, ite_eq_left hm0]
    · rw [ite_eq_right hm0, ite_eq_right hm0]
      have hm1 : m - 1 + 1 = m := by omega
      have hms : T'.pl.manStart m = T.pl.manStart m := by
        change (if m = k + 1 ∧ 1 ≤ k then tk + 1 else T.pl.manStart m) = _
        rw [ite_eq_right]; rintro ⟨h1, -⟩; omega
      have hbase : T'.pl.base = T.pl.base := rfl
      have hNj : ∀ j, j ≤ k → T'.pl.N j = T.pl.N j := fun j hj ↦ by
        unfold Tower.TowerData.N; rw [hbase]
        by_cases hj0 : j = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0]
        · rw [ite_eq_right hj0, ite_eq_right hj0, hP j hj]
      have hThj : ∀ j, j ≤ k → ∀ u, T'.pl.Theta j u = T.pl.Theta j u := fun j hj u ↦ by
        unfold Tower.TowerData.Theta Tower.TowerData.ramp Tower.TowerData.growth
        rw [hbase, htInEq j (by omega), hRhat j hj]
        by_cases hj0 : j = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0]
        · rw [ite_eq_right hj0, ite_eq_right hj0, hP j hj, hNj (j - 1) (by omega)]
      have hAg : ∀ u, T'.pl.Agrad (m - 1) u = T.pl.Agrad (m - 1) u := fun u ↦ by
        unfold Tower.TowerData.Agrad Tower.TowerData.xi
        rw [hThj (m - 1) (by omega) u, hxiNeq (m - 1) (by omega), hNj (m - 1) (by omega)]
      unfold Tower.TowerData.chiK Tower.TowerData.slow Tower.TowerData.psi0
      rw [hm1, hms, hAg, hP m hm]
  have hsigF : ∀ m, 1 ≤ m → m ≤ k → T'.pl.sigmaFlat m = T.pl.sigmaFlat m := by
    intro m hm1 hm
    have h0 : m ≠ 0 := by omega
    unfold Tower.TowerData.sigmaFlat Tower.TowerData.Aflat Tower.TowerData.Agrad
        Tower.TowerData.Theta
        Tower.TowerData.xi
      Tower.TowerData.ramp Tower.TowerData.growth
    rw [ite_eq_right h0, ite_eq_right h0, ht' m hm, htInEq m (by omega), hN m hm,
        hN (m - 1) (by omega), hP m hm, hRhat m hm,
      hxiNeq m hm]
  have hOmEq : ∀ m, 1 ≤ m → m ≤ k → ∀ t, T'.pl.Omega m t = T.pl.Omega m t := by
    intro m hm1 hm t
    have h0 : m ≠ 0 := by omega
    unfold Tower.TowerData.Omega Tower.TowerData.nu Tower.TowerData.Aflat4 Tower.TowerData.Glt
        Tower.TowerData.ramp
        Tower.TowerData.whatD
    rw [ite_eq_right h0, ite_eq_right h0, hN m hm, hN (m - 1) (by omega), htInEq m (by omega),
        hbg m (by omega), hP m hm, hRhat m hm]
  have hpsi0 : T'.pl.psi0 (k + 1) = pn.psi0 := by unfold Tower.TowerData.psi0; rw [hP1]
  have hpsi0_pos : 0 < pn.psi0 := by
    unfold LayerParams.psi0
    rw [hsteer]
    exact mul_pos hsteer_pos (Real.rpow_pos_of_pos pn.aPrev_pos _)
  have hmsk : tk < T'.pl.manStart (k + 1) := by
    change tk < if k + 1 = k + 1 ∧ 1 ≤ k then tk + 1 else T.pl.manStart (k + 1)
    by_cases hk1 : 1 ≤ k
    · rw [ite_eq_left ⟨rfl, hk1⟩]; linarith
    · rw [ite_eq_right (fun h ↦ hk1 h.2)]; obtain rfl : k = 0 := by omega
      rw [htk, hB.t_zero, hB.manStart1]
      exact div_pos T.pl.base.firstFreeLength_pos
          (Real.sqrt_pos.2 (by rw [hB.normalisation]; norm_num))
  have hxiNk : T'.pl.xiN k tk = T.pl.xiN k tk := by
    unfold Tower.TowerData.xiN; by_cases h0 : k = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, hX k le_rfl]
  have hX1val : ∀ t, T'.pl.X (k + 1) t =
      Analysis.Poly.eval (Layer.phaseDatum B₀.toBackground pn.M) := by
    intro t; funext x; rw [hX1]; change Analysis.Poly.eval (R₀.Xt t) x = _; rw [hR₀X]
  have hxiN1 : ∀ t, T'.pl.xiN (k + 1) t =
      Analysis.Poly.linVec (Layer.phaseDatum B₀.toBackground pn.M) := by
    intro t
    unfold Tower.TowerData.xiN
    rw [ite_eq_right (Nat.succ_ne_zero k), hX1val,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
  have hseed : Analysis.Poly.linVec (Layer.phaseDatum B₀.toBackground pn.M) =
      B₀.toBackground.seedDir := by
    rw [TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
    exact Evolution.Tower.initial_partialRun_aux_seed _ _ hM
  have hchild : T'.pl.childC k tk = -(Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) := by
    unfold Tower.TowerData.childC; rw [hxiNk, hxiN1, hseed, hpsi0]
    simp only [Background.seedDir, Background.e1', Background.e2', hB₀, Tower.TowerData.nbg,
        Tower.TowerData.frameAt,
      Tower.TowerData.entryXOf, Tower.TowerData.tIn, Nat.add_sub_cancel]
    by_cases hk1 : 1 ≤ k
    · have h2 : ¬ (k + 1 ≤ 1) := by omega
      simp only [ite_eq_right h2]
      have hv := hk hk1
      unfold Tower.TowerData.xiN at hv ⊢; rw [ite_eq_right (by omega)] at hv ⊢
      set v : R2 := (pd 0 (T.pl.X k tk) 0) • e 0 + (pd 1 (T.pl.X k tk) 0) • e 1 with hvdef
      have hv0 : v 0 = pd 0 (T.pl.X k tk) 0 := by simp [hvdef, e]
      have hv1 : v 1 = pd 1 (T.pl.X k tk) 0 := by simp [hvdef, e]
      rw [← hv0, ← hv1]; exact Evolution.Tower.initial_partialRun_aux_childC_one v hv _
    · obtain rfl : k = 0 := by omega
      simp only [zero_add, le_refl, ite_true]
      unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
      have hψ0 : T.pl.ψ tk = 0 := by rw [htk, hB.t_zero]; exact hB.rest.1
      rw [hψ0]; exact Evolution.Tower.initial_partialRun_aux_childC_zero _ _ (sub_self _)
  have hX1e : Tower.TowerData.entryXOf (k + 1) = if k + 1 ≤ 1 then (0 : ℝ) else 1 := rfl
  have hP1' : T'.pl.P 1 = T.pl.P 1 := by
    by_cases h0 : k = 0
    · subst h0; exact hP1.trans (hk0 rfl)
    · exact hP 1 (by omega)
  have hms1 : T'.pl.manStart 1 = T.pl.manStart 1 := by
    change (if 1 = k + 1 ∧ 1 ≤ k then tk + 1 else T.pl.manStart 1) = T.pl.manStart 1
    rw [ite_eq_right]; rintro ⟨h1, h2⟩; omega
  have hStrue : T'.pl.Strue k tk = T.pl.Strue k tk := by
    unfold Tower.TowerData.Strue Tower.TowerData.Dlt; rw [hbg k (by omega), hxiNk]
  have hStrueR : T'.StrueR k tk = T.StrueR k tk := by
    unfold Tower.TowerData.StrueR
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0]
      have h0 : T'.pl.Strue 0 tk = T.pl.Strue 0 tk := by rfl
      exact h0
    · rw [ite_eq_right hk0, ite_eq_right hk0, hxiNk]
      have hV : T'.Vlt k tk = T.Vlt k tk := by cas
      rw [hV]; rfl
  have htIn1 : T'.pl.tIn (k + 1) = tk := by
    rw [htInEq (k + 1) le_rfl]; change T.pl.t (k + 1 - 1) = tk; rw [Nat.add_sub_cancel]
  obtain ⟨hg0, -, -, hom0, hv0⟩ :=
    Layer.layer_vanishes_at_insertion_ring Kop hK Pr pn R₀ (T.pl.N k) χ₀
  rw [hB₀tIn] at hg0 hom0 hv0
  have huL1tk : ∀ x, T'.pl.uL (k + 1) tk x = 0 := fun x ↦ by
    rw [huL1]; change Layer.vLayer Kop Pr pn R₀ _ χ₀ tk _ = 0; rw [hv0]; rfl
  have hom1tk : ∀ x, T'.pl.omL (k + 1) tk x = 0 := fun x ↦ by
    rw [hom1]; change Layer.omegaLayerR Pr pn R₀ _ χ₀ tk _ = 0; rw [hom0]; rfl
  refine ⟨T', ⟨hagree, by rw [hP1], by rw [hP1]; exact hsteer, le_rfl, hmsk,
    fun h ↦ absurd h (by rw [htk1]; linarith), by rw [hP1], by rw [hP1], hchild, ?_, ?_, ?_, ?_,
    ⟨hψd, hψd, by rw [hStrueR]; exact hψ'⟩, ?_, ?_, hst, ?_, ?_, ?_⟩, ?_,
    fun hk1 ↦ by
      change (if k + 1 = k + 1 ∧ 1 ≤ k then tk + 1 else T.pl.manStart (k + 1)) = tk + 1
      rw [ite_eq_left ⟨rfl, hk1⟩],
    fun hk0 ↦ by
      change (if 1 = k + 1 ∧ 1 ≤ k then tk + 1 else T.pl.manStart 1) = T.pl.manStart 1
      rw [ite_eq_right (by rintro ⟨-, h⟩; omega)],
    Function.update_self _ _ _⟩
  · intro hk1 t' ht' _
    obtain rfl : t' = tk := le_antisymm ht'.2 ht'.1
    rw [hchild, hpsi0, hX1e, ite_eq_right (by omega)]
    linarith
  · exact fun h ↦ absurd h (not_le.2 hmsk)
  · intro t' _
    exact BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _
      (fun x hx y hy ↦ le_antisymm ((And.right hx).trans ((min_le_left _ _).trans hy.1))
        ((And.right hy).trans ((min_le_left _ _).trans hx.1))) t'
  · exact hψs
  · intro m hm1 hmk
    rcases Nat.lt_or_ge k m with hlt | hle
    · obtain rfl : m = k + 1 := by omega
      rw [htIn1]
      have hsub : ∀ s ∈ Icc tk tk, s = tk := fun s hs ↦ le_antisymm hs.2 hs.1
      have hinv : Ring.inverse (ContinuousLinearMap.id ℝ R2) = ContinuousLinearMap.id ℝ R2 :=
        Ring.inverse_one _
      refine ⟨?_, ?_, fun s hs t' ht' ↦ ?_⟩
      · rw [hPhi1]; exact continuousOn_const
      · refine Set.Subsingleton.continuousOn (fun p hp q hq ↦ ?_) _
        exact Prod.ext ((hsub p.1 hp.1).trans (hsub q.1 hq.1).symm)
            ((hsub p.2 hp.2).trans (hsub q.2 hq.2).symm)
      · obtain rfl := hsub s hs
        obtain rfl := hsub t' ht'
        simp only [hPhi1, hRhat1, and_self, ite_true, hinv]
        exact ⟨isUnit_one, rfl, isUnit_one, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hkc m hm1 hle
      rw [htInEq m (by omega)]
      exact ⟨by rw [hPhi m hle]; exact h1, by rw [hRhat m hle]; exact h2,
        fun s hs t' ht' ↦ by rw [hPhi m hle, hRhat m hle]; exact h3 s hs t' ht'⟩
  · exact fun h ↦ absurd h (not_le.2 hmsk)
  · intro m hm1 hmk
    rcases Nat.lt_or_ge k m with hlt | hle
    · obtain rfl : m = k + 1 := by omega
      refine initial_partialRun_aux_kin Kop χ₀ T' (k + 1) tk pn B₀ (T.pl.N k) hP1 (hnbg _ le_rfl _)
        (by rw [Nat.add_sub_cancel]; exact hN k le_rfl) R₀ ?_ ?_ ?_ ?_
          (fun t _ ↦ hR₀ex t) ?_ ?_ ?_ ?_
      · intro t' _ x; rw [hX1]
      · intro s _ t' _; rw [hPhi1, hR₀Phi]
      · intro s hs t' ht'
        rw [htIn1] at hs ht'
        have hs' : s = tk := le_antisymm hs.2 hs.1
        have ht'' : t' = tk := le_antisymm ht'.2 ht'.1
        subst hs' ht''
        rw [hRhat1]
        simp only [and_self, ite_true]
        rw [← hB₀tIn]
        exact initial_partialRun_aux_Rtil R₀ (hR₀Rhat _ _)
      · intro t' _; rw [hxiN1]; change _ = Analysis.Poly.linVec (R₀.Xt t'); rw [hR₀X]
      · intro t' _ x; rw [hθ1, hom1, huL1]; exact ⟨rfl, rfl, rfl⟩
      · intro hle
        exfalso
        rw [htk1] at hle; linarith
      · intro _ t' ht'
        rw [htIn1] at ht'
        obtain rfl : t' = tk := le_antisymm ht'.2 ht'.1
        have hw1 : T'.pl.ramp (k + 1) tk = 0 := by
          unfold Tower.TowerData.ramp; rw [htIn1, sub_self, mul_zero]; exact Pr.hw.zero 0 le_rfl
        have hw2 : Layer.ramp Pr B₀ (T.pl.N k) tk = 0 := by
          unfold Layer.ramp BoussinesqBlowup.Layer.ramp
          rw [show B₀.toBackground.tIn = B₀.tIn from rfl, hB₀tIn, sub_self, mul_zero]
          exact Pr.hw.zero 0 le_rfl
        unfold Tower.TowerData.Omega Layer.NodeRecipeKin.Omega
        rw [ite_eq_right (Nat.succ_ne_zero k), hw1, hw2]; ring
      · intro t' ht'
        rw [htIn1] at ht'
        obtain rfl : t' = tk := le_antisymm ht'.2 ht'.1
        rw [hg0, hom0, hv0]
        exact ⟨contDiff_const, contDiff_const, contDiffOn_const⟩
    · obtain ⟨R, hKR, h1, h2, h3, h4, h5, h6⟩ := hkin m hm1 hle
      refine initial_partialRun_aux_kin Kop χ₀ T' m tk (T.pl.P m) (T.nbg m tk)
          (T.pl.N (m - 1)) (hP m hle)
        (hnbg m (by omega) _) (hN (m - 1) (by omega)) R ?_ ?_ ?_ ?_ hKR.exact ?_ ?_ ?_ ?_
      · intro t' ht' x; rw [htInEq m (by omega)] at ht'; rw [hX m hle]; exact hKR.X_eq t' ht' x
      · intro s hs t' ht'; rw [htInEq m (by omega)] at hs ht'; rw [hPhi m hle]; exact hKR.Phi_eq s
            hs t' ht'
      · intro s hs t' ht'; rw [htInEq m (by omega)] at hs ht'; rw [hRhat m hle]; exact hKR.Rtil_eq s
            hs t' ht'
      · intro t' ht'
        rw [htInEq m (by omega)] at ht'
        have e : T'.pl.xiN m t' = T.pl.xiN m t' := by
          unfold Tower.TowerData.xiN; by_cases h0 : m = 0
          · rw [ite_eq_left h0, ite_eq_left h0]
          · rw [ite_eq_right h0, ite_eq_right h0, hX m hle]
        rw [e]; exact hKR.xiN_eq t' ht'
      · intro t' ht' x; rw [htInEq m (by omega)] at ht'; rw [hθ m hle,
            hom m hle, huL m hle]; exact ⟨h1 t' ht' x, h2 t' ht' x, h3 t' ht' x⟩
      · intro hle'; rw [ht' m hle] at hle' ⊢; rw [hsigF m hm1 hle]; exact h4 hle'
      · intro hm1' t' ht'; rw [htInEq m (by omega)] at ht'; rw [hOmEq m hm1 hle]; exact h5
            hm1' t' ht'
      · intro t' ht'; rw [htInEq m (by omega)] at ht'; exact h6 t' ht'
  · by_cases h0 : k = 0
    · subst h0
      have h00 : tk = 0 := by rw [htk, hB.t_zero]
      have hsub0 : (Icc (0 : ℝ) tk).Subsingleton := by
        rw [h00, Icc_self]; exact subsingleton_singleton
      refine ⟨fun t' _ ↦
          BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub0
          t', fun j hj t' ht' _ ↦ ?_, fun j hj1 hj _ ↦ ?_,
        ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, fun j hj hlt ↦ ?_⟩
      · have hsub : (Icc (T'.pl.tIn j) tk).Subsingleton := by
          have : T'.pl.tIn j = tk := by
            rw [htInEq j (by omega)]
            interval_cases j
            · change T.pl.t (0 - 1) = tk; rfl
            · change T.pl.t (1 - 1) = tk; rfl
          rw [this, Icc_self]; exact subsingleton_singleton
        exact BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t'
      · obtain rfl : j = 1 := by omega
        change T.node 1 (T.pl.t 0) = T.xc (T.pl.t 0); exact hnode
      · rw [h00, Icc_self]; exact continuousOn_singleton _ _
      · have : T'.pl.tIn j = tk := by
          rw [htInEq j (by omega)]
          interval_cases j
          · change T.pl.t (0 - 1) = tk; rfl
          · change T.pl.t (1 - 1) = tk; rfl
        rw [this, Icc_self]; exact continuousOn_singleton _ _
      · have : T'.pl.tIn j = tk := by
          rw [htInEq j (by omega)]
          interval_cases j
          · change T.pl.t (0 - 1) = tk; rfl
          · change T.pl.t (1 - 1) = tk; rfl
        rw [this, Icc_self]
        exact contDiffOn_const.congr (fun x hx ↦ by rw [show x = tk from hx])
      · have hsum : (∑ m ∈ Finset.range (0 + 2),
            if T'.pl.tIn m ≤ tk then T'.cwt m tk • T'.pl.uL m tk 0 else 0) = 0 := by
          have h0' : T'.pl.uL 0 tk 0 = 0 := by rw [huL 0 le_rfl, h00]; exact hB.v0_init 0
          have h1' : T'.pl.uL (0 + 1) tk 0 = 0 := huL1tk 0
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h0', h1']
          simp
        rw [hsum]
        change HasDerivWithinAt T.xc 0 (Ici 0) tk
        rw [h00]; exact hnk0 rfl
      · exfalso
        have : T'.pl.tIn j = tk := by
          rw [htInEq j (by omega)]
          interval_cases j
          · change T.pl.t (0 - 1) = tk; rfl
          · change T.pl.t (1 - 1) = tk; rfl
        rw [this] at hlt; exact lt_irrefl _ hlt
    · have hnk' := hnk.resolve_left h0
      refine ⟨fun t' ht' ↦ ?_, fun j hj t' ht' h0' ↦ ?_, fun j hj1 hj hτ ↦ ?_, hnk'.centre_cont,
          fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, fun j hj hlt ↦ ?_⟩
      · have h := hnk'.centre t' ht'
        have hk1 : k - 1 + 2 = k + 1 := by omega
        rw [hk1] at h
        rw [Finset.sum_range_succ]
        have hlast :
            (if T'.pl.tIn (k + 1) ≤ t' then T'.cwt (k + 1) t' • T'.pl.uL (k + 1) t' 0 else 0) =
            0 := by
          rw [htIn1]
          by_cases hle : tk ≤ t'
          · rw [ite_eq_left hle]; obtain rfl : t' = tk :=
              le_antisymm ht'.2 hle; rw [huL1tk 0, smul_zero]
          · rw [ite_eq_right hle]
        rw [hlast, add_zero]
        refine h.congr_deriv (Finset.sum_congr rfl fun m hm ↦ ?_)
        have hmk : m ≤ k := by have := Finset.mem_range.1 hm; omega
        change (if T.pl.tIn m ≤ t' then T.cwt m t' • T.pl.uL m t' 0 else 0) =
            (if T'.pl.tIn m ≤ t' then T'.cwt m t' • T'.pl.uL m t' 0 else 0)
        rw [huL m hmk, htInEq m (by omega), hcwEq m hmk]
      · rcases Nat.lt_or_ge k j with hlt | hle
        · obtain rfl : j = k + 1 := by omega
          have hsub : (Icc (T'.pl.tIn (k + 1)) tk).Subsingleton := by
            rw [htIn1, Icc_self]; exact subsingleton_singleton
          exact BoussinesqBlowup.Evolution.Tower.initial_partialRun_aux_hasDerivWithinAt _ _ hsub t'
        · rw [htInEq j (by omega)] at ht' ⊢
          have h := hnk'.nodes j (by omega) t' ht' h0'
          rw [← hVlt j (by omega)] at h; exact h
      · rcases Nat.lt_or_ge k j with hlt | hle
        · obtain rfl : j = k + 1 := by omega
          rw [htIn1]; exact hnode
        · rw [htInEq j (by omega)] at hτ ⊢; exact hnk'.insert j hj1 (by omega) hτ
      · rcases Nat.lt_or_ge k j with hlt | hle
        · obtain rfl : j = k + 1 := by omega
          rw [htIn1, Icc_self]; exact continuousOn_singleton _ _
        · rw [htInEq j (by omega), hVlt j (by omega)]; exact hnk'.nodes_cont j (by omega)
      · rcases Nat.lt_or_ge k j with hlt | hle
        · obtain rfl : j = k + 1 := by omega
          rw [htIn1, Icc_self]
          exact contDiffOn_const.congr (fun x hx ↦ by rw [show x = tk from hx])
        · rw [htInEq j (by omega)]; exact hnk'.nodes_C1 j (by omega)
      · have h := hnk'.centre_at
        have hk1 : k - 1 + 2 = k + 1 := by omega
        rw [hk1] at h
        rw [Finset.sum_range_succ]
        have hlast :
            (if T'.pl.tIn (k + 1) ≤ tk then T'.cwt (k + 1) tk • T'.pl.uL (k + 1) tk 0 else 0) =
            0 := by
          rw [htIn1, ite_eq_left le_rfl, huL1tk 0, smul_zero]
        rw [hlast, add_zero]
        refine h.congr_deriv (Finset.sum_congr rfl fun m hm ↦ ?_)
        have hmk : m ≤ k := by have := Finset.mem_range.1 hm; omega
        change (if T.pl.tIn m ≤ tk then T.cwt m tk • T.pl.uL m tk 0 else 0) =
            (if T'.pl.tIn m ≤ tk then T'.cwt m tk • T'.pl.uL m tk 0 else 0)
        rw [huL m hmk, htInEq m (by omega), hcwEq m hmk]
      · rcases Nat.lt_or_ge k j with hlt' | hle
        · obtain rfl : j = k + 1 := by omega
          rw [htIn1] at hlt; exact absurd hlt (lt_irrefl _)
        · rw [htInEq j (by omega)] at hlt
          have h := hnk'.nodes_at j (by omega) hlt
          rw [← hVlt j (by omega)] at h; exact h
  · refine ⟨fun m hm t ht htin y hy ↦ ?_, huK.2⟩
    rcases Nat.lt_or_ge k m with hlt | hle
    · obtain rfl : m = k + 1 := by omega
      rw [htIn1] at htin
      obtain rfl : t = tk := le_antisymm ht.2 htin
      change T'.pl.uL (k + 1) tk (y - T.xc tk) =
          Kop (fun y' ↦ T'.pl.omL (k + 1) tk (y' - T.xc tk)) y
      rw [huL1tk]; simp only [hom1tk]; exact (initial_partialRun_aux_K0 Kop hK y).symm
    · rw [htInEq m (by omega)] at htin
      have h := huK.1 m hle t ht htin y hy
      change T'.pl.uL m t (y - T.xc t) = Kop (fun y' ↦ T'.pl.omL m t (y' - T.xc t)) y
      rw [huL m hle, hom m hle]; exact h
  · have hrest : derivWithin T'.pl.ψ (Icc 0 (T'.pl.t 1)) 0 = 0 := by
      by_cases hk1 : 1 ≤ k
      · rw [ht' 1 hk1]; exact hB.rest.2
      · obtain rfl : k = 0 := by omega
        have ht1 : T'.pl.t (0 + 1) = tk + 1 := htk1
        have hL : 0 < T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) :=
          div_pos T.pl.base.firstFreeLength_pos
            (Real.sqrt_pos.2 (by rw [hB.normalisation]; norm_num))
        have htk0 : tk = 0 := by rw [htk, hB.t_zero]
        change derivWithin T.pl.ψ (Icc 0 (T'.pl.t (0 + 1))) 0 = 0
        rw [ht1, htk0, zero_add]
        have hz : HasDerivWithinAt T.pl.ψ 0 (Icc (0 : ℝ) 1) 0 := by
          have hc : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc (0 : ℝ) 1) 0 :=
            hasDerivWithinAt_const _ _ _
          refine hc.congr_of_eventuallyEq ?_ (by rw [hB.rest.1])
          have hmem : Icc (0 : ℝ) (T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0)) ∈
              𝓝[Icc (0 : ℝ) 1] 0 :=
            mem_nhdsWithin.mpr ⟨Iio (T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0)),
              isOpen_Iio, hL,
              fun y hy ↦ ⟨hy.2.1, le_of_lt hy.1⟩⟩
          filter_upwards [hmem] with y hy
          exact hB.free_window y hy
        exact hz.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
    exact
      { t_zero := (ht' 0 (Nat.zero_le _)).trans hB.t_zero
        rest := ⟨hB.rest.1, hrest⟩
        free_window := hB.free_window
        kapC_eq := hB.kapC_eq
        normalisation := hB.normalisation
        N0_ge := hB.N0_ge
        N0r0 := hB.N0r0
        GamBar_eq := hB.GamBar_eq
        xc_zero := hB.xc_zero
        node_zero := hB.node_zero
        gam0_init := fun x ↦ by rw [hθ 0 (Nat.zero_le _)]; exact hB.gam0_init x
        om0_init := fun x ↦ by rw [hom 0 (Nat.zero_le _)]; exact hB.om0_init x
        v0_init := fun x ↦ by rw [huL 0 (Nat.zero_le _)]; exact hB.v0_init x
        layer0 := fun t' ht' ↦ by
          have h := hB.layer0 t' ht'
          simp only [hθ 0 (Nat.zero_le _), huL 0 (Nat.zero_le _), hom 0 (Nat.zero_le _)]
          exact h
        beta1 := by rw [hP1']; exact hB.beta1
        steer1 := by rw [hP1']; exact hB.steer1
        units1 := by rw [hP1']; exact hB.units1
        manStart1 := by rw [hms1]; exact hB.manStart1
        free_growth := fun t' ht' ↦ by
          rw [hms1] at ht'
          have hG := hB.free_growth t' ht'
          unfold Tower.TowerData.growth Tower.TowerData.whatD at hG ⊢
          by_cases h0 : k = 0
          · subst h0
            have hR1 : T'.pl.Rhat 1 = fun t s ↦
                if t = tk ∧
                s = tk then ContinuousLinearMap.id ℝ R2 else T.pl.Rhat (0 + 1) t s := hRhat1
            have htIn : T'.pl.tIn 1 = tk := by rw [htInEq 1 (by omega)]; rfl
            have htIn0 : T.pl.tIn 1 = tk := rfl
            rw [hR1, htIn]
            rw [htIn0] at hG
            by_cases ht0 : t' = tk
            · simp only [ht0, and_self, ite_true]
              rw [htk, hB.t_zero, mul_zero, Real.cosh_zero, Real.sinh_zero]
              simp [e]
            · simp only [ht0, false_and, ite_false]
              exact hG
          · rw [hRhat 1 (by omega)]; exact hG }

end Evolution
end Ring
end EulerBlowup
