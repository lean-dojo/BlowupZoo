/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.SiteIntegrals
import BoussinesqBlowup.Analysis.TimeIntegral
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps

public import EulerBlowup.Evolution.RecipeRegR.Pieces.PieceFamily

/-!
# Velocity Lipschitz bounds and the regularity of the raw recipe

For two ring backgrounds that agree up to `s` and are `δ`-close, the passed-on error, the next
piece, the piece family and the layer differ in the sense of `PresVDiff` (`reg_FtR_vlip`,
`reg_nextPieceR_vlip`, `reg_pieceFamR_vlip`, `reg_layerR_vlip`). Together with the bounds on the
pieces this gives the regularity of the raw recipe (`raw_pkg`, `raw_size`, `raw_lip`). The force
terms are in `EulerBlowup.Evolution.RecipeRegR.Pieces.ForceTerms`, and the piece family and
the layer are in `EulerBlowup.Evolution.RecipeRegR.Pieces.PieceFamily`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution

/-- `δ`-close data up to `τ` are `δ`-close up to any earlier time. -/
private theorem reg_FtR_vlip_s_pot_7_aux_closeMono {M : ℕ} {g : RingGeom} {B₁ B₂ : BgR g}
    {D₁ D₂ : Evolution.KinData M}
    {τ τ' δ : ℝ} (h : DataCloseR B₁ B₂ D₁ D₂ τ δ) (hle : τ' ≤ τ) : DataCloseR B₁ B₂ D₁ D₂ τ' δ := by
  have hsub : Icc B₁.tIn τ' ⊆ Icc B₁.tIn τ := Icc_subset_Icc_right hle
  exact
    { planar :=
        { Xt := fun s hs ↦ h.planar.Xt s (hsub hs)
          Phi := fun s hs t ht ↦ h.planar.Phi s (hsub hs) t (hsub ht)
          Rhat := fun s hs t ht ↦ h.planar.Rhat s (hsub hs) t (hsub ht)
          jTh := fun s hs a b hab ↦ h.planar.jTh s (hsub hs) a b hab
          jU := fun s hs i a b hab ↦ h.planar.jU s (hsub hs) i a b hab
          jOm := fun s hs a b hab ↦ h.planar.jOm s (hsub hs) a b hab }
      xc := fun t ht ↦ h.xc t (hsub ht)
      xcdot := fun t ht ↦ h.xcdot t (hsub ht)
      jTh_hi := fun s hs a b hab ↦ h.jTh_hi s (hsub hs) a b hab }

/-- The regularity package passes to smaller time sets. -/
private theorem reg_FtR_vlip_s_pot_7_aux_pkgMono {I I' : Set ℝ} {K : ℝ → Set R2} {P : Analysis.Pres}
    (h : Evolution.PresPkg I K P)
    (hI : I' ⊆ I) : Evolution.PresPkg I' K P :=
  { fam := fun l q ↦ (h.fam l q).mono hI subset_rfl
    supp := fun l q s hs ↦ h.supp l q s (hI hs)
    clean := fun l hl q s hs x ↦ h.clean l hl q s (hI hs) x }

/-- Size bounds pass to smaller time sets. -/
private theorem reg_FtR_vlip_s_pot_7_aux_sizeMono {I I' : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres}
    (h : Evolution.PresSize I n β P)
    (hI : I' ⊆ I) : Evolution.PresSize I' n β P := fun l q s hs ↦ h l q s (hI hs)

/-- A `PresVDiff` bound gives a `PresDiff` bound `β (t - s)` on `[tIn, t]`. -/
private theorem reg_FtR_vlip_s_pot_7_aux_toDiff {tIn τ s t : ℝ} {n : ℕ} {β : ℝ}
    {P Q : Analysis.Pres}
    (h : PresVDiff tIn τ s n β P Q) (hβ : 0 ≤ β) (hst : s ≤ t) (htτ : t ≤ τ) :
    Evolution.PresDiff (Icc tIn t) n (β * (t - s)) P Q := by
  refine ⟨h.1, fun l q t' ht' ↦
      (h.2 l q t' ⟨ht'.1, ht'.2.trans htτ⟩).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht'.2]) (by linarith)) hβ

/-- `PresVDiff` presentations agree up to time `s`. -/
private theorem reg_FtR_vlip_s_pot_7_aux_eqOfVDiff {tIn τ s : ℝ} {n : ℕ} {β : ℝ}
    {P Q : Analysis.Pres}
    (h : PresVDiff tIn τ s n β P Q) {t : ℝ} (ht : t ∈ Icc tIn τ) (hts : t ≤ s) :
    ∀ (l : ℕ) (q : Fin 2), P.g l q t = Q.g l q t := by
  intro l q
  have h0 := h.2 l q t ht
  rw [max_eq_right (by linarith), mul_zero] at h0
  funext x
  have := Analysis.abs_iterPartial_le_of_cnorm_le le_rfl h0 [] (by simp) x
  have hx : |P.g l q t x - Q.g l q t x| ≤ 0 := by simpa [iteratedPartialDeriv_word] using this
  linarith [abs_nonneg (P.g l q t x - Q.g l q t x), abs_le.mp hx]

/-- Velocity Lipschitz bound for the passed-on error: with the same kinematic data, backgrounds that
agree up to `s` and are `δ`-close, and pieces in `PresVDiff`, the two errors `Ft` differ by at most
`Lc (β (t - s)⁺ + δ)` after `s` and agree before. -/
private theorem reg_FtR_vlip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β' : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D : Evolution.KinData p.M) (τ s : ℝ), τ - B₁.tIn ≤ T →
    B₁.tIn = B₂.tIn →
      B₁.tIn ≤ s → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D τ R γ c r₀ → RegDataR Pr p κc B₂ D τ R γ c r₀ →
      DataAgreeR B₁ B₂ D D s → ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D D τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (β : ℝ), 0 ≤ β →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β' Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 1)) β' Z₂ j →
      LevelsVDiff B₁.tIn τ s (n + (2 * p.M + 1)) β Z₁ Z₂ j →
      ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm n (fun x ↦ (Raw.Def46r.Ft B₁ κc D N Z₁ j).th.g l q t x -
          (Raw.Def46r.Ft B₂ κc D N Z₂ j).th.g l q t x) ≤
          ENNReal.ofReal (Lc * (β * max (t - s) 0 + (if s ≤ t then δ else 0))) ∧
        Analysis.cnorm n (fun x ↦ (Raw.Def46r.Ft B₁ κc D N Z₁ j).om.g l q t x -
          (Raw.Def46r.Ft B₂ κc D N Z₂ j).om.g l q t x) ≤
          ENNReal.ofReal (Lc * (β * max (t - s) 0 + (if s ≤ t then δ else 0))) := by
  obtain ⟨Lf, hLf0, hLf⟩ := reg_Ft_lip g Pr p κc N T R γ c r₀ Lmax j n β'
  refine ⟨Lf, hLf0, ?_⟩
  intro B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl Z₁ Z₂ β hβ hpk₁ hpk₂ hbd hsz₁ hsz₂ hvd l q t ht
  by_cases hst : s ≤ t
  · rw [ite_eq_left hst, max_eq_left (by linarith)]
    have htin : B₁.tIn ≤ t := hs.trans hst
    have hsub : Icc B₁.tIn t ⊆ Icc B₁.tIn τ := Icc_subset_Icc_right ht.2
    have h₁' := reg_FtR_vlip_s_pot_7_aux_regMono h₁ htin ht.2
    have h₂' := reg_FtR_vlip_s_pot_7_aux_regMono h₂ (htIn ▸ htin) ht.2
    have hcl' := reg_FtR_vlip_s_pot_7_aux_closeMono hcl ht.2
    have hT' : t - B₁.tIn ≤ T := by linarith [ht.2]
    have hpk₁' : Evolution.LevelsPkg (Icc B₁.tIn t)
        (Evolution.Raw.seedSupp Pr p B₁.toBackground D) Z₁ j :=
      ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₁.th i hi) hsub,
        fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₁.om i hi) hsub⟩
    have hpk₂' : Evolution.LevelsPkg (Icc B₁.tIn t)
        (Evolution.Raw.seedSupp Pr p B₂.toBackground D) Z₂ j :=
      ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₂.th i hi) hsub,
        fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₂.om i hi) hsub⟩
    have hsz₁' : Evolution.LevelsSize (Icc B₁.tIn t) (n + (2 * p.M + 1)) β' Z₁ j :=
      ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hsz₁.th i hi) hsub,
        fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hsz₁.om i hi) hsub⟩
    have hsz₂' : Evolution.LevelsSize (Icc B₁.tIn t) (n + (2 * p.M + 1)) β' Z₂ j :=
      ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hsz₂.th i hi) hsub,
        fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hsz₂.om i hi) hsub⟩
    have hdf : Evolution.LevelsDiff (Icc B₁.tIn t) (n + (2 * p.M + 1)) (β * (t - s)) Z₁ Z₂ j :=
      ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_toDiff (hvd.th i hi) hβ hst ht.2,
        fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_toDiff (hvd.om i hi) hβ hst ht.2⟩
    have key := hLf B₁ B₂ D D t hT' htIn hA h₁' h₂' δ hδ hcl' Z₁ Z₂ (β * (t - s))
      (mul_nonneg hβ (by linarith)) hpk₁' hpk₂' hbd hsz₁' hsz₂' hdf
    exact ⟨key.1.2 l q t ⟨htin, le_rfl⟩, key.2.2 l q t ⟨htin, le_rfl⟩⟩
  · have hst' : t < s := not_le.mp hst
    rw [ite_eq_right hst, max_eq_right (by linarith), mul_zero, add_zero,
        mul_zero, ENNReal.ofReal_zero]
    obtain ⟨hbg, -, hnode⟩ := hag
    have hts : t ∈ Icc B₁.tIn s := ⟨ht.1, hst'.le⟩
    obtain ⟨hTh, hU, hOm⟩ := hbg.2.2.2 t hts
    obtain ⟨hxc, hxcdot⟩ := hnode t hts
    have hZ : ∀ i, i ≤ j →
        ((Z₁ i).th.L = (Z₂ i).th.L ∧ ∀ (l : ℕ) (q : Fin 2), (Z₁ i).th.g l q t = (Z₂ i).th.g l q t) ∧
        ((Z₁ i).om.L = (Z₂ i).om.L ∧ ∀ (l : ℕ) (q : Fin 2),
          (Z₁ i).om.g l q t = (Z₂ i).om.g l q t) :=
      fun i hi ↦ ⟨⟨(hvd.th i hi).1, reg_FtR_vlip_s_pot_7_aux_eqOfVDiff (hvd.th i hi) ht hst'.le⟩,
        ⟨(hvd.om i hi).1, reg_FtR_vlip_s_pot_7_aux_eqOfVDiff (hvd.om i hi) ht hst'.le⟩⟩
    have hFt := raw_causal_aux_Ft (D := D) (D' := D) κc N j hZ rfl rfl hTh hU hOm hxc hxcdot
    have e1 : (fun x ↦ (Raw.Def46r.Ft B₁ κc D N Z₁ j).th.g l q t x -
        (Raw.Def46r.Ft B₂ κc D N Z₂ j).th.g l q t x) =
        fun _ ↦ (0 : ℝ) := by funext x; rw [hFt.1.2 l q]; simp
    have e2 : (fun x ↦ (Raw.Def46r.Ft B₁ κc D N Z₁ j).om.g l q t x -
        (Raw.Def46r.Ft B₂ κc D N Z₂ j).om.g l q t x) =
        fun _ ↦ (0 : ℝ) := by funext x; rw [hFt.2.2 l q]; simp
    rw [e1, e2, Analysis.cnorm_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Planar data are 0-close to themselves. -/
theorem reg_nextPieceR_vlip_s_pot_7_aux_closeRefl {M : ℕ} (B : Layer.Background)
    (D : Evolution.KinData M) (τ : ℝ) :
    Evolution.DataClose B B D D τ 0 :=
  { Xt := fun s _ ↦ by simp
    Phi := fun s _ t _ ↦ by simp
    Rhat := fun s _ t _ ↦ by simp
    jTh := fun s _ a b _ ↦ by simp
    jU := fun s _ i a b _ ↦ by simp
    jOm := fun s _ a b _ ↦ by simp }

/-- Functions at `C^n` distance 0 are equal. -/
theorem reg_nextPieceR_vlip_s_pot_7_aux_eqOfCnorm {n : ℕ} {f g : R2 → ℝ}
    (h : Analysis.cnorm n (fun x ↦ f x - g x) ≤ ENNReal.ofReal 0) : f = g := by
  funext x
  have := Analysis.abs_iterPartial_le_of_cnorm_le le_rfl h [] (by simp) x
  have hx : |f x - g x| ≤ 0 := by simpa [iteratedPartialDeriv_word] using this
  linarith [abs_nonneg (f x - g x), abs_le.mp hx]

/-- The Duhamel operator applied to two sources that agree up to `s₀` and then differ by `βd` gives
coefficients within `Ld βd (t - s₀)`. -/
private theorem reg_nextPieceR_vlip_s_pot_7_aux_duh (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ Ld : ℝ, 0 ≤ Ld ∧ ∀ (B : Layer.Background) (D : Evolution.KinData p.M) (t s₀ : ℝ),
      t - B.tIn ≤ T →
    B.tIn ≤ s₀ → s₀ ≤ t →
      Evolution.RegData Pr p κ B D t R γ c r₀ → ∀ (H₁ H₂ : Layer.Pres2) (β' βd : ℝ),
        0 ≤ β' → 0 ≤ βd →
      Evolution.PresPkg (Icc B.tIn t) (Evolution.Raw.seedSupp Pr p B D) H₁.th →
      Evolution.PresPkg (Icc B.tIn t) (Evolution.Raw.seedSupp Pr p B D) H₁.om →
      Evolution.PresPkg (Icc B.tIn t) (Evolution.Raw.seedSupp Pr p B D) H₂.th →
      Evolution.PresPkg (Icc B.tIn t) (Evolution.Raw.seedSupp Pr p B D) H₂.om →
      Evolution.PresSize (Icc B.tIn t) (n + 1) β' H₁.th →
      Evolution.PresSize (Icc B.tIn t) (n + 1) β' H₁.om →
      Evolution.PresSize (Icc B.tIn t) (n + 1) β' H₂.th →
      Evolution.PresSize (Icc B.tIn t) (n + 1) β' H₂.om →
      Evolution.PresDiff (Icc B.tIn t) n βd H₁.th H₂.th →
      Evolution.PresDiff (Icc B.tIn t) n βd H₁.om H₂.om →
      (∀ s ∈ Ico B.tIn s₀, (∀ (l' : ℕ) (q : Fin 2), H₁.th.g l' q s = H₂.th.g l' q s) ∧
        ∀ (l' : ℕ) (q : Fin 2), H₁.om.g l' q s = H₂.om.g l' q s) →
      ∀ q : Fin 2,
        Analysis.cnorm n (fun x ↦ (Evolution.Raw.duhamel B κ D N H₁).th.g l q t x -
          (Evolution.Raw.duhamel B κ D N H₂).th.g l q t x) ≤
          ENNReal.ofReal (Ld * βd * (t - s₀)) ∧
        Analysis.cnorm n (fun x ↦ (Evolution.Raw.duhamel B κ D N H₁).om.g l q t x -
          (Evolution.Raw.duhamel B κ D N H₂).om.g l q t x) ≤
          ENNReal.ofReal (Ld * βd * (t - s₀)) := by
  obtain ⟨L₁, hL₁, hlip⟩ := Evolution.reg_solOp_lip Pr p κ N T R γ c r₀ l n
  refine ⟨L₁, hL₁, ?_⟩
  intro B D t s₀ hT hs₀ hst h H₁ H₂ β' βd hβ' hβd hth₁ hom₁ hth₂ hom₂ hs₁ hso₁ hs₂ hso₂ hd hdo hag q
  set I := Icc B.tIn t
  have htin : B.tIn ≤ t := hs₀.trans hst
  have htI : t ∈ I := ⟨htin, le_rfl⟩
  have hF₁ := Evolution.reg_solOp_pkg h N H₁ hth₁ hom₁ l q
  have hF₂ := Evolution.reg_solOp_pkg h N H₂ hth₂ hom₂ l q
  have hb :=
    hlip B B D D t hT rfl rfl h h 0 le_rfl
        (reg_nextPieceR_vlip_s_pot_7_aux_closeRefl B D t) H₁ H₂ β' βd
    hβ' hβd hth₁ hom₁ hth₂ hom₂ hs₁ hso₁ hs₂ hso₂ hd hdo q
  have hpos : 0 ≤ L₁ * βd := mul_nonneg hL₁ hβd
  have eb : L₁ * (βd + β' * 0) = L₁ * βd := by ring
  have hzero : ∀ s ∈ Ico B.tIn s₀, ∀ x,
      (Evolution.Raw.solOp B κ D N s H₁).th.g l q t x -
        (Evolution.Raw.solOp B κ D N s H₂).th.g l q t x = 0 ∧
      (Evolution.Raw.solOp B κ D N s H₁).om.g l q t x - (Evolution.Raw.solOp B κ D N s H₂).om.g l
        q t x = 0 := by
    intro s hs x
    have hP : (H₁.th.L = H₂.th.L ∧ ∀ (l' : ℕ) (q' : Fin 2), H₁.th.g l' q' s = H₂.th.g l' q' s) ∧
        (H₁.om.L = H₂.om.L ∧ ∀ (l' : ℕ) (q' : Fin 2), H₁.om.g l' q' s = H₂.om.g l' q' s) :=
      ⟨⟨hd.1, (hag s hs).1⟩, ⟨hdo.1, (hag s hs).2⟩⟩
    have hc := Evolution.raw_piece_congr_aux_solOp (B := B) (B' := B) κ (D := D)
        (D' := D) N (s := s)
        (t' := t) hP rfl rfl rfl
    rw [hc.1.2 l q, hc.2.2 l q]
    exact ⟨sub_self _, sub_self _⟩
  have hsub2 : Icc s₀ t ×ˢ Icc s₀ t ⊆ I ×ˢ I :=
    prod_mono (Icc_subset_Icc_left hs₀) (Icc_subset_Icc_left hs₀)
  have hsubI : Icc B.tIn t ⊆ I := subset_rfl
  constructor
  · set F : ℝ → ℝ → R2 → ℝ := fun t' s x ↦
      (Evolution.Raw.solOp B κ D N s H₁).th.g l q t' x -
        (Evolution.Raw.solOp B κ D N s H₂).th.g l q t' x
    have hG : Evolution.SmoothFam (I ×ˢ I) univ (fun z x ↦ F z.1 z.2 x) :=
      Evolution.reg_duhamel_pkg_aux_swap (Evolution.smoothFam_sub isOpen_univ hF₁.1 hF₂.1)
    have hbd : ∀ t' ∈ Icc s₀ t, ∀ s ∈ Icc s₀ t', Analysis.cnormOn univ n (F t' s) ≤
        ENNReal.ofReal (L₁ * βd) := by
      intro t' ht' s hs
      rw [Analysis.cnormOn_univ, ← eb]
      exact (hb s ⟨hs₀.trans hs.1, hs.2.trans ht'.2⟩ t' ⟨hs₀.trans ht'.1, ht'.2⟩).1
    have key := Evolution.cnormOn_primitive_le (F := F) hst (hG.mono hsub2 subset_rfl) hpos hbd
        t ⟨hst, le_rfl⟩
    rw [Analysis.cnormOn_univ] at key
    have e : (fun x ↦ (Evolution.Raw.duhamel B κ D N H₁).th.g l q t x -
        (Evolution.Raw.duhamel B κ D N H₂).th.g l q t x) =
        fun x ↦ ∫ s in s₀..t, F t s x := by
      funext x
      have i₁ := Evolution.reg_duhamel_lip_aux_ii hF₁.1 htin hsubI x
      have i₂ := Evolution.reg_duhamel_lip_aux_ii hF₂.1 htin hsubI x
      change (∫ s in B.tIn..t, (Evolution.Raw.solOp B κ D N s H₁).th.g l q t x) -
          (∫ s in B.tIn..t, (Evolution.Raw.solOp B κ D N s H₂).th.g l q t x) = _
      rw [← intervalIntegral.integral_sub i₁ i₂]
      have hii : IntervalIntegrable (fun s ↦ F t s x) volume B.tIn t := i₁.sub i₂
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii.mono_set (by
            rw [uIcc_of_le hs₀, uIcc_of_le htin]; exact Icc_subset_Icc_right hst))
          (hii.mono_set (by rw [uIcc_of_le hst, uIcc_of_le htin]; exact Icc_subset_Icc_left hs₀))]
      have h0 : ∫ s in B.tIn..s₀, F t s x = 0 := by
        rw [intervalIntegral.integral_of_le hs₀, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
            (fun s hs ↦ show F t s x = (fun _ ↦ (0 : ℝ)) s from (hzero s ⟨hs.1.le, hs.2⟩ x).1)]
        simp
      rw [h0, zero_add]
    rw [e]
    refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  · set F : ℝ → ℝ → R2 → ℝ := fun t' s x ↦
      (Evolution.Raw.solOp B κ D N s H₁).om.g l q t' x -
        (Evolution.Raw.solOp B κ D N s H₂).om.g l q t' x
    have hG : Evolution.SmoothFam (I ×ˢ I) univ (fun z x ↦ F z.1 z.2 x) :=
      Evolution.reg_duhamel_pkg_aux_swap (Evolution.smoothFam_sub isOpen_univ hF₁.2.1 hF₂.2.1)
    have hbd : ∀ t' ∈ Icc s₀ t, ∀ s ∈ Icc s₀ t', Analysis.cnormOn univ n (F t' s) ≤
        ENNReal.ofReal (L₁ * βd) := by
      intro t' ht' s hs
      rw [Analysis.cnormOn_univ, ← eb]
      exact (hb s ⟨hs₀.trans hs.1, hs.2.trans ht'.2⟩ t' ⟨hs₀.trans ht'.1, ht'.2⟩).2
    have key := Evolution.cnormOn_primitive_le (F := F) hst (hG.mono hsub2 subset_rfl) hpos hbd
        t ⟨hst, le_rfl⟩
    rw [Analysis.cnormOn_univ] at key
    have e : (fun x ↦ (Evolution.Raw.duhamel B κ D N H₁).om.g l q t x -
        (Evolution.Raw.duhamel B κ D N H₂).om.g l q t x) =
        fun x ↦ ∫ s in s₀..t, F t s x := by
      funext x
      have i₁ := Evolution.reg_duhamel_lip_aux_ii hF₁.2.1 htin hsubI x
      have i₂ := Evolution.reg_duhamel_lip_aux_ii hF₂.2.1 htin hsubI x
      change (∫ s in B.tIn..t, (Evolution.Raw.solOp B κ D N s H₁).om.g l q t x) -
          (∫ s in B.tIn..t, (Evolution.Raw.solOp B κ D N s H₂).om.g l q t x) = _
      rw [← intervalIntegral.integral_sub i₁ i₂]
      have hii : IntervalIntegrable (fun s ↦ F t s x) volume B.tIn t := i₁.sub i₂
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii.mono_set (by
            rw [uIcc_of_le hs₀, uIcc_of_le htin]; exact Icc_subset_Icc_right hst))
          (hii.mono_set (by rw [uIcc_of_le hst, uIcc_of_le htin]; exact Icc_subset_Icc_left hs₀))]
      have h0 : ∫ s in B.tIn..s₀, F t s x = 0 := by
        rw [intervalIntegral.integral_of_le hs₀, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
            (fun s hs ↦ show F t s x = (fun _ ↦ (0 : ℝ)) s from (hzero s ⟨hs.1.le, hs.2⟩ x).2)]
        simp
      rw [h0, zero_add]
    rw [e]
    refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

/-- Velocity Lipschitz bound for the next Duhamel piece in the sense of `PresVDiff`, with rate
`Lc (β + δ)`. -/
private theorem reg_nextPieceR_vlip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β' : ℝ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D : Evolution.KinData p.M) (τ s : ℝ), τ - B₁.tIn ≤ T →
    B₁.tIn = B₂.tIn →
      B₁.tIn ≤ s → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D τ R γ c r₀ → RegDataR Pr p κc B₂ D τ R γ c r₀ →
      DataAgreeR B₁ B₂ D D s → ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D D τ δ →
      ∀ (Z₁ Z₂ : ℕ → Layer.Pres2) (β : ℝ), 0 ≤ β →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D) Z₁ j →
      Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D) Z₂ j →
      Evolution.LevelsBand Lmax Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) β' Z₁ j →
      Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) β' Z₂ j →
      LevelsVDiff B₁.tIn τ s (n + (2 * p.M + 1)) β Z₁ Z₂ j →
      PresVDiff B₁.tIn τ s n (Lc * (β + δ)) (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).th
        (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).th ∧
      PresVDiff B₁.tIn τ s n (Lc * (β + δ)) (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).om
        (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).om := by
  classical
  obtain ⟨C₁, hC₁, hsz⟩ := reg_Ft_size g Pr p κc N T R γ c r₀ Lmax j (n + 1) β'
  obtain ⟨Lf, hLf0, hLf⟩ := reg_FtR_vlip g Pr p κc N T R γ c r₀ Lmax j n β'
  choose Ld hLd0 hLd using fun l : ℕ ↦ reg_nextPieceR_vlip_s_pot_7_aux_duh Pr p κc N T R γ c r₀ l n
  have hSL0 : 0 ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Ld l := Finset.sum_nonneg fun l _ ↦ hLd0 l
  refine ⟨(∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * Lf * max T 1,
    mul_nonneg (mul_nonneg hSL0 hLf0) (zero_le_one.trans (le_max_right _ _)), ?_⟩
  intro B₁ B₂ D τ s₀ hT htIn hs₀ hA h₁ h₂ hag δ hδ hcl Z₁ Z₂ β hβ hpk₁ hpk₂ hbd hS₁ hS₂ hvd
  have htIn' : B₁.toBackground.tIn = B₂.toBackground.tIn := htIn
  have hν : B₁.toBackground.nu κc N = B₂.toBackground.nu κc N := by
    unfold Layer.Background.nu; rw [show B₁.toBackground.Aflat = B₂.toBackground.Aflat from hA]
  have eS : Evolution.Raw.seedSupp Pr p B₂.toBackground D =
      Evolution.Raw.seedSupp Pr p B₁.toBackground D := by
    funext t'; simp only [Evolution.Raw.seedSupp, show B₂.toBackground.tIn =
        B₁.toBackground.tIn from htIn.symm]
  have hτ : B₁.tIn ≤ τ := h₁.planar.tIn_le
  have hB₂ : Evolution.LevelsBand Lmax Z₂ j :=
    ⟨fun i hi ↦ (hvd.th i hi).1 ▸ hbd.th i hi, fun i hi ↦ (hvd.om i hi).1 ▸ hbd.om i hi⟩
  have le1 : n + (2 * p.M + 1) ≤ n + (2 * p.M + 2) := by omega
  have hft := hLf B₁ B₂ D τ s₀ hT htIn hs₀ hA h₁ h₂ hag δ hδ hcl Z₁ Z₂ β hβ hpk₁ hpk₂ hbd
    (Evolution.reg_aux_levelsSize_order le1 hS₁) (Evolution.reg_aux_levelsSize_order le1 hS₂) hvd
  obtain ⟨hbg, -, hnode⟩ := hag
  have htinI : B₁.tIn ∈ Icc B₁.tIn τ := ⟨le_rfl, hτ⟩
  have htins : B₁.tIn ∈ Icc B₁.tIn s₀ := ⟨le_rfl, hs₀⟩
  obtain ⟨hTh, hU, hOm⟩ := hbg.2.2.2 B₁.tIn htins
  obtain ⟨hxc, hxcdot⟩ := hnode B₁.tIn htins
  have hzero_at : ∀ {P Q : Analysis.Pres}, PresVDiff B₁.tIn τ s₀ (n + (2 * p.M + 1)) β P Q →
      ∀ (l : ℕ) (q : Fin 2), P.g l q B₁.tIn = Q.g l q B₁.tIn := by
    intro P Q h l q
    have h0 := h.2 l q B₁.tIn htinI
    rw [max_eq_right (by linarith), mul_zero] at h0
    exact reg_nextPieceR_vlip_s_pot_7_aux_eqOfCnorm h0
  have hZtin : ∀ i, i ≤ j →
      ((Z₁ i).th.L = (Z₂ i).th.L ∧ ∀ (l : ℕ) (q : Fin 2), (Z₁ i).th.g l q B₁.tIn =
        (Z₂ i).th.g l q B₁.tIn) ∧
      ((Z₁ i).om.L = (Z₂ i).om.L ∧ ∀ (l : ℕ) (q : Fin 2), (Z₁ i).om.g l q B₁.tIn =
        (Z₂ i).om.g l q B₁.tIn) :=
    fun i hi ↦ ⟨⟨(hvd.th i hi).1, hzero_at (hvd.th i hi)⟩,
      ⟨(hvd.om i hi).1, hzero_at (hvd.om i hi)⟩⟩
  have hFtL := raw_causal_aux_Ft (D := D) (D' := D) κc N j hZtin rfl rfl hTh hU hOm hxc hxcdot
  have key : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B₁.tIn τ,
      Analysis.cnorm n (fun x ↦ (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).th.g l q t x -
          (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).th.g l q t x) ≤
        ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * Lf * max T 1 *
          (β + δ) * max (t - s₀) 0) ∧
      Analysis.cnorm n (fun x ↦ (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).om.g l q t x -
          (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).om.g l q t x) ≤
        ENNReal.ofReal ((∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * Lf * max T 1 *
          (β + δ) * max (t - s₀) 0) := by
    intro l q t ht
    by_cases hl : l ≤ 2 * Lmax
    · have htin : B₁.tIn ≤ t := ht.1
      have hsub : Icc B₁.tIn t ⊆ Icc B₁.tIn τ := Icc_subset_Icc_right ht.2
      have h₁' := reg_FtR_vlip_s_pot_7_aux_regMono h₁ htin ht.2
      have h₂' := reg_FtR_vlip_s_pot_7_aux_regMono h₂ (htIn ▸ htin) ht.2
      have hT' : t - B₁.tIn ≤ T := by linarith [ht.2]
      have eI : Icc B₂.tIn t = Icc B₁.tIn t := by rw [htIn]
      have hpk₁' : Evolution.LevelsPkg (Icc B₁.tIn t)
          (Evolution.Raw.seedSupp Pr p B₁.toBackground D) Z₁ j :=
        ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₁.th i hi) hsub,
          fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₁.om i hi) hsub⟩
      have hpk₂' : Evolution.LevelsPkg (Icc B₂.tIn t)
          (Evolution.Raw.seedSupp Pr p B₂.toBackground D) Z₂ j := by
        rw [eI]
        exact ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₂.th i hi) hsub,
          fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_pkgMono (hpk₂.om i hi) hsub⟩
      have eo : n + 1 + (2 * p.M + 1) = n + (2 * p.M + 2) := by ring
      have hS₁' : Evolution.LevelsSize (Icc B₁.tIn t) (n + 1 + (2 * p.M + 1)) β' Z₁ j := by
        rw [eo]
        exact ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hS₁.th i hi) hsub,
          fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hS₁.om i hi) hsub⟩
      have hS₂' : Evolution.LevelsSize (Icc B₂.tIn t) (n + 1 + (2 * p.M + 1)) β' Z₂ j := by
        rw [eo, eI]
        exact ⟨fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hS₂.th i hi) hsub,
          fun i hi ↦ reg_FtR_vlip_s_pot_7_aux_sizeMono (hS₂.om i hi) hsub⟩
      have hF₁ := reg_Ft_pkg h₁' N hpk₁'
      have hF₂ := reg_Ft_pkg h₂' N hpk₂'
      rw [eI, eS] at hF₂
      have sz₁ := hsz B₁ D t hT' h₁' Z₁ hpk₁' hbd hS₁'
      have sz₂ := hsz B₂ D t (htIn ▸ hT') h₂' Z₂ hpk₂' hB₂ hS₂'
      rw [eI] at sz₂
      set m : ℝ := max (t - s₀) 0 with hm
      have hm0 : 0 ≤ m := le_max_right _ _
      have hmT : m ≤ max T 1 :=
        max_le ((by linarith [hs₀, ht.2] : t - s₀ ≤ T).trans (le_max_left _ _))
        (zero_le_one.trans (le_max_right _ _))
      set βd : ℝ := Lf * (β * m + δ)
      have hβd0 : 0 ≤ βd := mul_nonneg hLf0 (add_nonneg (mul_nonneg hβ hm0) hδ)
      have hmono : ∀ t' ∈ Icc B₁.tIn t,
          Lf * (β * max (t' - s₀) 0 + (if s₀ ≤ t' then δ else 0)) ≤ βd := by
        intro t' ht'
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hβ) ?_) hLf0
        · exact max_le_max (by linarith [ht'.2]) le_rfl
        · split_ifs <;> linarith
      have hdth : Evolution.PresDiff (Icc B₁.tIn t) n βd (Raw.Def46r.Ft B₁ κc D N Z₁ j).th
          (Raw.Def46r.Ft B₂ κc D N Z₂ j).th :=
        ⟨hFtL.1.1, fun l' q' t' ht' ↦
          ((hft l' q' t' (hsub ht')).1).trans (ENNReal.ofReal_le_ofReal (hmono t' ht'))⟩
      have hdom : Evolution.PresDiff (Icc B₁.tIn t) n βd (Raw.Def46r.Ft B₁ κc D N Z₁ j).om
          (Raw.Def46r.Ft B₂ κc D N Z₂ j).om :=
        ⟨hFtL.2.1, fun l' q' t' ht' ↦
          ((hft l' q' t' (hsub ht')).2).trans (ENNReal.ofReal_le_ofReal (hmono t' ht'))⟩
      set s₁ : ℝ := min s₀ t with hs₁
      have hs₁in : B₁.tIn ≤ s₁ := le_min hs₀ htin
      have hs₁t : s₁ ≤ t := min_le_right _ _
      have hts₁ : t - s₁ = m := by
        rcases le_total s₀ t with hh | hh
        · rw [hs₁, min_eq_left hh, hm, max_eq_left (by linarith)]
        · rw [hs₁, min_eq_right hh, hm, max_eq_right (by linarith), sub_self]
      have hagree : ∀ s' ∈ Ico B₁.tIn s₁,
          (∀ (l' : ℕ) (q' : Fin 2), (Layer.Pres2.neg (Raw.Def46r.Ft B₁ κc D N Z₁ j)).th.g l' q' s' =
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j)).th.g l' q' s') ∧
          ∀ (l' : ℕ) (q' : Fin 2), (Layer.Pres2.neg (Raw.Def46r.Ft B₁ κc D N Z₁ j)).om.g l' q' s' =
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j)).om.g l' q' s' := by
        intro s' hs'
        have hs'τ : s' ∈ Icc B₁.tIn τ := ⟨hs'.1, (hs'.2.le.trans hs₁t).trans ht.2⟩
        have hlt : s' < s₀ := lt_of_lt_of_le hs'.2 (min_le_left _ _)
        constructor
        · intro l' q'
          have h0 := (hft l' q' s' hs'τ).1
          rw [ite_eq_right (not_le.mpr hlt), max_eq_right (by linarith),
              mul_zero, add_zero, mul_zero] at h0
          have := reg_nextPieceR_vlip_s_pot_7_aux_eqOfCnorm h0
          change -(Raw.Def46r.Ft B₁ κc D N Z₁ j).th.g l' q' s' =
              -(Raw.Def46r.Ft B₂ κc D N Z₂ j).th.g l' q' s'
          rw [this]
        · intro l' q'
          have h0 := (hft l' q' s' hs'τ).2
          rw [ite_eq_right (not_le.mpr hlt), max_eq_right (by linarith),
              mul_zero, add_zero, mul_zero] at h0
          have := reg_nextPieceR_vlip_s_pot_7_aux_eqOfCnorm h0
          change -(Raw.Def46r.Ft B₁ κc D N Z₁ j).om.g l' q' s' =
              -(Raw.Def46r.Ft B₂ κc D N Z₂ j).om.g l' q' s'
          rw [this]
      have hb := hLd l B₁.toBackground D t s₁ hT' hs₁in hs₁t h₁'.planar
        (Layer.Pres2.neg (Raw.Def46r.Ft B₁ κc D N Z₁ j))
          (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j)) C₁ βd hC₁ hβd0
        (Evolution.reg_neg_pkg hF₁.1) (Evolution.reg_neg_pkg hF₁.2) (Evolution.reg_neg_pkg hF₂.1)
          (Evolution.reg_neg_pkg hF₂.2)
        (Evolution.reg_neg_size sz₁.1) (Evolution.reg_neg_size sz₁.2) (Evolution.reg_neg_size sz₂.1)
          (Evolution.reg_neg_size sz₂.2)
        (Evolution.reg_neg_lip hdth) (Evolution.reg_neg_lip hdom) hagree q
      rw [hts₁] at hb
      have hsol :
          ∀ s',
          (Evolution.Raw.solOp B₂.toBackground κc D N s'
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).th.g l q t =
            (Evolution.Raw.solOp B₁.toBackground κc D N s'
              (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).th.g l q t ∧
          (Evolution.Raw.solOp B₂.toBackground κc D N s'
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).om.g l q t =
            (Evolution.Raw.solOp B₁.toBackground κc D N s'
              (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).om.g l q t := by
        intro s'
        have hc := Evolution.raw_piece_congr_aux_solOp (B := B₂.toBackground)
            (B' := B₁.toBackground) κc (D := D) (D' := D) N
          (s := s') (t' := t) (P := Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))
          (P' := Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j)) ⟨⟨rfl, fun _ _ ↦ rfl⟩,
            ⟨rfl, fun _ _ ↦ rfl⟩⟩ rfl rfl hν.symm
        exact ⟨hc.1.2 l q, hc.2.2 l q⟩
      have e2th : (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).th.g l q t =
          (Evolution.Raw.duhamel B₁.toBackground κc D N
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).th.g
            l q t := by
        funext x
        change (∫ s' in B₂.toBackground.tIn..t, (Evolution.Raw.solOp B₂.toBackground κc D N s'
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).th.g l q t x) =
          ∫ s' in B₁.toBackground.tIn..t, (Evolution.Raw.solOp B₁.toBackground κc D N s'
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).th.g l q t x
        rw [← htIn']
        exact intervalIntegral.integral_congr fun s' _ ↦ congrFun (hsol s').1 x
      have e2om : (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).om.g l q t =
          (Evolution.Raw.duhamel B₁.toBackground κc D N
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).om.g
            l q t := by
        funext x
        change (∫ s' in B₂.toBackground.tIn..t, (Evolution.Raw.solOp B₂.toBackground κc D N s'
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).om.g l q t x) =
          ∫ s' in B₁.toBackground.tIn..t, (Evolution.Raw.solOp B₁.toBackground κc D N s'
            (Layer.Pres2.neg (Raw.Def46r.Ft B₂ κc D N Z₂ j))).om.g l q t x
        rw [← htIn']
        exact intervalIntegral.integral_congr fun s' _ ↦ congrFun (hsol s').2 x
      have e1th : (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).th.g l q t =
          (Evolution.Raw.duhamel B₁.toBackground κc D N
            (Layer.Pres2.neg (Raw.Def46r.Ft B₁ κc D N Z₁ j))).th.g
            l q t := rfl
      have e1om : (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).om.g l q t =
          (Evolution.Raw.duhamel B₁.toBackground κc D N
            (Layer.Pres2.neg (Raw.Def46r.Ft B₁ κc D N Z₁ j))).om.g
            l q t := rfl
      have hbound : Ld l * βd * m ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) * Lf * max T 1 *
          (β + δ) * m := by
        have a2 : Ld l ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Ld l :=
          Finset.single_le_sum (fun l _ ↦ hLd0 l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
        have a1 : β * m + δ ≤ max T 1 * (β + δ) := by
          have h1 : δ ≤ max T 1 * δ := le_mul_of_one_le_left hδ (le_max_right _ _)
          have h2 : β * m ≤ β * max T 1 := mul_le_mul_of_nonneg_left hmT hβ
          calc β * m + δ ≤ β * max T 1 + max T 1 * δ := add_le_add h2 h1
            _ = max T 1 * (β + δ) := by ring
        have a3 : Ld l * βd ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) *
            (Lf * (max T 1 * (β + δ))) :=
          mul_le_mul a2 (mul_le_mul_of_nonneg_left a1 hLf0) hβd0 hSL0
        calc Ld l * βd * m ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Ld l) *
              (Lf * (max T 1 * (β + δ))) * m :=
              mul_le_mul_of_nonneg_right a3 hm0
          _ = _ := by ring
      simp only [e1th, e1om, e2th, e2om]
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hbound),
          hb.2.trans (ENNReal.ofReal_le_ofReal hbound)⟩
    · have hl' : 2 * Lmax < l := not_le.mp hl
      have ht₂ : t ∈ Icc B₂.tIn τ := htIn ▸ ht
      have hnp₁ := reg_nextPiece_pkg h₁ N hpk₁
      have hnp₂ := reg_nextPiece_pkg h₂ N (Evolution.reg_aux_levelsPkg_era htIn' hpk₂)
      have hnb₁ := reg_nextPiece_band B₁ κc D N hbd
      have hnb₂ := reg_nextPiece_band B₂ κc D N hB₂
      have e1 : (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).th.g l q t = fun _ ↦ 0 :=
        funext (hnp₁.1.clean l (lt_of_le_of_lt hnb₁.1 hl') q t ht)
      have e2 : (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).om.g l q t = fun _ ↦ 0 :=
        funext (hnp₁.2.clean l (lt_of_le_of_lt hnb₁.2 hl') q t ht)
      have e3 : (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).th.g l q t = fun _ ↦ 0 :=
        funext (hnp₂.1.clean l (lt_of_le_of_lt hnb₂.1 hl') q t ht₂)
      have e4 : (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).om.g l q t = fun _ ↦ 0 :=
        funext (hnp₂.2.clean l (lt_of_le_of_lt hnb₂.2 hl') q t ht₂)
      simp only [e1, e2, e3, e4, sub_zero, Analysis.cnorm_zero]
      exact ⟨bot_le, bot_le⟩
  have eL : (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).th.L =
      (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).th.L ∧
      (Raw.Def46r.nextPiece B₁ κc D N Z₁ j).om.L = (Raw.Def46r.nextPiece B₂ κc D N Z₂ j).om.L := by
    simp only [Raw.Def46r.nextPiece, Evolution.Raw.duhamel, Layer.Pres2.neg, Analysis.Pres.neg]
    rw [hFtL.1.1, hFtL.2.1]
    exact ⟨rfl, rfl⟩
  exact ⟨⟨eL.1, fun l q t ht ↦ (key l q t ht).1⟩, ⟨eL.2, fun l q t ht ↦ (key l q t ht).2⟩⟩

/-- `PresVDiff` is monotone in the rate. -/
private theorem reg_pieceFamR_vlip_s_pot_7_aux_mono {tIn τ s : ℝ} {n : ℕ} {β β' : ℝ}
    {P Q : Analysis.Pres}
    (h : PresVDiff tIn τ s n β P Q) (hle : β ≤ β') : PresVDiff tIn τ s n β' P Q :=
  ⟨h.1, fun l q t ht ↦ (h.2 l q t ht).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (le_max_right _ _)))⟩

/-- The zero presentation is `PresVDiff` to itself. -/
private theorem reg_pieceFamR_vlip_s_pot_7_aux_zero (tIn τ s : ℝ) (n : ℕ) (β : ℝ) :
    PresVDiff tIn τ s n β Analysis.Pres.zero Analysis.Pres.zero := by
  refine ⟨rfl, fun l q t _ ↦ ?_⟩
  have : (fun x : R2 ↦ Analysis.Pres.zero.g l q t x - Analysis.Pres.zero.g l q t x) =
      fun _ ↦ (0 : ℝ) := by
    norm_num
  rw [this, Analysis.cnorm_zero]
  exact bot_le

/-- Equal presentations are `PresVDiff` for every rate. -/
private theorem reg_pieceFamR_vlip_s_pot_7_aux_eq (tIn τ s : ℝ) (n : ℕ) (β : ℝ)
    {P Q : Analysis.Pres}
    (hL : P.L = Q.L) (hg : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc tIn τ, P.g l q t = Q.g l q t) :
    PresVDiff tIn τ s n β P Q := by
  refine ⟨hL, fun l q t ht ↦ ?_⟩
  have : (fun x : R2 ↦ P.g l q t x - Q.g l q t x) = fun _ ↦ (0 : ℝ) := by grind
  rw [this, Analysis.cnorm_zero]
  exact bot_le

/-- Velocity Lipschitz bound for every piece: backgrounds that agree up to `s` and are `δ`-close
give pieces in `PresVDiff` with rate `Lc δ`. -/
private theorem reg_pieceFamR_vlip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (j n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B₁ B₂ : BgR g) (D : Evolution.KinData p.M) (τ s : ℝ), τ - B₁.tIn ≤ T →
    B₁.tIn = B₂.tIn →
      B₁.tIn ≤ s → B₁.Aflat = B₂.Aflat →
      RegDataR Pr p κc B₁ D τ R γ c r₀ → RegDataR Pr p κc B₂ D τ R γ c r₀ →
      DataAgreeR B₁ B₂ D D s → ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D D τ δ → ∀ i : ℕ, i ≤ j →
      PresVDiff B₁.tIn τ s n (Lc * δ) (Raw.pieceFam Pr p B₁ κc D Nprev j i).th
        (Raw.pieceFam Pr p B₂ κc D Nprev j i).th ∧
      PresVDiff B₁.tIn τ s n (Lc * δ) (Raw.pieceFam Pr p B₁ κc D Nprev j i).om
        (Raw.pieceFam Pr p B₂ κc D Nprev j i).om := by
  induction j generalizing n with
  | zero =>
    refine ⟨0, le_rfl, fun B₁ B₂ D τ s _ _ _ _ _ _ _ δ _ _ i _ ↦ ?_⟩
    simp only [Raw.pieceFam]
    exact ⟨reg_pieceFamR_vlip_s_pot_7_aux_zero _ _ _ _ _,
      reg_pieceFamR_vlip_s_pot_7_aux_zero _ _ _ _ _⟩
  | succ j ih =>
    obtain ⟨Lb, hLb⟩ := reg_pieceFamR_band Pr p j
    obtain ⟨L₀, hL₀, hL₀s⟩ := ih n
    obtain ⟨L₁, hL₁, hL₁s⟩ := ih (n + (2 * p.M + 1))
    obtain ⟨C₂, -, hC₂s⟩ := reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j (n + (2 * p.M + 2))
    obtain ⟨Ln, _, hLns⟩ := reg_nextPieceR_vlip g Pr p κc p.N T R γ c r₀ Lb j n C₂
    refine ⟨max L₀ (Ln * (L₁ + 1)), le_max_of_le_left hL₀,
      fun B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl i _ ↦ ?_⟩
    have hT₂ : τ - B₂.tIn ≤ T := htIn ▸ hT
    have eI : Icc B₂.tIn τ = Icc B₁.tIn τ := by rw [htIn]
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · have hd := hL₀s B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl i h1
      exact ⟨reg_pieceFamR_vlip_s_pot_7_aux_mono hd.1
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ),
        reg_pieceFamR_vlip_s_pot_7_aux_mono hd.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)⟩
    · have htIn' : B₁.toBackground.tIn = B₂.toBackground.tIn := htIn
      have hν : B₁.toBackground.nu κc p.N = B₂.toBackground.nu κc p.N := by
        unfold Layer.Background.nu; rw [show B₁.toBackground.Aflat = B₂.toBackground.Aflat from hA]
      have hmp : ∀ t', ((Raw.mainPiece Pr p B₁ κc D Nprev).th.L =
          (Raw.mainPiece Pr p B₂ κc D Nprev).th.L ∧
            ∀ (l : ℕ) (q : Fin 2), (Raw.mainPiece Pr p B₁ κc D Nprev).th.g l q t' =
              (Raw.mainPiece Pr p B₂ κc D Nprev).th.g l q t') ∧
          ((Raw.mainPiece Pr p B₁ κc D Nprev).om.L = (Raw.mainPiece Pr p B₂ κc D Nprev).om.L ∧
            ∀ (l : ℕ) (q : Fin 2), (Raw.mainPiece Pr p B₁ κc D Nprev).om.g l q t' =
              (Raw.mainPiece Pr p B₂ κc D Nprev).om.g l q t') := fun t' ↦
        Evolution.raw_piece_congr_aux_mainPiece Pr p (B := B₁.toBackground)
          (B' := B₂.toBackground) κc
          (D := D) (D' := D) Nprev (t' := t') htIn' rfl rfl hν
      exact ⟨reg_pieceFamR_vlip_s_pot_7_aux_eq _ _ _ _ _ (hmp B₁.tIn).1.1
          (fun l q t _ ↦ (hmp t).1.2 l q),
        reg_pieceFamR_vlip_s_pot_7_aux_eq _ _ _ _ _ (hmp B₁.tIn).2.1
          (fun l q t _ ↦ (hmp t).2.2 l q)⟩
    · have hpk₁ : Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₁.toBackground D)
          (Raw.pieceFam Pr p B₁ κc D Nprev j) j :=
        ⟨fun i _ ↦ (reg_pieceFamR_pkg h₁ Nprev j i).1, fun i _ ↦ (reg_pieceFamR_pkg h₁ Nprev j i).2⟩
      have hpk₂ : Evolution.LevelsPkg (Icc B₁.tIn τ) (Evolution.Raw.seedSupp Pr p B₂.toBackground D)
          (Raw.pieceFam Pr p B₂ κc D Nprev j) j :=
        eI ▸ ⟨fun i _ ↦ (reg_pieceFamR_pkg h₂ Nprev j i).1, fun i _ ↦
          (reg_pieceFamR_pkg h₂ Nprev j i).2⟩
      have hsz₂ : Evolution.LevelsSize (Icc B₁.tIn τ) (n + (2 * p.M + 2)) C₂
          (Raw.pieceFam Pr p B₂ κc D Nprev j) j :=
        eI ▸ ⟨fun i hi ↦ (hC₂s B₂ D τ hT₂ h₂ i hi).1, fun i hi ↦ (hC₂s B₂ D τ hT₂ h₂ i hi).2⟩
      have hd := hLns B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl
          (Raw.pieceFam Pr p B₁ κc D Nprev j)
        (Raw.pieceFam Pr p B₂ κc D Nprev j) (L₁ * δ) (mul_nonneg hL₁ hδ) hpk₁ hpk₂
        ⟨fun i _ ↦ (hLb g κc B₁ D Nprev i).1, fun i _ ↦ (hLb g κc B₁ D Nprev i).2⟩
        ⟨fun i hi ↦ (hC₂s B₁ D τ hT h₁ i hi).1, fun i hi ↦ (hC₂s B₁ D τ hT h₁ i hi).2⟩ hsz₂
        ⟨fun i hi ↦ (hL₁s B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl i hi).1,
          fun i hi ↦ (hL₁s B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl i hi).2⟩
      have hle : Ln * (L₁ * δ + δ) ≤ max L₀ (Ln * (L₁ + 1)) * δ := by
        have : Ln * (L₁ * δ + δ) = Ln * (L₁ + 1) * δ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
      exact ⟨reg_pieceFamR_vlip_s_pot_7_aux_mono hd.1 hle,
          reg_pieceFamR_vlip_s_pot_7_aux_mono hd.2 hle⟩
    · exact ⟨reg_pieceFamR_vlip_s_pot_7_aux_zero _ _ _ _ _,
        reg_pieceFamR_vlip_s_pot_7_aux_zero _ _ _ _ _⟩

/-- A `PresVDiff` bound gives a `PresDiff` bound `β (τ - s)` on `[tIn, τ]`. -/
private theorem reg_layerR_vlip_s_pot_7_aux_toDiff {tIn τ s : ℝ} {n : ℕ} {β : ℝ}
    {P Q : Analysis.Pres}
    (h : PresVDiff tIn τ s n β P Q) (hβ : 0 ≤ β) (hst : s ≤ τ) :
    Evolution.PresDiff (Icc tIn τ) n (β * (τ - s)) P Q := by
  refine ⟨h.1, fun l q t' ht' ↦ (h.2 l q t' ht').trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht'.2]) (by linarith)) hβ

/-- The layer swirl and vorticity pieces of the two layers differ in `C^n` by at most
`Ls (t - s) δ`. -/
private theorem reg_layerR_vlip_s_pot_7_aux_sums (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ Ls : ℝ, 0 ≤ Ls ∧ ∀ (B₁ B₂ : BgR g) (D : Evolution.KinData p.M) (τ s : ℝ), τ - B₁.tIn ≤ T →
    B₁.tIn = B₂.tIn → B₁.tIn ≤ s →
      B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D τ R γ c r₀ → RegDataR Pr p κc B₂ D τ R γ c r₀ →
      DataAgreeR B₁ B₂ D D s → ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D D τ δ → ∀ t ∈ Icc s τ,
        Analysis.cnorm n (fun x ↦ Raw.GamLayer Pr p B₁ κc D Nprev t x -
          Raw.GamLayer Pr p B₂ κc D Nprev t x) ≤
            ENNReal.ofReal (Ls * (t - s) * δ) ∧
        Analysis.cnorm n (fun x ↦ Raw.omPieces Pr p B₁ κc D Nprev t x -
          Raw.omPieces Pr p B₂ κc D Nprev t x) ≤
            ENNReal.ofReal (Ls * (t - s) * δ) := by
  classical
  choose Lb hLb using fun j ↦ reg_pieceFamR_band Pr p j
  choose Cp hCp0 hCp using fun j ↦ reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j n
  choose Lp hLp0 hLp using fun j ↦ reg_pieceFamR_vlip g Pr p κc Nprev T R γ c r₀ j n
  choose Lr hLr0 hLr using fun j ↦ Evolution.reg_realTh_lip Pr p κc p.N T R γ c r₀ (Lb j) n
  choose Lo hLo0 hLo using fun j ↦ Evolution.reg_realOm_lip Pr p κc p.N T R γ c r₀ (Lb j) n
  refine ⟨∑ j ∈ Finset.range (p.M + 1), (Lr j + Lo j) * Lp j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (add_nonneg (hLr0 j) (hLo0 j)) (hLp0 j), ?_⟩
  intro B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl t ht
  have htin : B₁.tIn ≤ t := hs.trans ht.1
  have hts : 0 ≤ t - s := by linarith [ht.1]
  have h₁' := reg_FtR_vlip_s_pot_7_aux_regMono h₁ htin ht.2
  have h₂' := reg_FtR_vlip_s_pot_7_aux_regMono h₂ (htIn ▸ htin) ht.2
  have hcl' := reg_FtR_vlip_s_pot_7_aux_closeMono hcl ht.2
  have hT' : t - B₁.tIn ≤ T := by linarith [ht.2]
  have htI : t ∈ Icc B₁.tIn t := ⟨htin, le_rfl⟩
  have eI : Icc B₂.tIn t = Icc B₁.tIn t := by rw [htIn]
  have eS : Evolution.Raw.seedSupp Pr p B₂.toBackground D =
      Evolution.Raw.seedSupp Pr p B₁.toBackground D := by
    funext t'; simp only [Evolution.Raw.seedSupp, show B₂.toBackground.tIn =
        B₁.toBackground.tIn from htIn.symm]
  have hrefl := reg_nextPieceR_vlip_s_pot_7_aux_closeRefl B₁.toBackground D t
  have hpk₁ : ∀ j, Evolution.PresPkg (Icc B₁.tIn t) (Evolution.Raw.seedSupp Pr p B₁.toBackground D)
      (Raw.piece Pr p B₁ κc D Nprev j).th ∧
      Evolution.PresPkg (Icc B₁.tIn t) (Evolution.Raw.seedSupp Pr p B₁.toBackground D)
        (Raw.piece Pr p B₁ κc D Nprev j).om :=
    fun j ↦ reg_pieceFamR_pkg h₁' Nprev j j
  have hpk₂ : ∀ j, Evolution.PresPkg (Icc B₁.tIn t) (Evolution.Raw.seedSupp Pr p B₁.toBackground D)
      (Raw.piece Pr p B₂ κc D Nprev j).th ∧
      Evolution.PresPkg (Icc B₁.tIn t) (Evolution.Raw.seedSupp Pr p B₁.toBackground D)
        (Raw.piece Pr p B₂ κc D Nprev j).om :=
    fun j ↦ by rw [← eI, ← eS]; exact reg_pieceFamR_pkg h₂' Nprev j j
  have hsz₁ : ∀ j, Evolution.PresSize (Icc B₁.tIn t) n (Cp j) (Raw.piece Pr p B₁ κc D Nprev j).th ∧
      Evolution.PresSize (Icc B₁.tIn t) n (Cp j) (Raw.piece Pr p B₁ κc D Nprev j).om :=
    fun j ↦ hCp j B₁ D t hT' h₁' j le_rfl
  have hsz₂ : ∀ j, Evolution.PresSize (Icc B₁.tIn t) n (Cp j) (Raw.piece Pr p B₂ κc D Nprev j).th ∧
      Evolution.PresSize (Icc B₁.tIn t) n (Cp j) (Raw.piece Pr p B₂ κc D Nprev j).om :=
    fun j ↦ by rw [← eI]; exact hCp j B₂ D t (htIn ▸ hT') h₂' j le_rfl
  have hpd : ∀ j, Evolution.PresDiff (Icc B₁.tIn t) n (Lp j * δ * (t - s))
      (Raw.piece Pr p B₁ κc D Nprev j).th
        (Raw.piece Pr p B₂ κc D Nprev j).th ∧
      Evolution.PresDiff (Icc B₁.tIn t) n (Lp j * δ * (t - s)) (Raw.piece Pr p B₁ κc D Nprev j).om
        (Raw.piece Pr p B₂ κc D Nprev j).om := by
    intro j
    have hv := hLp j B₁ B₂ D t s hT' htIn hs hA h₁' h₂' hag δ hδ hcl' j le_rfl
    exact ⟨reg_layerR_vlip_s_pot_7_aux_toDiff hv.1 (mul_nonneg (hLp0 j) hδ) ht.1,
      reg_layerR_vlip_s_pot_7_aux_toDiff hv.2 (mul_nonneg (hLp0 j) hδ) ht.1⟩
  have hkeyΓ : ∀ j, Analysis.cnorm n (fun x ↦
      Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B₁ κc D Nprev j) t x -
      Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B₂ κc D Nprev j) t x) ≤
        ENNReal.ofReal (Lr j * Lp j * ((t - s) * δ)) := by
    intro j
    have key := hLr j B₁.toBackground B₁.toBackground D D t hT' rfl rfl h₁'.planar
        h₁'.planar 0 le_rfl hrefl
      (Raw.piece Pr p B₁ κc D Nprev j) (Raw.piece Pr p B₂ κc D Nprev j) (Cp j)
        (Lp j * δ * (t - s)) (hCp0 j)
      (mul_nonneg (mul_nonneg (hLp0 j) hδ) hts) (hLb j g κc B₁ D Nprev j).1 (hpk₁ j).1 (hpk₂ j).1
        (hsz₁ j).1 (hsz₂ j).1
      (hpd j).1 t htI
    have e : Lr j * (Lp j * δ * (t - s) + Cp j * 0) = Lr j * Lp j * ((t - s) * δ) := by ring
    rwa [e] at key
  have hkeyΩ : ∀ j, Analysis.cnorm n (fun x ↦
      Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B₁ κc D Nprev j) t x -
      Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B₂ κc D Nprev j) t x) ≤
        ENNReal.ofReal (Lo j * Lp j * ((t - s) * δ)) := by
    intro j
    have key := hLo j B₁.toBackground B₁.toBackground D D t hT' rfl rfl h₁'.planar
        h₁'.planar 0 le_rfl hrefl
      (Raw.piece Pr p B₁ κc D Nprev j) (Raw.piece Pr p B₂ κc D Nprev j) (Cp j)
        (Lp j * δ * (t - s)) (hCp0 j)
      (mul_nonneg (mul_nonneg (hLp0 j) hδ) hts) (hLb j g κc B₁ D Nprev j).2 (hpk₁ j).2 (hpk₂ j).2
        (hsz₁ j).2 (hsz₂ j).2
      (hpd j).2 t htI
    have e : Lo j * (Lp j * δ * (t - s) + Cp j * 0) = Lo j * Lp j * ((t - s) * δ) := by ring
    rwa [e] at key
  have hsm₁ : ∀ j, ContDiffOn ℝ ∞
      (Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B₁ κc D Nprev j) t) univ ∧
      ContDiffOn ℝ ∞ (Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B₁ κc D Nprev j) t) univ := fun j ↦
    ⟨(Evolution.reg_realTh_pkg h₁'.planar p.N _ (hpk₁ j).1).1.smooth t htI,
      (Evolution.reg_realOm_pkg h₁'.planar p.N _ (hpk₁ j).2).1.smooth t htI⟩
  have hsm₂ : ∀ j, ContDiffOn ℝ ∞
      (Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B₂ κc D Nprev j) t) univ ∧
      ContDiffOn ℝ ∞ (Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B₂ κc D Nprev j) t) univ := fun j ↦
    ⟨(Evolution.reg_realTh_pkg h₁'.planar p.N _ (hpk₂ j).1).1.smooth t htI,
      (Evolution.reg_realOm_pkg h₁'.planar p.N _ (hpk₂ j).2).1.smooth t htI⟩
  have hcoef : ∀ j ∈ Finset.range (p.M + 1), 0 ≤ (Lr j + Lo j) * Lp j * ((t - s) * δ) := fun j _ ↦
    mul_nonneg (mul_nonneg (add_nonneg (hLr0 j) (hLo0 j)) (hLp0 j)) (mul_nonneg hts hδ)
  have esum : (∑ j ∈ Finset.range (p.M + 1), (Lr j + Lo j) * Lp j) * (t - s) * δ =
      ∑ j ∈ Finset.range (p.M + 1), (Lr j + Lo j) * Lp j * ((t - s) * δ) := by
    rw [mul_assoc, Finset.sum_mul]
  constructor
  · have heq : (fun x ↦ Raw.GamLayer Pr p B₁ κc D Nprev t x - Raw.GamLayer Pr p B₂ κc D Nprev t x) =
        fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
          (Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B₁ κc D Nprev j) t x -
          Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B₂ κc D Nprev j) t x) := by
      funext x; simp only [Raw.GamLayer, Finset.sum_sub_distrib]
    rw [heq, ← Analysis.cnormOn_univ, esum]
    refine Evolution.cnormOn_sum_le isOpen_univ _ _ (fun j _ ↦ (hsm₁ j).1.sub (hsm₂ j).1) _
        hcoef fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    refine (hkeyΓ j).trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_nonneg (mul_nonneg (hLo0 j) (hLp0 j)) (mul_nonneg hts hδ)
    nlinarith
  · have heq : (fun x ↦ Raw.omPieces Pr p B₁ κc D Nprev t x - Raw.omPieces Pr p B₂ κc D Nprev t x) =
        fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
          (Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B₁ κc D Nprev j) t x -
          Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B₂ κc D Nprev j) t x) := by
      funext x; simp only [Raw.omPieces, Finset.sum_sub_distrib]
    rw [heq, ← Analysis.cnormOn_univ, esum]
    refine Evolution.cnormOn_sum_le isOpen_univ _ _ (fun j _ ↦ (hsm₁ j).2.sub (hsm₂ j).2) _
        hcoef fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    refine (hkeyΩ j).trans (ENNReal.ofReal_le_ofReal ?_)
    have := mul_nonneg (mul_nonneg (hLr0 j) (hLp0 j)) (mul_nonneg hts hδ)
    nlinarith

/-- Velocity Lipschitz bound for the raw ring layer: for two ring backgrounds that agree up to `s`
and are `δ`-close up to `τ`, the layer swirls and corrected vorticities differ in `C^n` at `t` by
at most `Lv (t - s) δ`. -/
theorem reg_layerR_vlip (g : RingGeom) (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (n : ℕ)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ Lv : ℝ, 0 ≤ Lv ∧ ∀ (B₁ B₂ : BgR g) (D : Evolution.KinData p.M) (τ s : ℝ), τ - B₁.tIn ≤ T →
    B₁.tIn = B₂.tIn → B₁.tIn ≤ s →
      B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D τ R γ c r₀ → RegDataR Pr p κc B₂ D τ R γ c r₀ →
      DataAgreeR B₁ B₂ D D s → ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D D τ δ → ∀ t ∈ Icc s τ,
        Analysis.cnorm n (fun x ↦ Raw.GamLayer Pr p B₁ κc D Nprev t x -
          Raw.GamLayer Pr p B₂ κc D Nprev t x) ≤
            ENNReal.ofReal (Lv * (t - s) * δ) ∧
        Analysis.cnorm n (fun x ↦ Raw.omLayer Pr p χ₀ B₁ κc D Nprev t x -
          Raw.omLayer Pr p χ₀ B₂ κc D Nprev t x) ≤
            ENNReal.ofReal (Lv * (t - s) * δ) := by
  classical
  obtain ⟨Ls, hLs0, hLs⟩ := reg_layerR_vlip_s_pot_7_aux_sums g Pr p κc Nprev T R γ c r₀ n
  obtain ⟨L0, hL00, hL0⟩ := reg_layerR_vlip_s_pot_7_aux_sums g Pr p κc Nprev T R γ c r₀ 0
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hχtop : Analysis.cnorm n χ₀ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχ.smooth.of_le (by exact_mod_cast le_top)) hχc).ne
  set Kχ : ℝ := (Analysis.cnorm n χ₀).toReal with hKχdef
  have hKχ0 : 0 ≤ Kχ := ENNReal.toReal_nonneg
  have hKχ : Analysis.cnorm n χ₀ ≤ ENNReal.ofReal Kχ := by rw [hKχdef, ENNReal.ofReal_toReal hχtop]
  set V : ℝ := (volume (Metric.closedBall (0 : R2) (γ * p.ell))).toReal
  refine ⟨Ls + V * L0 * Kχ, by positivity, ?_⟩
  intro B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl t ht
  obtain ⟨hΓ, hΩ⟩ := hLs B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl t ht
  obtain ⟨-, hΩ0⟩ := hL0 B₁ B₂ D τ s hT htIn hs hA h₁ h₂ hag δ hδ hcl t ht
  have hts : 0 ≤ t - s := by linarith [ht.1]
  have hextra : 0 ≤ V * L0 * Kχ * (t - s) * δ := by positivity
  refine ⟨hΓ.trans (ENNReal.ofReal_le_ofReal (by nlinarith)), ?_⟩
  have htI : t ∈ Icc B₁.tIn τ := ⟨hs.trans ht.1, ht.2⟩
  have htI₂ : t ∈ Icc B₂.tIn τ := ⟨htIn ▸ (hs.trans ht.1), ht.2⟩
  have hom : ∀ {B : BgR g} (_ : RegDataR Pr p κc B D τ R γ c r₀) (_ : t ∈ Icc B.tIn τ),
      ContDiffOn ℝ ∞ (Raw.omPieces Pr p B κc D Nprev t) univ ∧
      tsupport (Raw.omPieces Pr p B κc D Nprev t) ⊆ Metric.closedBall (0 : R2) (γ * p.ell) := by
    intro B hB htB
    have hP : ∀ j, Evolution.SmoothFam (Icc B.tIn τ) univ
        (Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j)) ∧
        ∀ t ∈ Icc B.tIn τ, tsupport (Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t) ⊆
          Metric.closedBall (0 : R2) (γ * p.ell) :=
      fun j ↦ Evolution.reg_realOm_pkg hB.planar p.N _ (reg_pieceFamR_pkg hB Nprev j j).2
    have hfun : Raw.omPieces Pr p B κc D Nprev t =
        fun x ↦ ∑ j ∈ Finset.range (p.M + 1),
          Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x := by
      rfl
    rw [hfun]
    exact ⟨ContDiffOn.sum fun j _ ↦ (hP j).1.smooth t htB,
      tsupport_finset_sum_subset _ (fun j ↦
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t) _
        fun j _ ↦ (hP j).2 t htB⟩
  obtain ⟨hsm₁, hsup₁⟩ := hom h₁ htI
  obtain ⟨hsm₂, hsup₂⟩ := hom h₂ htI₂
  have hc₁ : Continuous (Raw.omPieces Pr p B₁ κc D Nprev t) := (contDiffOn_univ.1 hsm₁).continuous
  have hc₂ : Continuous (Raw.omPieces Pr p B₂ κc D Nprev t) := (contDiffOn_univ.1 hsm₂).continuous
  have hL0ts : 0 ≤ L0 * (t - s) * δ := by positivity
  have hcdiff : |Raw.corrCoeff Pr p B₁ κc D Nprev t - Raw.corrCoeff Pr p B₂ κc D Nprev t| ≤
      V * (L0 * (t - s) * δ) := by
    unfold Raw.corrCoeff
    rw [neg_sub_neg, ← integral_sub (Evolution.reg_corrCoeff_aux2 hc₂ hsup₂)
        (Evolution.reg_corrCoeff_aux2 hc₁ hsup₁)]
    refine Evolution.abs_integral_le_of_support _ _ _ (fun x hx ↦ ?_) (fun x ↦ ?_)
    · simp only [Evolution.reg_corrCoeff_aux1 hsup₁ x hx,
          Evolution.reg_corrCoeff_aux1 hsup₂ x hx, sub_zero]
    · rw [abs_sub_comm]
      exact Evolution.reg_corrCoeff_aux3 hL0ts hΩ0 x
  have heq : (fun x ↦ Raw.omLayer Pr p χ₀ B₁ κc D Nprev t x -
      Raw.omLayer Pr p χ₀ B₂ κc D Nprev t x) =
      fun x ↦ (Raw.omPieces Pr p B₁ κc D Nprev t x - Raw.omPieces Pr p B₂ κc D Nprev t x) +
        (Raw.corrCoeff Pr p B₁ κc D Nprev t - Raw.corrCoeff Pr p B₂ κc D Nprev t) * χ₀ x := by
    funext x; simp only [Raw.omLayer]; ring
  rw [heq, ← Analysis.cnormOn_univ]
  have h1 : Analysis.cnormOn univ n (fun x ↦
      Raw.omPieces Pr p B₁ κc D Nprev t x - Raw.omPieces Pr p B₂ κc D Nprev t x) ≤
      ENNReal.ofReal (Ls * (t - s) * δ) := by rw [Analysis.cnormOn_univ]; exact hΩ
  have h2 : Analysis.cnormOn univ n
      (fun x ↦ (Raw.corrCoeff Pr p B₁ κc D Nprev t - Raw.corrCoeff Pr p B₂ κc D Nprev t) * χ₀ x) ≤
      ENNReal.ofReal (|Raw.corrCoeff Pr p B₁ κc D Nprev t -
        Raw.corrCoeff Pr p B₂ κc D Nprev t| * Kχ) :=
    Evolution.cnormOn_const_mul_le _ (by rw [Analysis.cnormOn_univ]; exact hKχ)
  have h := Evolution.cnormOn_add_le isOpen_univ (hsm₁.sub hsm₂)
      (contDiffOn_const.mul hχ.smooth.contDiffOn)
    (by positivity) (mul_nonneg (abs_nonneg _) hKχ0) h1 h2
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : |Raw.corrCoeff Pr p B₁ κc D Nprev t - Raw.corrCoeff Pr p B₂ κc D Nprev t| * Kχ ≤
      V * (L0 * (t - s) * δ) * Kχ := mul_le_mul_of_nonneg_right hcdiff hKχ0
  nlinarith

/-- The raw ring layer is smooth, its swirl supported in the disc of radius `γ ℓ` and its corrected
vorticity in that disc together with the support of the corrector bump. -/
theorem raw_pkg (g : RingGeom) (Pr : Layer.Profiles) (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Nprev τ R γ c r₀ : ℝ),
      RegDataR Pr p κc B D τ R γ c r₀ →
        Evolution.SmoothFam (Icc B.tIn τ) univ (Raw.GamLayer Pr p B κc D Nprev) ∧
          Evolution.SmoothFam (Icc B.tIn τ) univ (Raw.omLayer Pr p χ₀ B κc D Nprev) ∧
          ∀ t ∈ Icc B.tIn τ, tsupport (Raw.GamLayer Pr p B κc D Nprev t) ⊆
            Metric.closedBall (0 : R2) (γ * p.ell) ∧
            tsupport (Raw.omLayer Pr p χ₀ B κc D Nprev t) ⊆
              Metric.closedBall (0 : R2) (γ * p.ell) ∪ Metric.closedBall (0 : R2) (g.R₀ / 2) := by
  intro p B D Nprev τ R γ c r₀ h
  obtain ⟨hG, -, hsupp⟩ := reg_layerR_pkg h Nprev
  obtain ⟨C, Lc, -, -, hω, -⟩ := reg_omLayerR g Pr p κc Nprev (τ - B.tIn) R γ c r₀ 0 χ₀ hχ
  obtain ⟨hωfam, hωt⟩ := hω B D τ le_rfl h
  exact ⟨hG, hωfam, fun t ht ↦ ⟨(hsupp t ht).1, (hωt t ht).1⟩⟩

/-- On regular data the raw ring layer and its dressing coefficients are bounded by one constant. -/
theorem raw_size (g : RingGeom) (Pr : Layer.Profiles) (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ →
        ContinuousOn (Raw.adOf B D) (Icc B.tIn τ) ∧ ContinuousOn (Raw.bdOf B κc D) (Icc B.tIn τ) ∧
        ∀ t ∈ Icc B.tIn τ, Analysis.cnorm n (Raw.GamLayer Pr p B κc D Nprev t) ≤ ENNReal.ofReal C ∧
          Analysis.cnorm n (Raw.omLayer Pr p χ₀ B κc D Nprev t) ≤ ENNReal.ofReal C ∧
          |Raw.adOf B D t| ≤ C ∧ |Raw.bdOf B κc D t| ≤ C := by
  intro p Nprev T R γ c r₀ n
  obtain ⟨C1, hC1, h1⟩ := reg_layerR_size g Pr p κc Nprev T R γ c r₀ n
  obtain ⟨C2, Lc2, _, -, h2, -⟩ := reg_omLayerR g Pr p κc Nprev T R γ c r₀ n χ₀ hχ
  obtain ⟨C3, Lc3, _, -, h3, -⟩ := reg_adbdOf g Pr p κc T R γ c r₀
  refine ⟨max C1 (max C2 C3), le_max_of_le_left hC1, fun B D τ hT h ↦ ?_⟩
  obtain ⟨hca, hcb, h3t⟩ := h3 B D τ hT h
  refine ⟨hca, hcb, fun t ht ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (h1 B D τ hT h t ht).1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact ((h2 B D τ hT h).2 t ht).2.trans
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (h3t t ht).1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (h3t t ht).2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- On `δ`-close regular data the raw ring layer and its dressing coefficients differ by at most
`Lc δ`. -/
theorem raw_lip (g : RingGeom) (Pr : Layer.Profiles) (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ Lc : ℝ, 0 ≤ Lc ∧
      ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData p.M) (τ : ℝ), τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
        B₁.Aflat = B₂.Aflat → RegDataR Pr p κc B₁ D₁ τ R γ c r₀ →
        RegDataR Pr p κc B₂ D₂ τ R γ c r₀ →
        ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
          Analysis.cnorm n (fun x ↦ Raw.GamLayer Pr p B₁ κc D₁ Nprev t x -
            Raw.GamLayer Pr p B₂ κc D₂ Nprev t x) ≤
              ENNReal.ofReal (Lc * δ) ∧
            Analysis.cnorm n (fun x ↦ Raw.omLayer Pr p χ₀ B₁ κc D₁ Nprev t x -
              Raw.omLayer Pr p χ₀ B₂ κc D₂ Nprev t x) ≤
              ENNReal.ofReal (Lc * δ) ∧
            |Raw.adOf B₁ D₁ t - Raw.adOf B₂ D₂ t| ≤ Lc * δ ∧
                |Raw.bdOf B₁ κc D₁ t - Raw.bdOf B₂ κc D₂ t| ≤ Lc * δ := by
  intro p Nprev T R γ c r₀ n
  obtain ⟨L1, hL1, h1⟩ := reg_layerR_lip g Pr p κc Nprev T R γ c r₀ n
  obtain ⟨C2, L2, -, _, -, h2⟩ := reg_omLayerR g Pr p κc Nprev T R γ c r₀ n χ₀ hχ
  obtain ⟨C3, L3, -, _, -, h3⟩ := reg_adbdOf g Pr p κc T R γ c r₀
  refine ⟨max L1 (max L2 L3), le_max_of_le_left hL1, ?_⟩
  intro B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl t ht
  have m1 : L1 ≤ max L1 (max L2 L3) := le_max_left _ _
  have m2 : L2 ≤ max L1 (max L2 L3) := (le_max_left _ _).trans (le_max_right _ _)
  have m3 : L3 ≤ max L1 (max L2 L3) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (h1 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl t ht).1.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right m1 hδ))
  · exact (h2 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right m2 hδ))
  · exact (h3 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl t ht).1.trans
        (mul_le_mul_of_nonneg_right m3 hδ)
  · exact (h3 B₁ B₂ D₁ D₂ τ hT htIn hA h₁ h₂ δ hδ hcl t ht).2.trans
        (mul_le_mul_of_nonneg_right m3 hδ)

end Evolution
end Ring
end EulerBlowup
