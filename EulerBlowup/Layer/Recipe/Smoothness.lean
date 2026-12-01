/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamLinearOp

public import EulerBlowup.Layer.Recipe.Smoothness.Kinematics

/-!
# Smooth pieces of a ring layer

Under the hypotheses `RecipeHyp` the pieces of a ring layer are smooth, jointly in time and space
(`piece_jointSmooth_ring`, `piece_smooth_ring`), through the Duhamel integral, the seed mode, the
main piece and the insertion force. The parts of the good force and the velocities of a piece are
jointly smooth on the region `r > 0` (`time_rates_force_good_smooth_ring_s_asm_2_aux_Fg`,
`vel_s_pot_8_aux_vEx`). The definitions and the supports are in
`EulerBlowup.Layer.Recipe.Smoothness.GoodForce`, the smoothness of the phase, the velocities
and the propagator in `EulerBlowup.Layer.Recipe.Smoothness.Kinematics`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
open BoussinesqBlowup.Layer (seedMode)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The Duhamel integral of a jointly smooth source is jointly smooth. -/
private theorem pjw_s_pot_6_auxdDuh {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (hwf : B.WellFormed)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    {H : Layer.Pres2}
    (hth : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (H.th.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (hom : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (H.om.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (l : ℕ) (q : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry ((duhamel R N H).th.g l q)) (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry ((duhamel R N H).om.g l q)) (Icc B.tIn B.τ ×ˢ univ) := by
  obtain ⟨hKθ, hKω⟩ := pjw_s_pot_6_auxdSol R N hΦ hRh hth hom l q
  have hre : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × R2 ↦ (((z.1, z.2.1) : ℝ × ℝ), z.2.2))
      (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ ×ˢ univ) :=
    ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hmaps : MapsTo (fun z : ℝ × ℝ × R2 ↦ (((z.1, z.2.1) : ℝ × ℝ), z.2.2))
      (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ ×ˢ univ)
      ((Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) ×ˢ univ) :=
    fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩
  constructor
  · exact Kit.parametricPrimitive_contDiffOn (X := R2) (E := ℝ) B.tIn B.τ hwf.tIn_lt.le
      (fun t s x ↦ (solOp R N s H).th.g l q t x) (hKθ.comp hre hmaps)
  · exact Kit.parametricPrimitive_contDiffOn (X := R2) (E := ℝ) B.tIn B.τ hwf.tIn_lt.le
      (fun t s x ↦ (solOp R N s H).om.g l q t x) (hKω.comp hre hmaps)

/-- The seed mode is jointly smooth. -/
theorem pjw_s_pot_6_auxdSeed {g : RingGeom} (B : NodeBackground g) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) :
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((seedMode Pr p).th.g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) ∧
    (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((seedMode Pr p).om.g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
    (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
  constructor
  · intro l sl
    by_cases hc : l = 1 ∧ sl = 0
    · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by
      funext x; simp [BoussinesqBlowup.Layer.seedMode, hc])
        (Layer.piece_jointSmooth_auxJ_xonly hf)
    · exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by
      funext x; simp [BoussinesqBlowup.Layer.seedMode, hc])
        (Layer.piece_jointSmooth_auxJ_zero2 _)
  · intro l sl
    exact Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by
      funext _; simp [BoussinesqBlowup.Layer.seedMode, Analysis.Pres.zero])
      (Layer.piece_jointSmooth_auxJ_zero2 _)

/-- The evolved seed times a smooth time weight is jointly smooth. -/
private theorem pjw_s_pot_6_auxdSmulSol (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ ∞ w (Icc B.tIn B.τ)) (l : ℕ) (sl : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry
      ((Layer.Pres2.smulTime w (solOp R N B.tIn (seedMode Pr p))).th.g l sl))
        (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry
      ((Layer.Pres2.smulTime w (solOp R N B.tIn (seedMode Pr p))).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ) := by
  obtain ⟨hs1, hs2⟩ := pjw_s_pot_6_auxdSeed B Pr p
  obtain ⟨h1, h2⟩ := pjw_s_pot_6_auxdSol R N hΦ hRh hs1 hs2 l sl
  have h1' := Layer.piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
      (solOp R N pp.2 (seedMode Pr p)).th.g l sl pp.1 x)
    ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
      (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
    (fun t ht ↦ mk_mem_prod ht (left_mem_Icc.2 (ht.1.trans ht.2))) h1
  have h2' := Layer.piece_jointSmooth_auxJ_param (g := fun (pp : ℝ × ℝ) x ↦
      (solOp R N pp.2 (seedMode Pr p)).om.g l sl pp.1 x)
    ((contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ ∞
      (fun t : ℝ ↦ (t, B.tIn)) (Icc B.tIn B.τ)))
    (fun t ht ↦ mk_mem_prod ht (left_mem_Icc.2 (ht.1.trans ht.2))) h2
  exact ⟨Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Layer.piece_jointSmooth_auxJ_smul hw h1'),
    Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl)
      (Layer.piece_jointSmooth_auxJ_smul hw h2')⟩

/-- The main piece is jointly smooth. -/
private theorem pjw_s_pot_6_auxdMain (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (l : ℕ) (sl : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry ((mainPiece Pr p R Nprev).th.g l sl)) (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry ((mainPiece Pr p R Nprev).om.g l sl))
      (Icc B.tIn B.τ ×ˢ univ) := by
  have hramp : ContDiffOn ℝ ∞ (ramp Pr B Nprev) (Icc B.tIn B.τ) :=
    (Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  exact pjw_s_pot_6_auxdSmulSol Pr p R p.N hΦ hRh _ hramp l sl

/-- The insertion force is jointly smooth. -/
theorem pjw_s_pot_6_auxdIns (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (l : ℕ) (sl : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry ((insertionForce Pr p R Nprev).th.g l sl))
      (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry ((insertionForce Pr p R Nprev).om.g l sl))
      (Icc B.tIn B.τ ×ˢ univ) := by
  have hwd : ContDiff ℝ ∞ (deriv Pr.wb) := (contDiff_infty_iff_deriv.mp Pr.hw.smooth).2
  have hramp : ContDiffOn ℝ ∞ (rampDeriv Pr B Nprev) (Icc B.tIn B.τ) :=
    (contDiff_const.mul (hwd.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffOn
  exact pjw_s_pot_6_auxdSmulSol Pr p R p.N hΦ hRh _ hramp l sl

/-- The piece family at stage `j` is `piece i` for `i ≤ j` and zero beyond. -/
theorem pjw_s_pot_6_auxdStable (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {M : ℕ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (Nprev : ℝ) :
    ∀ j i : ℕ, (i ≤ j → pieceFam Pr p R Nprev j i = piece Pr p R Nprev i) ∧
      (j < i → pieceFam Pr p R Nprev j i = Layer.Pres2.zero) := by
  intro j
  induction j with
  | zero =>
      intro i
      refine ⟨fun hi ↦ ?_, fun _ ↦ rfl⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rfl
  | succ j ih =>
      intro i
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le hi with h | h
        · have h' : i ≤ j := Nat.lt_succ_iff.mp h
          have hs : pieceFam Pr p R Nprev (j + 1) i = pieceFam Pr p R Nprev j i := by
            simp only [pieceFam, ite_eq_left h']
          rw [hs]
          exact (ih i).1 h'
        · subst h
          rfl
      · have h1 : ¬ i ≤ j := by omega
        have h2 : i ≠ j + 1 := by omega
        simp only [pieceFam, ite_eq_right h1, ite_eq_right h2]

/-- Under the recipe hypotheses every member of the piece family vanishes outside the closed ball of
radius `γ* ℓ`. -/
theorem pjw_s_pot_6_auxdSupp (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ (j i : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        (pieceFam Pr p R Nprev j i).th.g l sl t x = 0 ∧
        (pieceFam Pr p R Nprev j i).om.g l sl t x = 0 := by
  intro j i t ht l sl x hx
  by_cases hij : i ≤ j
  · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j i).1 hij]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
      obtain ⟨h1, h2, -, -⟩ := hrows i hi l sl
      have hx' : x ∉ seedSupp Pr p R t := fun h ↦ hx (Metric.ball_subset_closedBall (hseed h))
      exact ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hx' (h1 h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hx' (h2 h)⟩
  · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j i).2 (by omega)]
    exact ⟨rfl, rfl⟩

/-- Each piece and each piece force has jointly smooth envelopes on the window. -/
theorem pjw_s_pot_6_auxdFam (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ)
    (hwf : B.WellFormed)
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (hRh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ))
    (r : ℝ)
    (hsupp : ∀ (j i : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r,
      (pieceFam Pr p R Nprev j i).th.g l sl t x = 0 ∧ (pieceFam Pr p R Nprev j i).om.g l sl t x = 0)
    (hFt : ∀ (Z : ℕ → Layer.Pres2) (j : ℕ), 1 ≤ j →
      (∀ i, (∀ (l : ℕ) (sl : Fin 2),
        ContDiffOn ℝ ∞ (Function.uncurry ((Z i).th.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
        (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Z i).om.g l sl))
          (Icc B.tIn B.τ ×ˢ univ))) →
      (∀ i, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Metric.closedBall (0 : R2) r,
        (Z i).th.g l sl t x = 0 ∧ (Z i).om.g l sl t x = 0) →
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.Ft B R p.N Z j).th.g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.Ft B R p.N Z j).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ))) :
    (∀ (j i : ℕ) (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).th.g l sl))
        (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ)) ∧
    ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).th.g l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).om.g l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Ftilde Pr p R Nprev j).th.g l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Ftilde Pr p R Nprev j).om.g l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) := by
  have hmain := pjw_s_pot_6_auxdMain Pr p R Nprev hΦ hRh
  have hFam : ∀ (j i : ℕ) (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).th.g l sl))
        (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).om.g l sl))
        (Icc B.tIn B.τ ×ˢ univ) := by
    intro j
    induction j with
    | zero => intro i l sl; exact ⟨Layer.piece_jointSmooth_auxJ_zero2 _,
        Layer.piece_jointSmooth_auxJ_zero2 _⟩
    | succ j ih =>
        intro i l sl
        by_cases h1 : i ≤ j
        · have e : pieceFam Pr p R Nprev (j + 1) i =
              pieceFam Pr p R Nprev j i := by simp [pieceFam, h1]
          rw [e]; exact ih i l sl
        · by_cases h2 : i = j + 1
          · by_cases h3 : j = 0
            · have e : pieceFam Pr p R Nprev (j + 1) i =
                  mainPiece Pr p R Nprev := by simp [pieceFam, h2, h3]
              rw [e]; exact hmain l sl
            · have e : pieceFam Pr p R Nprev (j + 1) i =
                  Def46r.nextPiece B R p.N (pieceFam Pr p R Nprev j) j := by simp [pieceFam, h2, h3]
              rw [e]
              have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
                  ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).th.g l sl))
                  (Icc B.tIn B.τ ×ˢ univ)) ∧ (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
                  (Function.uncurry ((pieceFam Pr p R Nprev j i).om.g l sl))
                    (Icc B.tIn B.τ ×ˢ univ)) :=
                fun i ↦ ⟨fun l sl ↦ (ih i l sl).1, fun l sl ↦ (ih i l sl).2⟩
              have hF :=
                hFt (pieceFam Pr p R Nprev j) j (Nat.one_le_iff_ne_zero.mpr h3) hZ (hsupp j)
              exact pjw_s_pot_6_auxdDuh R p.N hwf hΦ hRh
                (Layer.piece_jointSmooth_auxJ_P_neg hF.1)
                  (Layer.piece_jointSmooth_auxJ_P_neg hF.2) l sl
          · have e : pieceFam Pr p R Nprev (j + 1) i = Layer.Pres2.zero := by
              simp [pieceFam, h1, h2]
            rw [e]; exact ⟨Layer.piece_jointSmooth_auxJ_zero2 _,
                Layer.piece_jointSmooth_auxJ_zero2 _⟩
  refine ⟨hFam, fun j hj l q ↦ ?_⟩
  have hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((pieceFam Pr p R Nprev j i).th.g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) ∧ (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((pieceFam Pr p R Nprev j i).om.g l sl)) (Icc B.tIn B.τ ×ˢ univ)) :=
    fun i ↦ ⟨fun l sl ↦ (hFam j i l sl).1, fun l sl ↦ (hFam j i l sl).2⟩
  have hF := hFt (pieceFam Pr p R Nprev j) j hj hZ (hsupp j)
  exact ⟨(hFam j j l q).1, (hFam j j l q).2, hF.1 l q, hF.2 l q⟩

/-- Sums of pieces vanishing off `K` vanish off `K`. -/
theorem pjw_s_pot_6_aux2_sumTo_supp {Z : ℕ → Layer.Pres2} {K : Set R2} {t : ℝ}
    (hZs : ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Z i).th.g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Z i).om.g l sl t x = 0)) (n : ℕ) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (sumTo Z n).th.g l sl t x = 0) ∧
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (sumTo Z n).om.g l sl t x = 0) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  | succ n ih => exact ⟨Layer.pres_add_eq_zero_off ih.1 (hZs (n + 1)).1,
      Layer.pres_add_eq_zero_off ih.2 (hZs (n + 1)).2⟩

/-- The force of piece `j` is jointly smooth when the pieces are jointly smooth and supported in the
ball of radius `γ* ℓ`. -/
theorem pjw_s_pot_6_aux2_Ft_of_supp {g : RingGeom} (B : NodeBackground g) {κ : ℝ}
    (p : Layer.LayerParams) (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∀ (Z : ℕ → Layer.Pres2) (j : ℕ), 1 ≤ j →
      (∀ i, (∀ (l : ℕ) (sl : Fin 2),
        ContDiffOn ℝ ∞ (Function.uncurry (((Z i).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
        (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Z i).om).g l sl))
          (Icc B.tIn B.τ ×ˢ univ))) →
      (∀ i, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
        ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        (Z i).th.g l sl t x = 0 ∧ (Z i).om.g l sl t x = 0) →
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
        (Function.uncurry (((Def46r.Ft B R p.N Z j).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
        (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
          (Function.uncurry (((Def46r.Ft B R p.N Z j).om).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) := by
  intro Z j _ hZ hZs
  have hwf := hH.wf
  obtain ⟨hN, hr, _, hpos, hrad, hξs, hξ0, hX⟩ := pjw_s_pot_6_aux2_discharge B p R K Nprev Cg hH
  have hS := pjw_s_pot_6_aux2_sumTo B hZ
  have hZom : ∀ i, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      (Z i).om.g l sl t x = 0 := fun i t ht l sl x hx ↦ (hZs i t ht l sl x hx).2
  have hSom : ∀ n, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      (sumTo Z n).om.g l sl t x = 0 := fun n t ht ↦
    (pjw_s_pot_6_aux2_sumTo_supp (t := t) (fun i ↦ ⟨fun l sl x hx ↦ (hZs i t ht l sl x hx).1,
      fun l sl x hx ↦ (hZs i t ht l sl x hx).2⟩) n).2
  have hVj := fun m ↦ pjw_s_pot_6_auxv_vMpres hwf R hX p.N hN hr hpos hrad (hZ j).2 (hZom j) m
  have hVs := fun m ↦ pjw_s_pot_6_auxv_vMpres hwf R hX p.N hN hr hpos hrad (hS (j - 1)).2
      (hSom (j - 1)) m
  have hW := fun m ↦ pjw_s_pot_6_auxv_wMpres hwf R hX p.N hr hpos hrad (R.xi p.N) hξs hξ0
      (hZ j).2 (hZom j) m
  have hFr := fun m ↦ pjw_s_pot_6_auxv_uFrPres (R.xi p.N) hξs hξ0 (hZ j).2 m
  exact pjw_s_pot_6_aux2_Ft B R hwf p.N j hZ hVj hVs hW hFr

/-- The pieces of a ring recipe and their forces have envelopes jointly smooth in time and space on
the window. -/
theorem piece_jointSmooth_ring (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).th.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).om.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Ftilde Pr p R Nprev j).th.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Ftilde Pr p R Nprev j).om.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) := by
  intro p _ κ g B R K Nprev hH
  obtain ⟨had, hbd, hmu⟩ := hH.coefSmooth
  obtain ⟨hΦ, hRh⟩ := pjw_s_pot_6_auxdProps R hH.wf had hbd hmu
  exact (pjw_s_pot_6_auxdFam Pr p R Nprev hH.wf hΦ hRh _ (pjw_s_pot_6_auxdSupp Pr p R K Nprev Cg hH)
    (pjw_s_pot_6_aux2_Ft_of_supp B p R K Nprev Cg hH)).2

/-- Every part of the good swirl and vorticity force of piece `j` is jointly smooth on the region
`r > 0`. -/
theorem time_rates_force_good_smooth_ring_s_asm_2_aux_Fg {g : RingGeom} (B : NodeBackground g)
    {κ : ℝ} {M : ℕ} (Kop : (R2 → ℝ) → R2 → R2) (R : NodeRecipeKin κ M B)
    (hwf : B.WellFormed) (N : ℝ)
    {Z : ℕ → Layer.Pres2} (j : ℕ)
    (hZ : ∀ i, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (((Z i).th).g l sl)) (Icc B.tIn B.τ ×ˢ univ)) ∧
      (∀ (l : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞ (Function.uncurry (((Z i).om).g l sl))
        (Icc B.tIn B.τ ×ˢ univ)))
    (hVj : ∀ m : Fin 2, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((vMpres g B.xc M R.X N (Z j).om m).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)))
    (hVs : ∀ m : Fin 2, (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry
        ((vMpres g B.xc M R.X N (sumTo Z (j - 1)).om m).g l sl)) (Icc B.tIn B.τ ×ˢ univ)))
    (hEj : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.vEx B Kop R N (Z j) z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hEs : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Def46r.vEx B Kop R N (sumTo Z (j - 1)) z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)})
    (hMj : ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46r.vMf B R N (Z j) t x i))
      (Icc B.tIn B.τ ×ˢ univ))
    (hMs : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (Function.uncurry (fun t x ↦ Def46r.vMf B R N (sumTo Z (j - 1)) t x i))
      (Icc B.tIn B.τ ×ˢ univ)) :
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_quad B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_leakSelf B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_leakOlder B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_brace B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_transport B R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_RX B R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) ∧
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_quad B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_bilinearZero B R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_leakSelf B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_leakOlder B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_brace B Kop R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_transport B R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_torqueRem B R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_stretchRem B R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_RX B R N Z j z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) := by
  have hAU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hwf.tIn_lt
  obtain ⟨hTh, hU, hOm, hPMTh, hPMU, hPMOm, -, -, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨-, _, -, hradj, _, hhalf⟩ := pjw_s_pot_6_aux2_rad B hwf
  obtain ⟨hinvD, hinv3D, hrcD, hkD, hgzD, -, hPMinvR, hPMinvR3, hPMrc, hPMk, hPMgz, hPMOmR⟩ :=
    pjw_s_pot_6_aux2_ringjets B hwf M _ rfl
  have hmu := pjw_s_pot_6_aux2_mu B hwf
  have hS := pjw_s_pot_6_aux2_sumTo B hZ
  have hRX := pjw_s_pot_6_aux2_RX B R hwf
  have htrig := pjw_s_pot_6_aux2_trig B R hwf N
  have hDsub : {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} ⊆
      Icc B.tIn B.τ ×ˢ univ := fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hDne : ∀ z ∈ {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)},
      B.rad z.1 z.2 ≠ 0 := fun z hz ↦ ne_of_gt ((hhalf z.1 z.2).mp hz.2)
  have toD : ∀ {f : ℝ → R2 → ℝ}, ContDiffOn ℝ ∞ (Function.uncurry f) (Icc B.tIn B.τ ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := fun hf ↦ hf.mono hDsub
  have hRj := pjw_s_pot_6_aux2_real B R hwf N (hZ j).1 (hZ j).2
  have hRs := fun n ↦ pjw_s_pot_6_aux2_real B R hwf N (hS n).1 (hS n).2
  have advD : ∀ {u : ℝ → R2 → R2} {f : ℝ → R2 → ℝ},
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2 i)
        {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Icc B.tIn B.τ ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (u z.1) (f z.1) z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    intro u f hu hf
    have h := ((hu 0).mul (toD (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 hf))).add
      ((hu 1).mul (toD (Layer.piece_jointSmooth_auxJ_pderiv hAU 1 hf)))
    exact h.congr fun z _ ↦ rfl
  have hUl : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun i ↦ (hU i).congr fun z _ ↦ rfl
  have hOml : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    hOm.congr fun z _ ↦ rfl
  have advDD : ∀ {u : ℝ → R2 → R2} {f : ℝ → R2 → ℝ},
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2 i)
        {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)}) →
      ContDiffOn ℝ ∞ (Function.uncurry f)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (u z.1) (f z.1) z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    intro u f hu hf
    have h := ((hu 0).mul (pjw_s_pot_6_aux10_pdD B hwf hf 0)).add
        ((hu 1).mul (pjw_s_pot_6_aux10_pdD B hwf hf 1))
    exact h.congr fun z _ ↦ rfl
  set udj : ℝ → R2 → R2 := fun t y ↦
      Def46r.vEx B Kop R N (Z j) t y - Def46r.vMf B R N (Z j) t y with hudj
  set uds : ℝ → R2 → R2 := fun t y ↦ Def46r.vEx B Kop R N (sumTo Z (j - 1)) t y -
    Def46r.vMf B R N (sumTo Z (j - 1)) t y with huds
  set uU : ℝ → R2 → R2 := fun t y ↦ B.U t y - B.PMU M t y with huU
  have hdj : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ udj z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun i ↦ ((hEj i).sub (toD (hMj i))).congr fun z _ ↦ by simp [hudj]
  have hds : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ uds z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun i ↦ ((hEs i).sub (toD (hMs i))).congr fun z _ ↦ by simp [huds]
  have hUd : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ uU z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun i ↦ ((hUl i).sub (toD (hPMU M i))).congr fun z _ ↦ by simp [huU]
  have hEjD : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.vEx B Kop R N (Z j) z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := hEj
  have hMjD : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.vMf B R N (Z j) z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun i ↦ toD (hMj i)
  have hMsD : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Def46r.vMf B R N (sumTo Z (j - 1)) z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun i ↦ toD (hMs i)
  have hq : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.quadG B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVj m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N (hS j).1 m))
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVs m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N (hZ j).1 m))
  have hOTj := Layer.piece_jointSmooth_auxOT (B := B.toBackground) (hZ j).2
  have hOTs := Layer.piece_jointSmooth_auxOT (B := B.toBackground) (hS j).2
  have hqO : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.quadO B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_add
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVj m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N hOTs m))
      (Layer.piece_jointSmooth_auxJ_P_dot (fun m ↦ hVs m) (fun m ↦
        pjw_s_pot_6_aux2_presGrad B R hwf N hOTj m))
  have hsq : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Def46r.stretchQuadO B R N Z j).g l sl))
      (Icc B.tIn B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_neg hPMinvR)
      (Layer.piece_jointSmooth_auxJ_P_add (Layer.piece_jointSmooth_auxJ_P_mul (hVj 1) hOTs)
        (Layer.piece_jointSmooth_auxJ_P_mul (hVs 1) hOTj))
  have hbz : (∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
      (Layer.presGrad R.X N 0 (Analysis.Pres.mul (Z j).th
        (Analysis.Pres.add (sumTo Z (j - 1)).th (sumTo Z j).th)))).g l sl)) (Icc B.tIn
        B.τ ×ˢ univ)) :=
    Layer.piece_jointSmooth_auxJ_P_smulFun (Layer.piece_jointSmooth_auxJ_neg hPMinvR3)
      (pjw_s_pot_6_aux2_presGrad B R hwf N
        (Layer.piece_jointSmooth_auxJ_P_mul (hZ j).1
          (Layer.piece_jointSmooth_auxJ_P_add (hS (j - 1)).1 (hS j).1)) 0)
  have t1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_quad B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := toD (hq 0 1)
  have t2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_leakSelf B Kop R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    (advD (u := udj) hdj (hRs j).1).congr fun z _ ↦ rfl
  have t3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_leakOlder B Kop R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    (advD (u := uds) hds hRj.1).congr fun z _ ↦ rfl
  have t4 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_brace B Kop R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    ((advDD (u := Def46r.vEx B Kop R N (Z j)) hEjD hTh).sub
      (advD (u := Def46r.vMf B R N (Z j)) hMjD (hPMTh M))).congr fun z _ ↦ rfl
  have t5 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_transport B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    (advD (u := uU) hUd hRj.1).congr fun z _ ↦ rfl
  have t6 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgG_RX B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    have h := Layer.piece_jointSmooth_auxJ_sum (Finset.range ((Z j).th.L + 1)) (fun l _ ↦
      Layer.piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        Layer.piece_jointSmooth_auxJ_mul (Layer.piece_jointSmooth_auxJ_mul ((hZ j).1 l q)
          (Layer.piece_jointSmooth_auxJ_mul (Layer.piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
            (contDiffOn_const (c := N * (l : ℝ)))) hRX)) (htrig l q).2.2))
    exact toD (Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h)
  have o1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_quad B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    (toD (hqO 0 1)).add (toD (hsq 0 1))
  have o2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_bilinearZero B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := toD (hbz 0 1)
  have o3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_leakSelf B Kop R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    ((advD (u := udj) hdj (hRs j).2).sub
      ((((hdj 1).div (hradj.mono hDsub) hDne)).mul (toD (hRs j).2))).congr
      fun z _ ↦ rfl
  have o4 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_leakOlder B Kop R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    ((advD (u := uds) hds hRj.2).sub
      ((((hds 1).div (hradj.mono hDsub) hDne)).mul (toD hRj.2))).congr
      fun z _ ↦ rfl
  have o5 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_brace B Kop R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    (((advDD (u := Def46r.vEx B Kop R N (Z j)) hEjD hOm).sub
      (((hEjD 1).div (hradj.mono hDsub) hDne).mul hOml)).sub
      ((advD (u := Def46r.vMf B R N (Z j)) hMjD (hPMOm M)).sub ((hMjD 1).mul (toD hPMOmR)))).congr
        fun z _ ↦ rfl
  have o6 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_transport B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    ((advD (u := uU) hUd hRj.2).sub
      (((((hUl 1).div (hradj.mono hDsub) hDne).sub ((toD (hPMU M 1)).mul (toD hPMinvR))).add
        ((toD (Layer.piece_jointSmooth_auxJ_const hmu)).mul (hrcD.sub (toD hPMrc)))).mul
          (toD hRj.2))).congr
      fun z _ ↦ rfl
  have o7 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_torqueRem B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    have hprod : ContDiffOn ℝ ∞ (Function.uncurry (fun t y ↦ Layer.Pres2.realTh R.X N (Z j) t y *
        (Layer.Pres2.realTh R.X N (sumTo Z (j - 1)) t y +
          Layer.Pres2.realTh R.X N (sumTo Z j) t y)))
        (Icc B.tIn B.τ ×ˢ univ) :=
      Layer.piece_jointSmooth_auxJ_mul hRj.1
        (Layer.piece_jointSmooth_auxJ_add (hRs (j - 1)).1 (hRs j).1)
    have hA :=
      ((hkD.sub (toD hPMk)).mul (toD (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 hRj.1))).neg
    have hB := (hgzD.sub (toD hPMgz)).mul (toD hRj.1)
    have hC :=
      (hinv3D.sub (toD hPMinvR3)).mul (toD (Layer.piece_jointSmooth_auxJ_pderiv hAU 0 hprod))
    exact (hA.sub hB).sub hC
  have o8 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_stretchRem B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    ((hinvD.sub (toD hPMinvR)).mul
      (((hMjD 1).mul (toD (hRs j).2)).add ((hMsD 1).mul (toD hRj.2)))).neg
  have o9 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.FgO_RX B R N Z j z.1 z.2)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    have h :=
      Layer.piece_jointSmooth_auxJ_neg
          (Layer.piece_jointSmooth_auxJ_sum (Finset.range ((Z j).om.L + 1)) (fun l _ ↦
      Layer.piece_jointSmooth_auxJ_sum (Finset.univ : Finset (Fin 2)) (fun q _ ↦
        Layer.piece_jointSmooth_auxJ_mul (Layer.piece_jointSmooth_auxJ_mul ((hZ j).2 l q)
          (Layer.piece_jointSmooth_auxJ_mul (Layer.piece_jointSmooth_auxJ_const (A := Icc B.tIn B.τ)
            (contDiffOn_const (c := N * (l : ℝ)))) hRX)) (htrig l q).2.1)))
    exact toD (Layer.piece_jointSmooth_auxJ_congr (fun t _ ↦ by funext x; rfl) h)
  exact ⟨⟨t1, t2, t3, t4, t5, t6⟩, ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩⟩

/-- The model velocity of a piece is jointly smooth. -/
theorem vel_s_pot_8_aux_vMf {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (hX : ContDiffOn ℝ ∞ (Function.uncurry R.X) (Icc B.tIn B.τ ×ˢ univ))
    (N : ℝ) {r : ℝ}
    (hpos : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < Layer.gradSq (R.X t) x)
    (hrad : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * r), 0 < g.radN (B.xc t) x)
    {P : Layer.Pres2} (h : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry (P.om.g l sl)) (Icc B.tIn B.τ ×ˢ univ))
    (hs : ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) r, P.om.g l sl t x = 0) :
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (Function.uncurry (fun t x ↦ Def46r.vMf B R N P t x i))
      (Icc B.tIn B.τ ×ˢ univ) :=
  pjw_s_pot_6_auxv_vMfun hwf R hX N hpos hrad h hs

/-- The exact velocity of a piece whose vorticity is supported in the disc of radius `ρ ≤ R₀ / 2` is
jointly smooth on the region `r > 0`. -/
theorem vel_s_pot_8_aux_vEx {g : RingGeom} {B : NodeBackground g} (hwf : B.WellFormed)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) {κ : ℝ} {M : ℕ}
    (R : NodeRecipeKin κ M B) (N : ℝ) (P : Layer.Pres2)
    (hω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Layer.Pres2.realOm R.X N P z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ))
    {ρ : ℝ} (hρ : ρ ≤ g.R₀ / 2)
    (hωs : ∀ t ∈ Icc B.tIn B.τ, tsupport (Layer.Pres2.realOm R.X N P t) ⊆
      Metric.closedBall (0 : R2) ρ)
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Def46r.vEx B Kop R N P z.1 z.2 i)
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
  contDiffOn_euclidean.1 (pjw_s_pot_6_auxv_KN hwf Kop hK _ hω hρ hωs) i

/-- The envelopes of the pieces and of their forces are smooth and compactly supported at every time
of the stage. -/
theorem piece_smooth_ring (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        (ContDiff ℝ ∞ ((piece Pr p R Nprev j).th.g l q t) ∧
          HasCompactSupport ((piece Pr p R Nprev j).th.g l q t)) ∧
        (ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l q t) ∧
          HasCompactSupport ((piece Pr p R Nprev j).om.g l q t)) ∧
        (ContDiff ℝ ∞ ((Ftilde Pr p R Nprev j).th.g l q t) ∧
          HasCompactSupport ((Ftilde Pr p R Nprev j).th.g l q t)) ∧
        (ContDiff ℝ ∞ ((Ftilde Pr p R Nprev j).om.g l q t) ∧
          HasCompactSupport ((Ftilde Pr p R Nprev j).om.g l q t)) := by
  intro p hβ κ g B R K Nprev hH j hj t ht l q
  obtain ⟨h1, h2, h3, h4⟩ := piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hH j hj l q
  obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  obtain ⟨s1, s2, s3, s4⟩ := hrows j hj l q
  exact ⟨⟨Kit.paramLinearOp_contDiffOn_aux_slice _ _ _ h1 _ ht,
      Layer.hasCompactSupport_of_tsupport_subset_ball (s1.trans hseed)⟩,
    ⟨Kit.paramLinearOp_contDiffOn_aux_slice _ _ _ h2 _ ht,
      Layer.hasCompactSupport_of_tsupport_subset_ball (s2.trans hseed)⟩,
    ⟨Kit.paramLinearOp_contDiffOn_aux_slice _ _ _ h3 _ ht,
      Layer.hasCompactSupport_of_tsupport_subset_ball (s3.trans hseed)⟩,
    ⟨Kit.paramLinearOp_contDiffOn_aux_slice _ _ _ h4 _ ht,
      Layer.hasCompactSupport_of_tsupport_subset_ball (s4.trans hseed)⟩⟩

/-- The linear flow is jointly continuous in its two times. -/
theorem s_pot_6_aux52 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (hwf : B.WellFormed) :
    ContinuousOn (fun p : ℝ × ℝ ↦ R.Phi p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) :=
  Layer.linPropagator_jointly_continuous _ _ _
    (NodeBackground.WellFormed.continuousOn_D hwf) R.Phi R.flow

/-- The linear flow from `s` to `t` and back is the identity. -/
theorem s_pot_6_aux53 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (hwf : B.WellFormed) :
    ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, (R.Phi t s).comp (R.Phi s t) =
      ContinuousLinearMap.id ℝ R2 :=
  Layer.linPropagator_inv _ _ _ (NodeBackground.WellFormed.continuousOn_D hwf) R.Phi R.flow

/-- The propagator is jointly continuous in its two times when the coefficients and the stretching
rate are continuous. -/
theorem s_pot_6_aux54 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (had : ContinuousOn R.ad (Icc B.tIn B.τ)) (hbd : ContinuousOn R.bd (Icc B.tIn B.τ))
    (hmu : ContinuousOn B.mu (Icc B.tIn B.τ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ R.Rhat p.1 p.2) (Icc B.tIn B.τ ×ˢ Icc B.tIn B.τ) := by
  have h1 : ContinuousOn (fun t ↦ B.sigma κ * R.ad t) (Icc B.tIn B.τ) := continuousOn_const.mul had
  have h2 : ContinuousOn (fun t ↦ B.sigma κ * R.bd t) (Icc B.tIn B.τ) := continuousOn_const.mul hbd
  have hgen : ContinuousOn (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t))
      (Icc B.tIn B.τ) := by
    simp only [ampGenRing_eq]
    exact ((h1.smul continuousOn_const).add (h2.smul continuousOn_const)).add
        (hmu.smul continuousOn_const)
  exact Layer.linPropagator_jointly_continuous
    (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)) B.tIn B.τ
      hgen R.Rhat R.prop

/-- The recipe sources and their coefficients are supported in the closed ball of radius `γ* ℓ`. -/
theorem s_pot_6_aux55 (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg) :
    ∀ j, 1 ≤ j → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      tsupport ((recipeH Pr p R Nprev j).th.g l q s) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∧
      tsupport ((recipeH Pr p R Nprev j).om.g l q s) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∧
      tsupport ((recipeH Pr p R Nprev j).th.coef l q s) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) ∧
      tsupport ((recipeH Pr p R Nprev j).om.coef l q s) ⊆
        Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := by
  intro j hj s hs l q
  obtain ⟨hrows, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s hs
  obtain ⟨-, -, hθ, hω⟩ := hrows j hj l q
  have hball : seedSupp Pr p R s ⊆ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    hseed.trans Metric.ball_subset_closedBall
  have hneg : ∀ f : R2 → ℝ, tsupport (fun x ↦ -f x) ⊆ tsupport f := fun f ↦
    closure_mono fun x hx ↦ by simpa [Function.mem_support] using hx
  have hθ' : tsupport ((recipeH Pr p R Nprev j).th.g l q s) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    ((hneg _).trans hθ).trans hball
  have hω' : tsupport ((recipeH Pr p R Nprev j).om.g l q s) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    ((hneg _).trans hω).trans hball
  have hcoef : ∀ (P : Analysis.Pres) (S : Set R2), tsupport (P.g l q s) ⊆ S →
      tsupport (P.coef l q s) ⊆ S := by
    intro P S hP
    by_cases hl : l ≤ P.L
    · have e : P.coef l q s = P.g l q s := by funext x; simp [Analysis.Pres.coef, hl]
      rw [e]; exact hP
    · have e : P.coef l q s = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hl]
      rw [e]; intro x hx; simp [tsupport] at hx
  exact ⟨hθ', hω', hcoef _ _ hθ', hcoef _ _ hω'⟩

end Layer
end Ring
end EulerBlowup
