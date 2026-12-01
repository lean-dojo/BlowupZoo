/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import EulerBlowup.Evolution.LocalStep.History

/-!
# Gluing the history and the Volterra solution

Along admissible paths close to the history, the rate of the steering law stays below `Mυ - 1` in
absolute value (`local_step_law_rate`). Derivatives within adjacent intervals glue, and paths that
agree up to a time give the same dressing coefficients there, so the history up to `t₀` followed by
the Volterra solution solves the tower system with the steering law `lawU` on the whole stage.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- Along admissible paths close to the history, the rate of the steering law stays below `Mυ - 1`
in absolute value. -/
theorem local_step_law_rate {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η : ℝ)
    (hη : 0 < η) (ht₀ : T.pl.t k ≤ t₀)
    (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd)
    (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (hpre : SolvesStagePre Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hpost : SolvesStagePost Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hclampZ : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) pd
      Γ.RJ (historyOf T T' b k pn Γ.box.Tera) (rateHist T') (T.pl.t k) t₀)
    (htrajZ : ∀ t ∈ Icc (T.pl.t k) t₀,
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T b k pn Γ.box.Tera)
        ((historyOf T T' b k pn Γ.box.Tera) t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T b k pn Γ.box.Tera) ((historyOf T T' b k pn Γ.box.Tera) t) ∧
        pd.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0
        ((historyOf T T' b k pn Γ.box.Tera) t) ∧
        Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 ((historyOf T T' b k pn Γ.box.Tera) t) < pd.Chi))
    (T₁ : ℝ) (Z : ℝ → E (frameOf T b k pn Γ.box.Tera)) (υ : ℝ → ℝ) (hT₁ : t₀ ≤ T₁)
    (hT₁' : T₁ ≤ Γ.box.Tera)
    (hZ : Kit.VolterraAdm 0 t₀ T₁ (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) Z) :
    ∀ t ∈ Icc t₀ T₁, t - t₀ ≤ Γ.ρJ → Z t ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r →
      (∀ i : Fin (k + 1),
        ‖siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t i -
          siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀ i‖ ≤ Γ.ρJ ∧
        ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t i -
          nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀ i‖ ≤ Γ.ρJ) →
      |rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Z υ t| ≤ Γ.Mυ - 1 := by
  intro t ht hdt hball hgr
  classical
  set Z₀ := historyOf T T' b k pn Γ.box.Tera
  have htk0 : 0 ≤ T.pl.t k := hSF.tk_nonneg
  have ht0 : 0 ≤ t₀ := htk0.trans ht₀
  obtain ⟨L, hL0, hLip, hsmall⟩ := hSF.lipSmall
  have hId := local_step_aux_lawIdent Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η hη ht₀ hroom hrun
      hB' hSF pd hpd hsv hcons hpre hpost
    hclampZ htrajZ t₀ ⟨ht₀, le_rfl⟩
  have hanchor : |rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Z₀ (rateHist T') t₀| ≤ Γ.Mυ - 2 := by
    rw [← hId]; exact hSF.hist_rate t₀ ⟨ht0, le_rfl⟩
  set S :
      Set (ℝ × E (frameOf T b k pn Γ.box.Tera) ×
        (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ×
        (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2))) :=
    Icc 0 Γ.box.Tera ×ˢ Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ ×ˢ univ ×ˢ univ
  set w : ℝ × E (frameOf T b k pn Γ.box.Tera) ×
      (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ×
      (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) :=
    (t, Z t, siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t,
      nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t)
  set w₀ : ℝ × E (frameOf T b k pn Γ.box.Tera) ×
      (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ×
      (Fin ((frameOf T b k pn Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) :=
    (t₀, Z₀ t₀, siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z₀
      (rateHist T') t₀, nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) Z₀ (rateHist T') t₀)
  have hwS : w ∈ S := ⟨⟨ht0.trans ht.1, ht.2.trans hT₁'⟩, hZ.mem t ht, mem_univ _, mem_univ _⟩
  have hw₀S : w₀ ∈ S :=
    ⟨⟨ht0, hT₁.trans hT₁'⟩, hSF.mem t₀ ⟨ht0, le_rfl⟩ (mem_closedBall_self hSF.r_pos.le),
        mem_univ _, mem_univ _⟩
  have hdiff := hLip pd hpd hsv w hwS w₀ hw₀S
  have hρJ := hSF.ρJ_pos.le
  have hJ : ‖siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t -
      siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z₀
      (rateHist T') t₀‖ ≤ Γ.ρJ :=
    (pi_norm_le_iff_of_nonneg hρJ).2 fun i ↦ by rw [Pi.sub_apply]; exact (hgr i).1
  have hD : ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t -
      nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z₀
      (rateHist T') t₀‖ ≤ Γ.ρJ :=
    (pi_norm_le_iff_of_nonneg hρJ).2 fun i ↦ by rw [Pi.sub_apply]; exact (hgr i).2
  have hz : ‖Z t - Z₀ t₀‖ ≤ Γ.r := by rw [← dist_eq_norm]; exact hball
  have htt : ‖t - t₀‖ ≤ Γ.ρJ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; exact hdt
  have hnorm : ‖w - w₀‖ ≤ Γ.r + 3 * Γ.ρJ := by
    have e : w - w₀ = (t - t₀, Z t - Z₀ t₀,
        siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t -
        siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z₀
        (rateHist T') t₀,
        nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z υ t -
          nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z₀
          (rateHist T') t₀) := rfl
    rw [e]
    refine (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩) <;>
        simp only <;> linarith [hSF.r_pos]
  have hinc : |rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Z υ t - rateMap (frameOf T b k pn Γ.box.Tera) Kop
      Pr κc (recipeOps g Pr κc χ₀ hχ) (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Z₀
      (rateHist T') t₀| ≤ 1 := by
    have h1 : |lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w.1 w.2.1 w.2.2.1 w.2.2.2 -
        lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ w₀.1 w₀.2.1 w₀.2.2.1 w₀.2.2.2| ≤
        L * ‖w - w₀‖ := hdiff
    have h2 : L * ‖w - w₀‖ ≤ L * (Γ.r + 3 * Γ.ρJ) := mul_le_mul_of_nonneg_left hnorm hL0
    exact (h1.trans (h2.trans hsmall))
  have :=
    abs_sub_abs_le_abs_sub (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Z υ t)
        (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Z₀ (rateHist T') t₀)
  linarith

/-- The first component of a path in a product has the first component of its derivative. -/
private theorem local_step_aux_gluedRows_aux_fst {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : ℝ → A × B} {f' : A × B} {s : Set ℝ} {x : ℝ} (h : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun t ↦ (f t).1) f'.1 s x := by
  have := h.hasFDerivWithinAt.fst.hasDerivWithinAt
  simpa using this

/-- The second component of a path in a product has the second component of its derivative. -/
private theorem local_step_aux_gluedRows_aux_snd {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : ℝ → A × B} {f' : A × B} {s : Set ℝ} {x : ℝ} (h : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun t ↦ (f t).2) f'.2 s x := by
  have := h.hasFDerivWithinAt.snd.hasDerivWithinAt
  simpa using this

/-- Derivatives within `[a, b]` and within `[b, c]` glue to derivatives within `[a, c]`. -/
private theorem local_step_aux_gluedRows_aux_join {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    {f f' : ℝ → V} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h1 : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (h2 : ∀ t ∈ Icc b c, HasDerivWithinAt f (f' t) (Icc b c) t) :
      ∀ t ∈ Icc a c, HasDerivWithinAt f (f' t) (Icc a c) t := by
  intro t ht
  rcases lt_trichotomy t b with hlt | heq | hgt
  · refine (h1 t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hlt, fun x hx ↦ ⟨hx.2.1, le_of_lt hx.1⟩⟩
  · subst heq
    have := (h1 t ⟨hab, le_rfl⟩).union (h2 t ⟨le_rfl, hbc⟩)
    rwa [Icc_union_Icc_eq_Icc hab hbc] at this
  · refine (h2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, hgt, fun x hx ↦ ⟨le_of_lt hx.1, hx.2.2⟩⟩

/-- Paths that agree up to time `t` give the same dressing coefficients, scale `σ` and conjugation
factor at `t`. -/
private theorem local_step_aux_gluedRows_aux_causal {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀)
    (Z W : ℝ → E F) (υ υ' : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hZW : ∀ s ∈ Icc 0 t, Z s = W s) (hυ : ∀ s ∈ Icc 0 t, υ s = υ' s) :
    (∀ n, n ≤ F.k + 2 → (∀ i, i < n → F.tIn i ≤ t) →
      (∀ y, UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y =
        UltAt F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) t y) ∧
      (∀ (cw : ℕ → ℝ → ℝ) y, UltAtW F cw Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y =
        UltAtW F cw W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) t y) ∧
      nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t =
        nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) t) ∧
    (∀ i : Fin (F.k + 1), F.tIn (i.val + 1) ≤ t →
      (bg F Kop Pr κc ops Z υ (i.val + 1)).U t = (bg F Kop Pr κc ops W υ' (i.val + 1)).U t ∧
      ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t =
        ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops W υ' (i.val + 1)) (kinOf F W i) t ∧
      ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t =
        ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops W υ' (i.val + 1)) (kinOf F W i) t ∧
      (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc =
        (bg F Kop Pr κc ops W υ' (i.val + 1)).toBackground.sigma κc ∧
      conjFactor F Z (i.val + 1) t = conjFactor F W (i.val + 1) t) := by
  obtain ⟨hagree, hfields, -⟩ := tower_causal F Kop Pr κc ops T R γ c r₀ hF Z W υ υ' t hZW hυ
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hZt : Z t = W t := hZW t htt
  have hnode : ∀ m s, Z s = W s → nodeN F Z m s = nodeN F W m s := by
    intro m s hs; unfold nodeN nodeOf; rw [hs]
  have hxc : xcOf F Z t = xcOf F W t := by change (Z t).2.2.2.1 = (W t).2.2.2.1; rw [hZt]
  refine ⟨fun n _ htIn ↦ ?_, fun i hi ↦ ?_⟩
  · have hUlt : ∀ y, UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y =
        UltAt F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) t y := by
      intro y
      rw [tower_layers_reg_aux_UltAt_eq, tower_layers_reg_aux_UltAt_eq, hυ t htt, hxc]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hfields i.val t htt (htIn i.val i.isLt)).2.2, hnode i.val t hZt]
    have hUltW : ∀ (cw : ℕ → ℝ → ℝ) y, UltAtW F cw Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y =
        UltAtW F cw W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) t y := by
      intro cw y
      rw [tower_layers_reg_aux_UltAtW_eq, tower_layers_reg_aux_UltAtW_eq, hυ t htt, hxc]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hfields i.val t htt (htIn i.val i.isLt)).2.2, hnode i.val t hZt]
    exact ⟨hUlt, hUltW, by unfold nodeVelOf; rw [hUlt, hnode n t hZt]⟩
  · have hA := hagree i hi
    have hBg := hA.1.2.2.2
    refine ⟨(hBg t ⟨hi, le_rfl⟩).2.1, ?_, ?_, ?_, ?_⟩
    · have hc := ops.causal (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1))
          (bg F Kop Pr κc ops W υ' (i.val + 1))
        (kinOf F Z i) (kinOf F W i) (F.Nof i.val) t (show F.tIn (i.val + 1) =
          F.tIn (i.val + 1) from rfl) (show F.tIn (i.val + 1) ≤ t from hi) hA
      exact hc.2.2.1
    · have hc := ops.causal (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1))
          (bg F Kop Pr κc ops W υ' (i.val + 1))
        (kinOf F Z i) (kinOf F W i) (F.Nof i.val) t (show F.tIn (i.val + 1) =
          F.tIn (i.val + 1) from rfl) (show F.tIn (i.val + 1) ≤ t from hi) hA
      exact hc.2.2.2
    · have hT : (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.Th (F.tIn (i.val + 1)) =
          (bg F Kop Pr κc ops W υ' (i.val + 1)).toBackground.Th (F.tIn (i.val + 1)) :=
        (hBg _ ⟨le_rfl, hi⟩).1
      simp only [Background.sigma, Background.Aflat, Background.G]
      rw [show (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.tIn = F.tIn (i.val + 1) from rfl,
        show (bg F Kop Pr κc ops W υ' (i.val + 1)).toBackground.tIn =
          F.tIn (i.val + 1) from rfl, hT]
    · unfold conjFactor
      rw [hnode (i.val + 1) t hZt,
          hnode (i.val + 1) (F.tIn (i.val + 1))
          (hZW _ ⟨(hF.tIn_mem (i.val + 1) (by have := i.isLt; omega)).1, hi⟩)]

/-- The glued path, the history up to `t₀` followed by the Volterra solution, solves the tower
system with the steering law `lawU` on the whole stage interval up to `t₀ + η`. -/
theorem local_step_aux_gluedRows {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η : ℝ)
    (hη : 0 < η) (ht₀ : T.pl.t k ≤ t₀)
    (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (ht₀0 : 0 < t₀)
    (hpre : SolvesStagePre Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hpost : SolvesStagePost Kop χ₀ hχ T T' b k pn c t₀ Γ) (pd : PhaseData)
    (hpd : pd.InBox Γ.box) (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + η) (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hode : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + η)) t)
    (htraj : ∀ t ∈ Icc (T.pl.t k) (t₀ + η),
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T b k pn Γ.box.Tera) (f t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T b k pn Γ.box.Tera) (f t) ∧
        pd.Cfloor < Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) ∧
        Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t) < pd.Chi)) :
    let F := frameOf T b k pn Γ.box.Tera
    let ops := recipeOps g Pr κc χ₀ hχ
    let υf : ℝ → ℝ := rateOf F Kop Pr κc ops (lawU F pd Γ.RJ) t₀ (rateHist T') f
    (∀ t ∈ Icc 0 (t₀ + η), HasDerivWithinAt (ψOf F f) (υf t) (Icc 0 (t₀ + η)) t) ∧
    (∀ s ∈ Icc 0 t₀, υf s = rateHist T' s) ∧
    ContinuousOn υf (Icc 0 (t₀ + η)) ∧
    (∀ t ∈ Icc (T.pl.t k) (t₀ + η),
      HasDerivWithinAt (ψOf F f) (rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) f υf t)
      (Icc (T.pl.t k) (t₀ + η)) t) ∧
    (∀ t ∈ Icc 0 (t₀ + η), HasDerivWithinAt (Om0Of F f)
      (κc * F.base.A0 * Real.sin (ψOf F f t)) (Icc 0 (t₀ + η)) t) ∧
    (∀ t ∈ Icc (T.pl.t k) (t₀ + η), HasDerivWithinAt (cOf F f)
      (inner ℝ (frameE2 (ψOf F f t))
        (UltAtW F (Tower.TowerData.cwt T') f υf (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops f υf (F.k + 2)) t (xcOf F f t)))
        (Icc (T.pl.t k) (t₀ + η)) t) ∧
    (∀ t ∈ Icc (T.pl.t k) (t₀ + η), HasDerivWithinAt (xcOf F f)
      (UltAtW F (Tower.TowerData.cwt T') f υf (F.k + 2)
        (fieldsUpTo F Kop Pr κc ops f υf (F.k + 2)) t (xcOf F f t)) (Icc (T.pl.t k) (t₀ + η)) t) ∧
    (∀ j : Fin (F.k + 2), ∀ t ∈ Icc (F.tIn j.val) (t₀ + η), HasDerivWithinAt (nodeOf F f j)
      (nodeVelOf F f υf j.val (fieldsUpTo F Kop Pr κc ops f υf j.val) t)
        (Icc (F.tIn j.val) (t₀ + η)) t) ∧
    (∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) (t₀ + η),
      HasDerivWithinAt (XtOf F f i)
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops f υf (i.val + 1)).U t (XtOf F f i t))
        (Icc (F.tIn (i.val + 1)) (t₀ + η)) t) ∧
    (∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) (t₀ + η),
      HasDerivWithinAt (YOf F f i)
        ((fderiv ℝ ((bg F Kop Pr κc ops f υf (i.val + 1)).U t) 0).comp (YOf F f i t))
        (Icc (F.tIn (i.val + 1)) (t₀ + η)) t) ∧
    (∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) (t₀ + η),
      HasDerivWithinAt (YROf F f i)
        ((Layer.ampGenRing
            ((bg F Kop Pr κc ops f υf (i.val + 1)).toBackground.sigma κc *
              ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υf (i.val + 1)) (kinOf F f i) t *
                conjFactor F f (i.val + 1) t)
            ((bg F Kop Pr κc ops f υf (i.val + 1)).toBackground.sigma κc *
              ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υf (i.val + 1)) (kinOf F f i) t *
                (conjFactor F f (i.val + 1) t)⁻¹)
            0).comp (YROf F f i t))
        (Icc (F.tIn (i.val + 1)) (t₀ + η)) t) := by
  intro F ops υf
  classical
  have hFr := hSF.frameOK
  have hbox := hSF.boxOK
  set Z := historyOf T T' b k pn Γ.box.Tera
  have htk0 : 0 ≤ T.pl.t k := hSF.tk_nonneg
  have ht0 : 0 ≤ t₀ := htk0.trans ht₀
  have hT'pos : t₀ < t₀ + η := by linarith
  have hRJ : 0 ≤ Γ.RJ := by
    have h := (hSF.gradJ (T.pl.t k) ⟨le_rfl, ht₀⟩ ⟨0, by omega⟩).1
    linarith [(norm_nonneg _).trans h, hSF.ρ_pos]
  obtain ⟨LφU, MφU, -, -, hregU⟩ :=
    lawU_reg F Γ.box hbox Γ.R Γ.γ Γ.c Γ.r₀ hFr.R_nonneg hFr.c_pos hRJ
  have hφU := hregU pd hpd hsv
  have hmemZ : ∀ s ∈ Icc 0 t₀, Z s ∈ Region F Γ.R Γ.γ Γ.c Γ.r₀ :=
    fun s hs ↦ hSF.mem s hs (mem_closedBall_self hSF.r_pos.le)
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInF : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have hm' : m ≤ k + 1 := hm
    have h1 := hFr.tIn_mono m (k + 1) hm'
    rw [hFtIn (k + 1) le_rfl, show T.pl.tIn (k + 1) = T.pl.t k from by rfl] at h1
    exact h1
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hFr.tIn_mem m hm).1
  have hclampZ : ClampsInactive F Kop Pr κc ops pd Γ.RJ Z (rateHist T') (T.pl.t k) t₀ := by
    intro t ht
    refine ⟨fun i ↦ ⟨by linarith [(hSF.gradJ t ht i).1, hSF.ρ_pos],
        by linarith [(hSF.gradJ t ht i).2, hSF.ρ_pos]⟩, ?_⟩
    have h := hSF.den t ht (Z t) (mem_closedBall_self hSF.r_pos.le) pd hpd (slowOf pd t)
    have h' := (abs_le.mp h).2
    have h2 := hSF.sigW_ok t ht (Z t) (mem_closedBall_self hSF.r_pos.le)
    linarith
  have htrajZ : ∀ t ∈ Icc (T.pl.t k) t₀,
      (slowOf pd t < svOf pd ∧ parentXi F (Z t) ≠ 0) ∨
      (pd.levFloor < level F (Z t) ∧ pd.Cfloor < Cof F pd.psi0 (Z t) ∧
        Cof F pd.psi0 (Z t) < pd.Chi) := by
    intro t ht
    have h := htraj t ⟨ht.1, ht.2.trans hT'pos.le⟩
    rwa [hadm.hist t ⟨htk0.trans ht.1, ht.2⟩] at h
  have hlaw := local_step_aux_lawIdent Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η hη ht₀ hroom hrun
      hB' hSF pd hpd hsv hcons hpre hpost
    hclampZ htrajZ
  have hcompat : rateHist T' t₀ = rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) Z (rateHist T') t₀ :=
    hlaw t₀ ⟨ht₀, le_rfl⟩
  obtain ⟨hυfc, hυfh, hυff⟩ :=
    rate_spec F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr LφU MφU (lawU F pd Γ.RJ) hφU
    t₀ (t₀ + η) Z f (rateHist T') ht0 hT'pos.le hroom hSF.cont hmemZ hSF.histOK hcompat hadm
  obtain ⟨rψ, rOm, rc0, rxc, rnode, rlay⟩ :=
    local_step_aux_histRows Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ ht₀ hrun hB' hSF ht₀0
  have hcaus := fun t (ht : t ∈ Icc 0 t₀) ↦
    local_step_aux_gluedRows_aux_causal F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr Z f
      (rateHist T') υf t ht.1
      (fun s hs ↦ (hadm.hist s ⟨hs.1, hs.2.trans ht.2⟩).symm) (fun s hs ↦
        (hυfh s ⟨hs.1, hs.2.trans ht.2⟩).symm)
  have hfeq : ∀ t ∈ Icc 0 t₀, f t = Z t := hadm.hist
  have hG : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt f (G0 F Kop Pr κc ops (lawU F pd Γ.RJ) (Tower.TowerData.cwt T') t f υf)
      (Icc t₀ (t₀ + η)) t := hode
  have cψ : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt (ψOf F f) (rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) f υf t)
      (Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ local_step_aux_gluedRows_aux_fst (hG t ht)
  have cOm : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt (Om0Of F f) (κc * F.base.A0 * Real.sin (ψOf F f t)) (Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ local_step_aux_gluedRows_aux_fst (local_step_aux_gluedRows_aux_snd (hG t ht))
  have cc0 : ∀ t ∈ Icc t₀ (t₀ + η), HasDerivWithinAt (cOf F f)
      (inner ℝ (frameE2 (ψOf F f t))
        (UltAtW F (Tower.TowerData.cwt T') f υf (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops f υf (F.k + 2)) t (xcOf F f t))) (Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ local_step_aux_gluedRows_aux_fst
      (local_step_aux_gluedRows_aux_snd (local_step_aux_gluedRows_aux_snd (hG t ht)))
  have cxc : ∀ t ∈ Icc t₀ (t₀ + η), HasDerivWithinAt (xcOf F f)
      (UltAtW F (Tower.TowerData.cwt T') f υf (F.k + 2)
        (fieldsUpTo F Kop Pr κc ops f υf (F.k + 2)) t (xcOf F f t)) (Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ local_step_aux_gluedRows_aux_fst
      (local_step_aux_gluedRows_aux_snd
        (local_step_aux_gluedRows_aux_snd (local_step_aux_gluedRows_aux_snd (hG t ht))))
  have cnodes : ∀ t ∈ Icc t₀ (t₀ + η), HasDerivWithinAt (fun s ↦ (f s).2.2.2.2.1)
      (fun j : Fin (F.k + 2) ↦ nodeVelOf F f υf j.val (fieldsUpTo F Kop Pr κc ops f υf j.val) t)
        (Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ local_step_aux_gluedRows_aux_fst
      (local_step_aux_gluedRows_aux_snd
        (local_step_aux_gluedRows_aux_snd
          (local_step_aux_gluedRows_aux_snd (local_step_aux_gluedRows_aux_snd (hG t ht)))))
  have cnode : ∀ j : Fin (F.k + 2), ∀ t ∈ Icc t₀ (t₀ + η), HasDerivWithinAt (nodeOf F f j)
      (nodeVelOf F f υf j.val (fieldsUpTo F Kop Pr κc ops f υf j.val) t) (Icc t₀ (t₀ + η)) t :=
    fun j t ht ↦ (hasDerivWithinAt_pi.1 (cnodes t ht) j)
  have clays : ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt (fun s ↦ (f s).2.2.2.2.2)
      (G0 F Kop Pr κc ops (lawU F pd Γ.RJ) (Tower.TowerData.cwt T') t f υf).2.2.2.2.2
      (Icc t₀ (t₀ + η)) t :=
    fun t ht ↦ local_step_aux_gluedRows_aux_snd
      (local_step_aux_gluedRows_aux_snd
        (local_step_aux_gluedRows_aux_snd
          (local_step_aux_gluedRows_aux_snd (local_step_aux_gluedRows_aux_snd (hG t ht)))))
  have clay : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ (t₀ + η),
      HasDerivWithinAt (XtOf F f i)
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops f υf (i.val + 1)).U t (XtOf F f i t)) (Icc t₀ (t₀ + η)) t ∧
      HasDerivWithinAt (YOf F f i)
        ((fderiv ℝ ((bg F Kop Pr κc ops f υf (i.val + 1)).U t) 0).comp (YOf F f i t))
        (Icc t₀ (t₀ + η)) t ∧
      HasDerivWithinAt (YROf F f i)
        ((Layer.ampGenRing
            ((bg F Kop Pr κc ops f υf (i.val + 1)).toBackground.sigma κc *
              ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υf (i.val + 1)) (kinOf F f i) t *
                conjFactor F f (i.val + 1) t)
            ((bg F Kop Pr κc ops f υf (i.val + 1)).toBackground.sigma κc *
              ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υf (i.val + 1)) (kinOf F f i) t *
                (conjFactor F f (i.val + 1) t)⁻¹)
            0).comp (YROf F f i t)) (Icc t₀ (t₀ + η)) t := by
    intro i t ht
    have h := hasDerivWithinAt_pi.1 (clays t ht) i
    exact ⟨local_step_aux_gluedRows_aux_fst h,
        local_step_aux_gluedRows_aux_fst (local_step_aux_gluedRows_aux_snd h),
      local_step_aux_gluedRows_aux_snd (local_step_aux_gluedRows_aux_snd h)⟩
  have eψ : ∀ t ∈ Icc 0 t₀, ψOf F f t = ψOf F Z t := fun t ht ↦ by
    change (f t).1 = (Z t).1; rw [hfeq t ht]
  have hψZ : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt (ψOf F f) (υf t) (Icc 0 t₀) t := fun t ht ↦
    ((rψ t ht).congr (fun s hs ↦ eψ s hs) (eψ t ht)).congr_deriv (hυfh t ht).symm
  have hOmZ : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt (Om0Of F f) (κc * F.base.A0 * Real.sin (ψOf F f t))
      (Icc 0 t₀) t := by
    intro t ht
    refine ((rOm t ht).congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
    · change (f s).2.1 = (Z s).2.1; rw [hfeq s hs]
    · change (f t).2.1 = (Z t).2.1; rw [hfeq t ht]
    · change κc * F.base.A0 * Real.sin (ψOf F Z t) = _; rw [eψ t ht]
  have hc0Z : ∀ t ∈ Icc (T.pl.t k) t₀, HasDerivWithinAt (cOf F f)
      (inner ℝ (frameE2 (ψOf F f t))
        (UltAtW F (Tower.TowerData.cwt T') f υf (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops f υf (F.k + 2)) t (xcOf F f t))) (Icc (T.pl.t k) t₀) t := by
    intro t ht
    have ht' : t ∈ Icc 0 t₀ := ⟨htk0.trans ht.1, ht.2⟩
    obtain ⟨-, hUW, -⟩ := (hcaus t ht').1 (F.k + 2) le_rfl (fun i hi ↦
        (htInF i (by omega)).trans ht.1)
    have hU := hUW (Tower.TowerData.cwt T')
    refine (((rc0 t ht').mono (Icc_subset_Icc_left htk0)).congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
    · change (f s).2.2.1 = (Z s).2.2.1; rw [hfeq s ⟨htk0.trans hs.1, hs.2⟩]
    · change (f t).2.2.1 = (Z t).2.2.1; rw [hfeq t ht']
    · change inner ℝ (frameE2 (ψOf F Z t))
          (UltAtW F (Tower.TowerData.cwt T') Z (rateHist T') (F.k + 2)
            (fieldsUpTo F Kop Pr κc ops Z (rateHist T') (F.k + 2)) t (xcOf F Z t)) = _
      rw [eψ t ht', hU, show xcOf F Z t =
          xcOf F f t from by change (Z t).2.2.2.1 = (f t).2.2.2.1; rw [hfeq t ht']]
  have hxcZ : ∀ t ∈ Icc (T.pl.t k) t₀, HasDerivWithinAt (xcOf F f)
      (UltAtW F (Tower.TowerData.cwt T') f υf (F.k + 2)
        (fieldsUpTo F Kop Pr κc ops f υf (F.k + 2)) t (xcOf F f t)) (Icc (T.pl.t k) t₀) t := by
    intro t ht
    have ht' : t ∈ Icc 0 t₀ := ⟨htk0.trans ht.1, ht.2⟩
    obtain ⟨-, hUW, -⟩ := (hcaus t ht').1 (F.k + 2) le_rfl (fun i hi ↦
        (htInF i (by omega)).trans ht.1)
    have hU := hUW (Tower.TowerData.cwt T')
    refine (((rxc t ht').mono (Icc_subset_Icc_left htk0)).congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
    · change (f s).2.2.2.1 = (Z s).2.2.2.1; rw [hfeq s ⟨htk0.trans hs.1, hs.2⟩]
    · change (f t).2.2.2.1 = (Z t).2.2.2.1; rw [hfeq t ht']
    · change UltAtW F (Tower.TowerData.cwt T') Z (rateHist T') (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops Z (rateHist T') (F.k + 2)) t (xcOf F Z t) = _
      rw [hU, show xcOf F Z t =
          xcOf F f t from by change (Z t).2.2.2.1 = (f t).2.2.2.1; rw [hfeq t ht']]
  have hnodeZ : ∀ j : Fin (F.k + 2), ∀ t ∈ Icc (F.tIn j.val) t₀, HasDerivWithinAt (nodeOf F f j)
      (nodeVelOf F f υf j.val (fieldsUpTo F Kop Pr κc ops f υf j.val) t)
        (Icc (F.tIn j.val) t₀) t := by
    intro j t ht
    have ht' : t ∈ Icc 0 t₀ := ⟨(htIn0 j.val (by omega)).trans ht.1, ht.2⟩
    obtain ⟨-, -, hv⟩ := (hcaus t ht').1 j.val (by omega) (fun i hi ↦
        (hFr.tIn_mono i j.val hi.le).trans ht.1)
    refine ((rnode j t ht).congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
    · change (f s).2.2.2.2.1 j =
          (Z s).2.2.2.2.1 j; rw [hfeq s ⟨(htIn0 j.val (by omega)).trans hs.1, hs.2⟩]
    · change (f t).2.2.2.2.1 j = (Z t).2.2.2.2.1 j; rw [hfeq t ht']
    · exact hv
  have hlayZ : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) t₀,
      HasDerivWithinAt (XtOf F f i)
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops f υf (i.val + 1)).U t (XtOf F f i t)) (Icc (F.tIn (i.val + 1)) t₀) t ∧
      HasDerivWithinAt (YOf F f i)
        ((fderiv ℝ ((bg F Kop Pr κc ops f υf (i.val + 1)).U t) 0).comp (YOf F f i t))
        (Icc (F.tIn (i.val + 1)) t₀) t ∧
      HasDerivWithinAt (YROf F f i)
        ((Layer.ampGenRing
            ((bg F Kop Pr κc ops f υf (i.val + 1)).toBackground.sigma κc *
              ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υf (i.val + 1)) (kinOf F f i) t *
                conjFactor F f (i.val + 1) t)
            ((bg F Kop Pr κc ops f υf (i.val + 1)).toBackground.sigma κc *
              ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υf (i.val + 1)) (kinOf F f i) t *
                (conjFactor F f (i.val + 1) t)⁻¹)
            0).comp (YROf F f i t)) (Icc (F.tIn (i.val + 1)) t₀) t := by
    intro i t ht
    have ht' : t ∈ Icc 0 t₀ := ⟨(htIn0 _ (by omega)).trans ht.1, ht.2⟩
    obtain ⟨hU, had, hbd, hσ, hcj⟩ := (hcaus t ht').2 i ht.1
    have eL : ∀ s ∈ Icc (F.tIn (i.val + 1)) t₀, (f s).2.2.2.2.2 i = (Z s).2.2.2.2.2 i :=
      fun s hs ↦ by
      rw [hfeq s ⟨(htIn0 _ (by omega)).trans hs.1, hs.2⟩]
    obtain ⟨r1, r2, r3⟩ := rlay i t ht
    refine ⟨((r1.congr (fun s hs ↦ ?_) ?_)).congr_deriv ?_,
        ((r2.congr (fun s hs ↦ ?_) ?_)).congr_deriv ?_,
        ((r3.congr (fun s hs ↦ ?_) ?_)).congr_deriv ?_⟩
    · change ((f s).2.2.2.2.2 i).1 = ((Z s).2.2.2.2.2 i).1; rw [eL s hs]
    · change ((f t).2.2.2.2.2 i).1 = ((Z t).2.2.2.2.2 i).1; rw [eL t ht]
    · change Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops Z (rateHist T') (i.val + 1)).U t (XtOf F Z i t) = _
      rw [BoussinesqBlowup.Evolution.Tower.local_step_repack_core_aux_truncField _ _ _ _ t _ hU,
          show XtOf F Z i t = XtOf F f i
          t from by change ((Z t).2.2.2.2.2 i).1 = ((f t).2.2.2.2.2 i).1; rw [eL t ht]]
    · change ((f s).2.2.2.2.2 i).2.1 = ((Z s).2.2.2.2.2 i).2.1; rw [eL s hs]
    · change ((f t).2.2.2.2.2 i).2.1 = ((Z t).2.2.2.2.2 i).2.1; rw [eL t ht]
    · change (fderiv ℝ ((bg F Kop Pr κc ops Z (rateHist T') (i.val + 1)).U t) 0).comp
          (YOf F Z i t) = _
      rw [hU, show YOf F Z i t =
          YOf F f i
            t from by change ((Z t).2.2.2.2.2 i).2.1 = ((f t).2.2.2.2.2 i).2.1; rw [eL t ht]]
    · change ((f s).2.2.2.2.2 i).2.2 = ((Z s).2.2.2.2.2 i).2.2; rw [eL s hs]
    · change ((f t).2.2.2.2.2 i).2.2 = ((Z t).2.2.2.2.2 i).2.2; rw [eL t ht]
    · change (Layer.ampGenRing
            ((bg F Kop Pr κc ops Z (rateHist T') (i.val + 1)).toBackground.sigma κc *
              ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z (rateHist T') (i.val + 1))
                (kinOf F Z i) t * conjFactor F Z (i.val + 1) t)
            ((bg F Kop Pr κc ops Z (rateHist T') (i.val + 1)).toBackground.sigma κc *
              ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z (rateHist T') (i.val + 1))
                (kinOf F Z i) t *
                (conjFactor F Z (i.val + 1) t)⁻¹)
            0).comp (YROf F Z i t) = _
      rw [hσ, had, hbd, hcj, show YROf F Z i t =
          YROf F f i
            t from by change ((Z t).2.2.2.2.2 i).2.2 = ((f t).2.2.2.2.2 i).2.2; rw [eL t ht]]
  have hψlaw : ∀ t ∈ Icc (T.pl.t k) t₀,
      HasDerivWithinAt (ψOf F f) (rateMap F Kop Pr κc ops (lawU F pd Γ.RJ) f υf t)
      (Icc (T.pl.t k) t₀) t := by
    intro t ht
    have ht' : t ∈ Icc 0 t₀ := ⟨htk0.trans ht.1, ht.2⟩
    refine ((hψZ t ht').mono (Icc_subset_Icc_left htk0)).congr_deriv ?_
    change rateOf F Kop Pr κc ops (lawU F pd Γ.RJ) t₀ (rateHist T') f t = _
    rw [hυfh t ht', show rateHist T' t = deriv T'.pl.ψ t from rfl, hlaw t ht]
    obtain ⟨-, -, hgr⟩ := tower_causal F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr Z f
        (rateHist T') υf t
      (fun s hs ↦ (hfeq s ⟨hs.1, hs.2.trans ht.2⟩).symm) (fun s hs ↦
        (hυfh s ⟨hs.1, hs.2.trans ht.2⟩).symm)
    obtain ⟨hJ, hD⟩ := hgr t ⟨ht'.1, le_rfl⟩ (fun m hm ↦ (htInF m hm).trans ht.1)
    unfold rateMap
    rw [hJ, hD, hfeq t ht']
  refine ⟨?_, hυfh, hυfc, ?_, ?_, ?_, ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact local_step_aux_gluedRows_aux_join ht0 hT'pos.le hψZ (fun t ht ↦
        (cψ t ht).congr_deriv (hυff t ht).symm)
  · exact local_step_aux_gluedRows_aux_join ht₀ hT'pos.le hψlaw cψ
  · exact local_step_aux_gluedRows_aux_join ht0 hT'pos.le hOmZ cOm
  · exact local_step_aux_gluedRows_aux_join ht₀ hT'pos.le hc0Z cc0
  · exact local_step_aux_gluedRows_aux_join ht₀ hT'pos.le hxcZ cxc
  · exact local_step_aux_gluedRows_aux_join ((htInF j.val (by omega)).trans ht₀) hT'pos.le
        (hnodeZ j) (cnode j)
  · exact local_step_aux_gluedRows_aux_join ((htInF _ (by omega)).trans ht₀) hT'pos.le
        (fun t ht ↦ (hlayZ i t ht).1) (fun t ht ↦ (clay i t ht).1)
  · exact local_step_aux_gluedRows_aux_join ((htInF _ (by omega)).trans ht₀) hT'pos.le
        (fun t ht ↦ (hlayZ i t ht).2.1) (fun t ht ↦ (clay i t ht).2.1)
  · exact local_step_aux_gluedRows_aux_join ((htInF _ (by omega)).trans ht₀) hT'pos.le
        (fun t ht ↦ (hlayZ i t ht).2.2) (fun t ht ↦ (clay i t ht).2.2)

end Evolution
end Ring
end EulerBlowup
