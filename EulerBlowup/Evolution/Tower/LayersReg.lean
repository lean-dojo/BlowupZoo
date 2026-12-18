/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic

public import EulerBlowup.Evolution.Tower.LayersReg.Fields

/-!
# Bounds on the tower layers along admissible paths

Along every admissible path the backgrounds, their Taylor coefficients and the site gradients stay
bounded (`tower_layers_reg`), by induction over the layers with regular ring data `RegDataR` for
each (`tower_layers_reg_aux_main`). The layers at a time depend only on the path up to that time
(`tower_causal`). The construction of the layers, the region and the conditions `FrameOK` and
`HistOK` are in `EulerBlowup.Evolution.Tower.LayersReg.Fields`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution
variable {g : RingGeom} (F : Frame g)
variable (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ) (ops : RingRecipeOps g Pr κc)

/-- Layers beyond the frame are zero. -/
private theorem tower_layers_reg_aux_fieldOf_large (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ)
    (hn : F.k + 1 < n) :
    fieldOf F Kop Pr κc ops Z υ n = ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩ := by
  change layerLF F Kop Pr κc ops Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) = _
  unfold layerLF
  rw [ite_eq_right (by omega), dite_eq_right (by omega)]

/-- Paths that agree at `s` have the same nodes at `s`. -/
private theorem tower_layers_reg_aux_nodeN_congr {Z W : ℝ → E F} {s : ℝ} (h : Z s = W s) (m : ℕ) :
    nodeN F Z m s = nodeN F W m s := by
  unfold nodeN nodeOf; rw [h]

/-- Paths that agree at `s` have the same base layer at `s`. -/
private theorem tower_layers_reg_aux_base_congr {Z W : ℝ → E F} {s : ℝ} (h : Z s = W s) :
    (baseLF F Pr Z).Gam s = (baseLF F Pr W).Gam s ∧ (baseLF F Pr Z).om s = (baseLF F Pr W).om s ∧
      (baseLF F Pr Z).v s = (baseLF F Pr W).v s := by
  have h1 : ψOf F Z s = ψOf F W s := by unfold ψOf; rw [h]
  have h2 : Om0Of F Z s = Om0Of F W s := by unfold Om0Of; rw [h]
  have h3 : cOf F Z s = cOf F W s := by unfold cOf; rw [h]
  have h4 : xcOf F Z s = xcOf F W s := by unfold xcOf; rw [h]
  have h5 : nodeOf F Z ⟨0, by omega⟩ s = nodeOf F W ⟨0, by omega⟩ s := by unfold nodeOf; rw [h]
  refine ⟨?_, ?_, ?_⟩
  · change (fun x ↦ F.base.Theta0 *
        Real.sin
        (F.base.N0 * (inner ℝ (frameE2 (ψOf F Z s)) (nodeOf F Z ⟨0, by omega⟩ s + x - xcOf F Z s) +
        cOf F Z s)) * Pr.f (F.rbase.ell0⁻¹ • (nodeOf F Z ⟨0, by omega⟩ s + x))) =
      fun x ↦ F.base.Theta0 * Real.sin
        (F.base.N0 * (inner ℝ (frameE2 (ψOf F W s)) (nodeOf F W ⟨0, by omega⟩ s + x - xcOf F W s) +
        cOf F W s)) * Pr.f (F.rbase.ell0⁻¹ • (nodeOf F W ⟨0, by omega⟩ s + x))
    rw [h1, h3, h4, h5]
  · change (fun x ↦ -(g.rad (nodeOf F Z ⟨0, by omega⟩ s + x))⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f (Om0Of F Z s)
        (fun y ↦ inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s) y) (nodeOf F Z
          ⟨0, by omega⟩ s + x)) =
      fun x ↦ -(g.rad (nodeOf F W ⟨0, by omega⟩ s + x))⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f (Om0Of F W s)
        (fun y ↦ inner ℝ (frameE2 (ψOf F W s)) (y - xcOf F W s) + cOf F W s) y) (nodeOf F W
          ⟨0, by omega⟩ s + x)
    rw [h1, h2, h3, h4, h5]
  · change (fun x ↦ vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F Z s)
        (fun y ↦ inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s) y) (nodeOf F Z
          ⟨0, by omega⟩ s + x)) =
      fun x ↦ vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F W s)
        (fun y ↦ inner ℝ (frameE2 (ψOf F W s)) (y - xcOf F W s) + cOf F W s) y) (nodeOf F W
          ⟨0, by omega⟩ s + x)
    rw [h1, h2, h3, h4, h5]

/-- Paths and rates that agree up to `t` give layer `n + 1` agreeing backgrounds and flows. -/
private theorem tower_layers_reg_aux_bgAgree (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (Z W : ℝ → E F) (υ υ' : ℝ → ℝ) (n : ℕ) (hn : n < F.k + 1) (t : ℝ)
    (hZt : ∀ t' ∈ Icc (F.tIn (n + 1)) t, Z t' = W t')
    (hυt : ∀ t' ∈ Icc (F.tIn (n + 1)) t, υ t' = υ' t')
    (hfield : ∀ j < n + 1, ∀ t' ∈ Icc (F.tIn j) t,
      (fieldOf F Kop Pr κc ops Z υ j).Gam t' = (fieldOf F Kop Pr κc ops W υ' j).Gam t' ∧
      (fieldOf F Kop Pr κc ops Z υ j).om t' = (fieldOf F Kop Pr κc ops W υ' j).om t' ∧
      (fieldOf F Kop Pr κc ops Z υ j).v t' = (fieldOf F Kop Pr κc ops W υ' j).v t') :
    DataAgreeR (bg F Kop Pr κc ops Z υ (n + 1)) (bg F Kop Pr κc ops W υ' (n + 1))
      (kinOf F Z ⟨n, hn⟩) (kinOf F W ⟨n, hn⟩) t ∧
    (∀ t' ∈ Icc (F.tIn (n + 1)) t, ∀ y,
      UltAt F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) t' y =
        UltAt F W υ' (n + 1) (fieldsUpTo F Kop Pr κc ops W υ' (n + 1)) t' y) := by
  have hold : ∀ i : Fin (n + 1), ∀ t' ∈ Icc (F.tIn (n + 1)) t,
      (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).Gam t' =
        (fieldsUpTo F Kop Pr κc ops W υ' (n + 1) i).Gam t' ∧
      (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).om t' =
        (fieldsUpTo F Kop Pr κc ops W υ' (n + 1) i).om t' ∧
      (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).v t' =
        (fieldsUpTo F Kop Pr κc ops W υ' (n + 1) i).v t' := by
    intro i t' ht'
    rw [fieldsUpTo_apply, fieldsUpTo_apply]
    exact hfield i.val i.isLt t' ⟨(hmono i.val (n + 1) i.isLt.le).trans ht'.1, ht'.2⟩
  have hUlt : ∀ t' ∈ Icc (F.tIn (n + 1)) t, ∀ y,
      UltAt F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) t' y =
        UltAt F W υ' (n + 1) (fieldsUpTo F Kop Pr κc ops W υ' (n + 1)) t' y := by
    intro t' ht' y
    have hz := hZt t' ht'
    unfold UltAt vStAt xcOf
    rw [hυt t' ht', hz]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hold i t' ht').2.2, tower_layers_reg_aux_nodeN_congr F hz]
  have hvel : ∀ t' ∈ Icc (F.tIn (n + 1)) t,
      nodeVelOf F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) t' =
        nodeVelOf F W υ' (n + 1) (fieldsUpTo F Kop Pr κc ops W υ' (n + 1)) t' := by
    intro t' ht'
    unfold nodeVelOf
    rw [hUlt t' ht', tower_layers_reg_aux_nodeN_congr F (hZt t' ht')]
  have hagree : DataAgreeR (bg F Kop Pr κc ops Z υ (n + 1)) (bg F Kop Pr κc ops W υ' (n + 1))
      (kinOf F Z ⟨n, hn⟩) (kinOf F W ⟨n, hn⟩) t := by
    refine ⟨⟨rfl, rfl, rfl, fun s' hs' ↦ ⟨?_, ?_, ?_⟩⟩,
        ⟨fun s' hs' ↦ ?_, fun s' hs' s'' hs'' ↦ ⟨?_, ?_⟩⟩,
      fun s' hs' ↦ ⟨tower_layers_reg_aux_nodeN_congr F (hZt s' hs') _, hvel s' hs'⟩⟩
    · funext x
      change F.rbase.GamBar (nodeN F Z (n + 1) s' + x) +
          ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).Gam s'
            (nodeN F Z (n + 1) s' + x - nodeN F Z i.val s') =
        F.rbase.GamBar (nodeN F W (n + 1) s' + x) +
          ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops W υ' (n + 1) i).Gam s'
            (nodeN F W (n + 1) s' + x - nodeN F W i.val s')
      rw [tower_layers_reg_aux_nodeN_congr F (hZt s' hs')]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hold i s' hs').1, tower_layers_reg_aux_nodeN_congr F (hZt s' hs')]
    · funext x
      change UltAt F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) s'
          (nodeN F Z (n + 1) s' + x) -
          nodeVelOf F Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) s' =
        UltAt F W υ' (n + 1) (fieldsUpTo F Kop Pr κc ops W υ' (n + 1)) s'
          (nodeN F W (n + 1) s' + x) -
          nodeVelOf F W υ' (n + 1) (fieldsUpTo F Kop Pr κc ops W υ' (n + 1)) s'
      rw [hUlt s' hs', hvel s' hs', tower_layers_reg_aux_nodeN_congr F (hZt s' hs')]
    · funext x
      change omStAt F Z υ s' (nodeN F Z (n + 1) s' + x) +
          ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops Z υ (n + 1) i).om s'
            (nodeN F Z (n + 1) s' + x - nodeN F Z i.val s') =
        omStAt F W υ' s' (nodeN F W (n + 1) s' + x) +
          ∑ i : Fin (n + 1), (fieldsUpTo F Kop Pr κc ops W υ' (n + 1) i).om s'
            (nodeN F W (n + 1) s' + x - nodeN F W i.val s')
      have hz := hZt s' hs'
      unfold omStAt xcOf
      rw [hυt s' hs', hz, tower_layers_reg_aux_nodeN_congr F hz]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hold i s' hs').2.1, tower_layers_reg_aux_nodeN_congr F hz]
    · change XtOf F Z ⟨n, hn⟩ s' = XtOf F W ⟨n, hn⟩ s'
      unfold XtOf; rw [hZt s' hs']
    · change (YOf F Z ⟨n, hn⟩ s').comp (Ring.inverse (YOf F Z ⟨n, hn⟩ s'')) =
        (YOf F W ⟨n, hn⟩ s').comp (Ring.inverse (YOf F W ⟨n, hn⟩ s''))
      unfold YOf; rw [hZt s' hs', hZt s'' hs'']
    · have hD : ∀ u ∈ Icc (F.tIn (n + 1)) t, conjFactor F Z (n + 1) u =
          conjFactor F W (n + 1) u := fun u hu ↦ by
        unfold conjFactor
        rw [tower_layers_reg_aux_nodeN_congr F (hZt u hu),
            tower_layers_reg_aux_nodeN_congr F (hZt _ ⟨le_rfl, hu.1.trans hu.2⟩)]
      change (conjDiag F Z (n + 1) s').comp
          (((YROf F Z ⟨n, hn⟩ s').comp (Ring.inverse (YROf F Z ⟨n, hn⟩ s''))).comp
            (conjDiagInv F Z (n + 1) s'')) =
        (conjDiag F W (n + 1) s').comp
          (((YROf F W ⟨n, hn⟩ s').comp (Ring.inverse (YROf F W ⟨n, hn⟩ s''))).comp
            (conjDiagInv F W (n + 1) s''))
      unfold conjDiag conjDiagInv YROf
      rw [hD s' hs', hD s'' hs'', hZt s' hs', hZt s'' hs'']
  exact ⟨hagree, hUlt⟩

/-- Paths and rates that agree up to `t` give the same layer fields at `t`. -/
private theorem tower_layers_reg_aux_causal (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (h0 : 0 ≤ F.tIn 0)
    (Z W : ℝ → E F) (υ υ' : ℝ → ℝ) (s : ℝ)
    (hZW : ∀ t ∈ Icc 0 s, Z t = W t) (hυ : ∀ t ∈ Icc 0 s, υ t = υ' t) :
    ∀ n, ∀ t ∈ Icc (F.tIn n) s,
      (fieldOf F Kop Pr κc ops Z υ n).Gam t = (fieldOf F Kop Pr κc ops W υ' n).Gam t ∧
      (fieldOf F Kop Pr κc ops Z υ n).om t = (fieldOf F Kop Pr κc ops W υ' n).om t ∧
      (fieldOf F Kop Pr κc ops Z υ n).v t = (fieldOf F Kop Pr κc ops W υ' n).v t := by
  have htIn0 : ∀ m, 0 ≤ F.tIn m := fun m ↦ h0.trans (hmono 0 m (Nat.zero_le _))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t ht
  have hZt : ∀ t' ∈ Icc (F.tIn n) t, Z t' = W t' :=
    fun t' ht' ↦ hZW t' ⟨(htIn0 n).trans ht'.1, ht'.2.trans ht.2⟩
  have hυt : ∀ t' ∈ Icc (F.tIn n) t, υ t' = υ' t' :=
    fun t' ht' ↦ hυ t' ⟨(htIn0 n).trans ht'.1, ht'.2.trans ht.2⟩
  rcases n with _ | n
  · rw [tower_layers_reg_aux_fieldOf_zero, tower_layers_reg_aux_fieldOf_zero]
    exact tower_layers_reg_aux_base_congr F Pr (hZt t ⟨ht.1, le_rfl⟩)
  by_cases hn : n < F.k + 1
  swap
  · rw [tower_layers_reg_aux_fieldOf_large F Kop Pr κc ops Z υ (n + 1) (by omega),
      tower_layers_reg_aux_fieldOf_large F Kop Pr κc ops W υ' (n + 1) (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hagree, -⟩ := tower_layers_reg_aux_bgAgree F Kop Pr κc ops hmono Z W υ υ' n hn t hZt hυt
    fun j hj t' ht' ↦ ih j hj t' ⟨ht'.1, ht'.2.trans ht.2⟩
  obtain ⟨hG, hO, -, -⟩ := ops.causal (F.P (n + 1)) (bg F Kop Pr κc ops Z υ (n + 1))
      (bg F Kop Pr κc ops W υ' (n + 1))
    (kinOf F Z ⟨n, hn⟩) (kinOf F W ⟨n, hn⟩) (F.Nof n) t rfl ht.1 hagree
  rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ n hn,
      tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops W υ' n hn]
  refine ⟨hG, hO, ?_⟩
  funext x
  change KN Kop (nodeN F Z (n + 1) t) _ x = KN Kop (nodeN F W (n + 1) t) _ x
  rw [hO, tower_layers_reg_aux_nodeN_congr F (hZt t ⟨ht.1, le_rfl⟩)]

/-- The base swirl is smooth with finite `C^Mx` norm. -/
theorem tower_layers_reg_aux_GamBar (Mx : ℕ) :
    ∃ CΓ : ℝ, 0 ≤ CΓ ∧ ContDiff ℝ ∞ (fun y : R2 ↦ F.rbase.GamBar y) ∧
      Analysis.cnorm Mx (fun y : R2 ↦ F.rbase.GamBar y) ≤ ENNReal.ofReal CΓ := by
  obtain ⟨-, hsm, -⟩ := tower_layers_reg_aux_steerProf F (g := g)
  have hz : ∀ y : R2, g.R₀ < ‖y‖ → F.rbase.GamBar y = 0 := fun y hy ↦ by
    change F.rbase.Gbar0 * F.rbase.η ‖y‖ = 0
    rw [F.rbase.η_zero ‖y‖ hy.le, mul_zero]
  have hfam : Evolution.SmoothFam (univ : Set Unit) univ (fun _ y ↦ F.rbase.GamBar y) :=
    Evolution.smoothFam_fixed _ _ hsm
  have hcl : IsCompact (closure (Metric.ball (0 : R2) (g.R₀ + 1))) :=
    (isCompact_closedBall 0 (g.R₀ + 1)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨b, hb0, hb⟩ := hfam.exists_cnormOn_le isCompact_univ hcl (Set.subset_univ _) Mx
  refine ⟨b, hb0, hsm, ?_⟩
  rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish (lt_add_one g.R₀) hz Mx]
  exact hb () (Set.mem_univ _)

/-- Along a continuous rate and centre, the stirrer is a smooth family with `C^Mx` bounds. -/
theorem tower_layers_reg_aux_steerPath (Mυ : ℝ) (Mx : ℕ) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (I : Set ℝ) (υ : ℝ → ℝ) (xc : ℝ → R2), ContinuousOn υ I →
    ContinuousOn xc I →
      (∀ t ∈ I, |υ t| ≤ Mυ) → (∀ t ∈ I, g.NodeOK (xc t)) →
      (∀ q : Fin 2, Evolution.SmoothFam I univ (fun t y ↦ vSt F (υ t) (g.rad (xc t)) y q) ∧
        ∀ t ∈ I, Analysis.cnorm Mx (fun y ↦ vSt F (υ t) (g.rad (xc t)) y q) ≤ ENNReal.ofReal Cst) ∧
      Evolution.SmoothFam I univ (fun t y ↦ omSt F (υ t) (g.rad (xc t)) y) ∧
        ∀ t ∈ I, Analysis.cnorm Mx (fun y ↦ omSt F (υ t) (g.rad (xc t)) y) ≤
          ENNReal.ofReal Cst := by
  set P1 : Set (ℝ × ℝ) := {θ | g.r₀ / 2 < θ.2}
  set K1 : Set (ℝ × ℝ) := Icc (-Mυ) Mυ ×ˢ Icc (g.r₀ - g.R₀ / 2) (g.r₀ + g.R₀ / 2)
  have hK1c : IsCompact K1 := isCompact_Icc.prod isCompact_Icc
  have hKP : K1 ⊆ P1 := fun θ hθ ↦ by
    change g.r₀ / 2 < θ.2
    have := hθ.2.1; linarith [g.R₀_le, g.r₀_pos]
  have hVf := fun q ↦ (tower_layers_reg_aux_stV F (g := g) q).1.mono hKP subset_rfl
  have hVz := fun q ↦ (tower_layers_reg_aux_stV F (g := g) q).2
  obtain ⟨hOf', hOz⟩ := tower_layers_reg_aux_stOm F (g := g)
  have hOf := hOf'.mono hKP subset_rfl
  have hρ1 : g.R₀ < g.R₀ + 1 := lt_add_one _
  have hcl : IsCompact (closure (Metric.ball (0 : R2) (g.R₀ + 1))) :=
    (isCompact_closedBall 0 (g.R₀ + 1)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨b0, _, hb0⟩ := (hVf 0).smoothFam.exists_cnormOn_le hK1c hcl (Set.subset_univ _) Mx
  obtain ⟨b1, _, hb1⟩ := (hVf 1).smoothFam.exists_cnormOn_le hK1c hcl (Set.subset_univ _) Mx
  obtain ⟨bO, hbO0, hbO⟩ := hOf.smoothFam.exists_cnormOn_le hK1c hcl (Set.subset_univ _) Mx
  refine ⟨max (max b0 b1) bO, le_max_of_le_right hbO0, fun I υ xc hυ hxc hυb hok ↦ ?_⟩
  set θ : ℝ → ℝ × ℝ := fun t ↦ (υ t, g.rad (xc t))
  have hθc : ContinuousOn θ I := by
    refine hυ.prodMk ?_
    change ContinuousOn (fun t ↦ g.r₀ + (xc t) 1) I
    exact continuousOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp_continuousOn hxc)
  have hθK : Set.MapsTo θ I K1 := by
    intro t ht
    have h1 : |(xc t) 1| ≤ ‖xc t‖ := abs_apply_le_norm _ 1
    have h2 : ‖xc t‖ ≤ g.R₀ / 2 := hok t ht
    obtain ⟨h3, h4⟩ := abs_le.mp h1
    refine ⟨abs_le.mp (hυb t ht), ?_, ?_⟩
    · change g.r₀ - g.R₀ / 2 ≤ g.r₀ + (xc t) 1
      linarith
    · change g.r₀ + (xc t) 1 ≤ g.r₀ + g.R₀ / 2
      linarith
  refine ⟨fun q ↦ ⟨(hVf q).smoothFam.comp_param θ hθc hθK, fun t ht ↦ ?_⟩,
      hOf.smoothFam.comp_param θ hθc hθK, fun t ht ↦ ?_⟩
  · rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρ1 (hVz q (θ t)) Mx]
    fin_cases q
    · exact (hb0 _ (hθK ht)).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_max_left _ _)))
    · exact (hb1 _ (hθK ht)).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_max_right _ _)))
  · rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρ1 (hOz (θ t)) Mx]
    exact (hbO _ (hθK ht)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- `UltAt` unfolded. -/
theorem tower_layers_reg_aux_UltAt_eq (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ) (t : ℝ) (y : R2) :
    UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y =
      vSt F (υ t) (g.rad (xcOf F Z t)) (y - xcOf F Z t) +
        ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).v t (y - nodeN F Z i.val t) := by
  unfold UltAt vStAt
  simp only [fieldsUpTo_apply]

/-- `UltAtW` unfolded. -/
theorem tower_layers_reg_aux_UltAtW_eq (cw : ℕ → ℝ → ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ)
    (t : ℝ) (y : R2) :
    UltAtW F cw Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y =
      vSt F (υ t) (g.rad (xcOf F Z t)) (y - xcOf F Z t) +
        ∑ i : Fin n, cw i.val t • (fieldOf F Kop Pr κc ops Z υ i.val).v t
          (y - nodeN F Z i.val t) := by
  unfold UltAtW vStAt
  simp only [fieldsUpTo_apply]

/-- Adding one layer to the weighted flow. -/
theorem tower_layers_reg_aux_UltAtW_succ (cw : ℕ → ℝ → ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ) (n : ℕ)
    (t : ℝ) (y : R2) :
    UltAtW F cw Z υ (n + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n + 1)) t y =
      UltAtW F cw Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y +
        cw n t • (fieldOf F Kop Pr κc ops Z υ n).v t (y - nodeN F Z n t) := by
  rw [tower_layers_reg_aux_UltAtW_eq, tower_layers_reg_aux_UltAtW_eq, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  abel

/-- The component of a finite sum is the sum of the components. -/
theorem tower_layers_reg_aux_sumApplyFin {n : ℕ} (v : Fin n → R2) (q : Fin 2) :
    (∑ i, v i) q = ∑ i, v i q := by
  norm_num

/-- The background of layer `n` is a smooth family with `C^Mx` bounds `4 (A + n C)`, and its node
velocity is continuous and bounded. -/
private theorem tower_layers_reg_aux_bgFacts (Mυ : ℝ) (Mx : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (C : ℝ), 0 ≤ C → ∀ (T' : ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ),
      ContinuousOn Z (Icc 0 T') → ContinuousOn υ (Icc 0 T') → (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) →
      (∀ s ∈ Icc 0 T', g.NodeOK (xcOf F Z s) ∧ ∀ m, g.NodeOK (nodeN F Z m s)) →
      0 ≤ F.tIn n → (∀ i, i < n → F.tIn i ≤ F.tIn n) →
      (∀ i, i < n →
        Evolution.SmoothFam (Icc (F.tIn i) T') univ (fieldOf F Kop Pr κc ops Z υ i).Gam ∧
        Evolution.SmoothFam (Icc (F.tIn i) T') univ (fieldOf F Kop Pr κc ops Z υ i).om ∧
        (∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn i) T') g.halfPlane
          (fun t y ↦ (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t) q)) ∧
        ∀ t ∈ Icc (F.tIn i) T', Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ i).Gam t) ≤
          ENNReal.ofReal C ∧
          Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ i).om t) ≤ ENNReal.ofReal C ∧
          ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx
            (fun y ↦ (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t) q) ≤
              ENNReal.ofReal C) →
      (Evolution.SmoothFam (Icc (F.tIn n) T') univ (bg F Kop Pr κc ops Z υ n).Th ∧
        Evolution.SmoothFam (Icc (F.tIn n) T') univ (bg F Kop Pr κc ops Z υ n).Om ∧
        ∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn n) T') (Metric.ball (0 : R2) g.R₀)
          (fun t x ↦ (bg F Kop Pr κc ops Z υ n).U t x q)) ∧
      (∀ t ∈ Icc (F.tIn n) T',
        Analysis.cnorm Mx ((bg F Kop Pr κc ops Z υ n).Th t) ≤ ENNReal.ofReal (4 * (A + n * C)) ∧
        Analysis.cnorm Mx ((bg F Kop Pr κc ops Z υ n).Om t) ≤ ENNReal.ofReal (4 * (A + n * C)) ∧
        ∀ q : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun x ↦
          (bg F Kop Pr κc ops Z υ n).U t x q) ≤
          ENNReal.ofReal (4 * (A + n * C))) ∧
      ContinuousOn (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n)) (Icc (F.tIn n) T') ∧
      ∀ t ∈ Icc (F.tIn n) T', ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t‖ ≤
        4 * (A + n * C) := by
  obtain ⟨CΓ, hCΓ0, hΓs, hΓb⟩ := tower_layers_reg_aux_GamBar F (g := g) Mx
  obtain ⟨Cst, hCst0, hst⟩ := tower_layers_reg_aux_steerPath F (g := g) Mυ Mx
  refine ⟨CΓ + Cst, by positivity, ?_⟩
  intro n C hC T' Z υ hZc hυc hυb hok htIn hmono hf
  have hH : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  set I : Set ℝ := Icc (F.tIn n) T'
  have hI0 : I ⊆ Icc 0 T' := Icc_subset_Icc_left htIn
  have hIi : ∀ i, i < n → I ⊆ Icc (F.tIn i) T' := fun i hi ↦ Icc_subset_Icc_left (hmono i hi)
  have hnode : ∀ m, ContinuousOn (nodeN F Z m) (Icc 0 T') := continuousOn_nodeN F hZc
  have hxc : ContinuousOn (xcOf F Z) (Icc 0 T') := continuousOn_xcOf F hZc
  set xn : ℝ → R2 := nodeN F Z n
  have hxnc : ContinuousOn xn I := (hnode n).mono hI0
  have hxnH : ∀ t ∈ I, ∀ x ∈ Metric.ball (0 : R2) g.R₀, x + xn t ∈ g.halfPlane := by
    intro t ht x hx
    have h1 : ‖xn t‖ ≤ g.R₀ / 2 := (hok t (hI0 ht)).2 n
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    have h3 : |(xn t) 1| ≤ ‖xn t‖ := abs_apply_le_norm _ 1
    change -g.r₀ < (x + xn t) 1
    rw [PiLp.add_apply]
    linarith [(abs_le.mp h2).1, (abs_le.mp h3).1, g.R₀_le, g.r₀_pos]
  have hxnHt : ∀ t ∈ I, xn t ∈ g.halfPlane := fun t ht ↦ by
    have := hxnH t ht 0 (Metric.mem_ball_self g.R₀_pos); rwa [zero_add] at this
  obtain ⟨hstV, hstO, hstOb⟩ := hst (Icc 0 T') υ (xcOf F Z) hυc hxc hυb (fun t ht ↦ (hok t ht).1)
  set W : ℕ → ℝ → R2 → R2 := fun i t y ↦ (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t)
  have hUlt : ∀ t y, UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t y =
      vSt F (υ t) (g.rad (xcOf F Z t)) (y - xcOf F Z t) + ∑ i : Fin n, W i.val t y := fun t y ↦
    tower_layers_reg_aux_UltAt_eq F Kop Pr κc ops Z υ n t y
  have hGf : ∀ i : Fin n, Evolution.SmoothFam I univ
      (fieldOf F Kop Pr κc ops Z υ i.val).Gam := fun i ↦
    (hf i.val i.isLt).1.mono (hIi i.val i.isLt) subset_rfl
  have hOf : ∀ i : Fin n, Evolution.SmoothFam I univ
      (fieldOf F Kop Pr κc ops Z υ i.val).om := fun i ↦
    (hf i.val i.isLt).2.1.mono (hIi i.val i.isLt) subset_rfl
  have hWf : ∀ (i : Fin n) (q : Fin 2),
      Evolution.SmoothFam I g.halfPlane (fun t y ↦ W i.val t y q) :=
    fun i q ↦
    ((hf i.val i.isLt).2.2.1 q).mono (hIi i.val i.isLt) subset_rfl
  have hGb : ∀ (i : Fin n), ∀ t ∈ I, Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ i.val).Gam t) ≤
      ENNReal.ofReal C :=
    fun i t ht ↦ ((hf i.val i.isLt).2.2.2 t (hIi i.val i.isLt ht)).1
  have hOb : ∀ (i : Fin n), ∀ t ∈ I, Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ i.val).om t) ≤
      ENNReal.ofReal C :=
    fun i t ht ↦ ((hf i.val i.isLt).2.2.2 t (hIi i.val i.isLt ht)).2.1
  have hWb : ∀ (i : Fin n) (q : Fin 2), ∀ t ∈ I,
      Analysis.cnormOn g.halfPlane Mx (fun y ↦ W i.val t y q) ≤ ENNReal.ofReal C :=
    fun i q t ht ↦ ((hf i.val i.isLt).2.2.2 t (hIi i.val i.isLt ht)).2.2 q
  have hci : ∀ i : Fin n, ContinuousOn (fun t ↦ xn t - nodeN F Z i.val t) I :=
    fun i ↦ hxnc.sub ((hnode i.val).mono hI0)
  have hcst : ContinuousOn (fun t ↦ xn t - xcOf F Z t) I := hxnc.sub (hxc.mono hI0)
  have hstVI : ∀ q : Fin 2,
      Evolution.SmoothFam I univ (fun t y ↦ vSt F (υ t) (g.rad (xcOf F Z t)) y q) := fun q ↦
    (hstV q).1.mono hI0 subset_rfl
  have hstVb : ∀ q : Fin 2, ∀ t ∈ I,
      Analysis.cnorm Mx (fun y ↦ vSt F (υ t) (g.rad (xcOf F Z t)) y q) ≤
      ENNReal.ofReal Cst :=
    fun q t ht ↦ (hstV q).2 t (hI0 ht)
  have hnC : (0 : ℝ) ≤ n * C := by positivity
  have hsumC : ∀ (b : Fin n → ℝ), (∀ i, b i = C) → ∑ i : Fin n, b i = n * C := by
    intro b hb; simp [hb, Finset.sum_const, nsmul_eq_mul]
  have hTh_eq : (bg F Kop Pr κc ops Z υ n).Th = fun t x ↦ F.rbase.GamBar (x + xn t) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).Gam t (x + (xn t - nodeN F Z i.val t)) := by
    funext t x
    change F.rbase.GamBar (xn t + x) + ∑ i : Fin n,
        (fieldsUpTo F Kop Pr κc ops Z υ n i).Gam t (xn t + x - nodeN F Z i.val t) = _
    rw [add_comm (xn t) x]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hThsum : Evolution.SmoothFam I univ (fun t x ↦
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).Gam t (x + (xn t - nodeN F Z i.val t))) :=
    Evolution.smoothFam_sum isOpen_univ Finset.univ (fun i t x ↦
      (fieldOf F Kop Pr κc ops Z υ i.val).Gam t (x + (xn t - nodeN F Z i.val t)))
      fun i _ ↦ tower_layers_reg_aux_famTranslate (hGf i) (hci i)
  have hThΓ : Evolution.SmoothFam I univ (fun t x ↦ F.rbase.GamBar (x + xn t)) :=
    tower_layers_reg_aux_famTranslate (Evolution.smoothFam_fixed I univ hΓs) hxnc
  have hThF : Evolution.SmoothFam I univ (bg F Kop Pr κc ops Z υ n).Th := by
    rw [hTh_eq]; exact Evolution.smoothFam_add isOpen_univ hThΓ hThsum
  have hThb : ∀ t ∈ I, Analysis.cnorm Mx ((bg F Kop Pr κc ops Z υ n).Th t) ≤
      ENNReal.ofReal (CΓ + n * C) := by
    intro t ht
    rw [hTh_eq, ← Analysis.cnormOn_univ]
    have hs := Evolution.cnormOn_sum_le isOpen_univ (Finset.univ : Finset (Fin n))
      (fun i x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).Gam t (x + (xn t - nodeN F Z i.val t)))
      (fun i _ ↦ ((tower_layers_reg_aux_famTranslate (hGf i) (hci i)).smooth t ht))
        (fun _ ↦ C) (fun _ _ ↦ hC)
      (fun i _ ↦ by
        rw [Analysis.cnormOn_univ]; exact tower_layers_reg_aux_cnorm_translate hC (hGb i t ht) _)
    rw [hsumC _ (fun _ ↦ rfl)] at hs
    have hΓ : Analysis.cnormOn univ Mx (fun x ↦ F.rbase.GamBar (x + xn t)) ≤ ENNReal.ofReal CΓ := by
      rw [Analysis.cnormOn_univ]; exact tower_layers_reg_aux_cnorm_translate hCΓ0 hΓb _
    exact Evolution.cnormOn_add_le isOpen_univ (hThΓ.smooth t ht)
        (hThsum.smooth t ht) hCΓ0 hnC hΓ hs
  have hOm_eq : (bg F Kop Pr κc ops Z υ n).Om = fun t x ↦
      omSt F (υ t) (g.rad (xcOf F Z t)) (x + (xn t - xcOf F Z t)) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).om t (x + (xn t - nodeN F Z i.val t)) := by
    funext t x
    change omStAt F Z υ t (xn t + x) + ∑ i : Fin n,
        (fieldsUpTo F Kop Pr κc ops Z υ n i).om t (xn t + x - nodeN F Z i.val t) = _
    unfold omStAt
    rw [add_comm (xn t) x, add_sub_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hOmsum : Evolution.SmoothFam I univ (fun t x ↦
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).om t (x + (xn t - nodeN F Z i.val t))) :=
    Evolution.smoothFam_sum isOpen_univ Finset.univ (fun i t x ↦
      (fieldOf F Kop Pr κc ops Z υ i.val).om t (x + (xn t - nodeN F Z i.val t)))
      fun i _ ↦ tower_layers_reg_aux_famTranslate (hOf i) (hci i)
  have hOmst : Evolution.SmoothFam I univ (fun t x ↦
      omSt F (υ t) (g.rad (xcOf F Z t)) (x + (xn t - xcOf F Z t))) :=
    tower_layers_reg_aux_famTranslate (hstO.mono hI0 subset_rfl) hcst
  have hOmF : Evolution.SmoothFam I univ (bg F Kop Pr κc ops Z υ n).Om := by
    rw [hOm_eq]; exact Evolution.smoothFam_add isOpen_univ hOmst hOmsum
  have hOmb : ∀ t ∈ I, Analysis.cnorm Mx ((bg F Kop Pr κc ops Z υ n).Om t) ≤
      ENNReal.ofReal (Cst + n * C) := by
    intro t ht
    rw [hOm_eq, ← Analysis.cnormOn_univ]
    have hs := Evolution.cnormOn_sum_le isOpen_univ (Finset.univ : Finset (Fin n))
      (fun i x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).om t (x + (xn t - nodeN F Z i.val t)))
      (fun i _ ↦ ((tower_layers_reg_aux_famTranslate (hOf i) (hci i)).smooth t ht))
        (fun _ ↦ C) (fun _ _ ↦ hC)
      (fun i _ ↦ by
        rw [Analysis.cnormOn_univ]; exact tower_layers_reg_aux_cnorm_translate hC (hOb i t ht) _)
    rw [hsumC _ (fun _ ↦ rfl)] at hs
    have hS : Analysis.cnormOn univ Mx (fun x ↦
        omSt F (υ t) (g.rad (xcOf F Z t)) (x + (xn t - xcOf F Z t))) ≤ ENNReal.ofReal Cst := by
      rw [Analysis.cnormOn_univ]; exact tower_layers_reg_aux_cnorm_translate hCst0
          (hstOb t (hI0 ht)) _
    exact Evolution.cnormOn_add_le isOpen_univ (hOmst.smooth t ht) (hOmsum.smooth t ht)
        hCst0 hnC hS hs
  have hvel_eq : ∀ t, nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t =
      vSt F (υ t) (g.rad (xcOf F Z t)) (xn t - xcOf F Z t) + ∑ i : Fin n, W i.val t (xn t) :=
        fun t ↦ hUlt t (xn t)
  have hvelq : ∀ q : Fin 2,
      ContinuousOn (fun t ↦ nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q) I ∧
      ∀ t ∈ I, |nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q| ≤ Cst + n * C := by
    intro q
    have heq : (fun t ↦ nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q) =
        fun t ↦ vSt F (υ t) (g.rad (xcOf F Z t)) (xn t - xcOf F Z t) q + ∑ i : Fin n,
          W i.val t (xn t) q := by
      cas
    rw [heq]
    constructor
    · refine ContinuousOn.add ?_ (continuousOn_finsetSum _ fun i _ ↦ ?_)
      · exact tower_layers_reg_aux_evalPath (hstVI q) hcst (fun _ _ ↦ Set.mem_univ _) []
      · exact tower_layers_reg_aux_evalPath (hWf i q) hxnc hxnHt []
    · intro t ht
      have het := congrFun heq t
      simp only at het
      rw [het]
      have h1 : |vSt F (υ t) (g.rad (xcOf F Z t)) (xn t - xcOf F Z t) q| ≤ Cst :=
        Analysis.abs_iterPartial_le_of_cnorm_le hCst0 (hstVb q t ht) [] (by simp) _
      have h2 : ∀ i : Fin n, |W i.val t (xn t) q| ≤ C := fun i ↦
        Evolution.abs_iterPartial_le_of_cnormOn hC (hWb i q t ht) [] (by simp) _ (hxnHt t ht)
      calc |vSt F (υ t) (g.rad (xcOf F Z t)) (xn t - xcOf F Z t) q + ∑ i : Fin n,
            W i.val t (xn t) q|
          ≤ |vSt F (υ t) (g.rad (xcOf F Z t)) (xn t - xcOf F Z t) q| + |∑ i :
            Fin n, W i.val t (xn t) q| := abs_add_le _ _
        _ ≤ Cst + ∑ i : Fin n, |W i.val t (xn t) q| := add_le_add h1 (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ Cst + ∑ _ : Fin n, C := by gcongr with i; exact h2 i
        _ = Cst + n * C := by rw [hsumC _ (fun _ ↦ rfl)]
  have hvelc : ContinuousOn (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n)) I := by
    have : nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) =
        fun t ↦ (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t 0) • e 0 +
          (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t 1) • e 1 :=
      funext fun t ↦ eq_smul_e_add_smul_e _
    rw [this]
    exact ((hvelq 0).1.smul continuousOn_const).add ((hvelq 1).1.smul continuousOn_const)
  have hvelb : ∀ t ∈ I, ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t‖ ≤
      2 * (Cst + n * C) := by
    intro t ht
    rw [eq_smul_e_add_smul_e (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t)]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    linarith [(hvelq 0).2 t ht, (hvelq 1).2 t ht]
  have hU_eq : ∀ q : Fin 2, (fun t x ↦ (bg F Kop Pr κc ops Z υ n).U t x q) = fun t x ↦
      vSt F (υ t) (g.rad (xcOf F Z t)) (x + (xn t - xcOf F Z t)) q + ∑ i : Fin n,
        W i.val t (x + xn t) q -
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q := by
    intro q; funext t x
    change (UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t (xn t + x) -
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t) q = _
    rw [PiLp.sub_apply, hUlt, PiLp.add_apply, tower_layers_reg_aux_sumApplyFin, add_comm (xn t) x,
        add_sub_assoc x (xn t) (xcOf F Z t)]
  have hUsum : ∀ q : Fin 2, Evolution.SmoothFam I (Metric.ball (0 : R2) g.R₀) (fun t x ↦
      ∑ i : Fin n, W i.val t (x + xn t) q) := fun q ↦
    Evolution.smoothFam_sum Metric.isOpen_ball Finset.univ (fun i t x ↦ W i.val t (x + xn t) q)
      fun i _ ↦ tower_layers_reg_aux_famTranslateOn (hWf i q) hxnc hxnH
  have hUst : ∀ q : Fin 2, Evolution.SmoothFam I (Metric.ball (0 : R2) g.R₀)
      (fun t x ↦ vSt F (υ t) (g.rad (xcOf F Z t)) (x + (xn t - xcOf F Z t)) q) := fun q ↦
    (tower_layers_reg_aux_famTranslate (hstVI q) hcst).mono subset_rfl (Set.subset_univ _)
  have hUcst : ∀ q : Fin 2, Evolution.SmoothFam I (Metric.ball (0 : R2) g.R₀)
      (fun t _ ↦ nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q) :=
        fun q ↦ Evolution.smoothFam_const _ (hvelq q).1
  have hUF : ∀ q : Fin 2, Evolution.SmoothFam I (Metric.ball (0 : R2) g.R₀) (fun t x ↦
      (bg F Kop Pr κc ops Z υ n).U t x q) := by
    intro q; rw [hU_eq q]
    exact Evolution.smoothFam_sub Metric.isOpen_ball
        (Evolution.smoothFam_add Metric.isOpen_ball (hUst q) (hUsum q)) (hUcst q)
  have hUb : ∀ q : Fin 2, ∀ t ∈ I, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun x ↦
      (bg F Kop Pr κc ops Z υ n).U t x q) ≤
      ENNReal.ofReal (Cst + n * C + 2 * (Cst + n * C)) := by
    intro q t ht
    rw [show (fun x ↦ (bg F Kop Pr κc ops Z υ n).U t x q) =
        (fun t x ↦ (bg F Kop Pr κc ops Z υ n).U t x q) t from rfl, hU_eq q]
    have hs := Evolution.cnormOn_sum_le Metric.isOpen_ball (Finset.univ : Finset (Fin n)) (fun i x ↦
        W i.val t (x + xn t) q)
      (fun i _ ↦ ((tower_layers_reg_aux_famTranslateOn (hWf i q) hxnc hxnH).smooth t ht))
      (fun _ ↦ C) (fun _ _ ↦ hC) (fun i _ ↦
        tower_layers_reg_aux_cnormOn_translate hC (hWb i q t ht) (hxnH t ht))
    rw [hsumC _ (fun _ ↦ rfl)] at hs
    have hS : Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun x ↦
        vSt F (υ t) (g.rad (xcOf F Z t)) (x + (xn t - xcOf F Z t)) q) ≤
        ENNReal.ofReal Cst := by
      have h1 := hstVb q t ht
      rw [← Analysis.cnormOn_univ] at h1
      exact tower_layers_reg_aux_cnormOn_translate hCst0 h1 (fun _ _ ↦ Set.mem_univ _)
    have hK : Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun _ ↦
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q) ≤
        ENNReal.ofReal (2 * (Cst + n * C)) :=
      (Evolution.cnormOn_const_le _ _ _).trans
        (ENNReal.ofReal_le_ofReal
          (by linarith [(hvelq q).2 t ht,
               abs_nonneg (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t q)]))
    have hadd := Evolution.cnormOn_add_le Metric.isOpen_ball ((hUst q).smooth t ht)
        ((hUsum q).smooth t ht)
        hCst0 hnC hS hs
    exact Evolution.cnormOn_sub_le Metric.isOpen_ball
        (((hUst q).smooth t ht).add ((hUsum q).smooth t ht))
        ((hUcst q).smooth t ht)
      (by positivity) (by positivity) hadd hK
  have hB : ∀ {x : ℝ}, x ≤ 4 * (CΓ + Cst + n * C) →
      ENNReal.ofReal x ≤ ENNReal.ofReal (4 * (CΓ + Cst + n * C)) := fun h ↦
    ENNReal.ofReal_le_ofReal h
  refine ⟨⟨hThF, hOmF, hUF⟩, fun t ht ↦
      ⟨(hThb t ht).trans (hB (by nlinarith)), (hOmb t ht).trans (hB (by nlinarith)),
    fun q ↦ (hUb q t ht).trans (hB (by nlinarith))⟩, hvelc, fun t ht ↦
      (hvelb t ht).trans (by nlinarith)⟩

/-- `|proj_j ⊗ v| ≤ |v|`. -/
theorem tower_layers_reg_aux_smulRight_norm (j : Fin 2) (v : R2) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) j).smulRight v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have : |x j| ≤ ‖x‖ := abs_apply_le_norm x j
  simpa [Real.norm_eq_abs] using this

/-- The difference of two diagonal maps `diag(1, c)`. -/
theorem tower_layers_reg_aux_diag_sub (c c' : ℝ) :
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (c • e 1)) -
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 0) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (c' • e 1)) =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight ((c - c') • e 1) := by
  rw [add_sub_add_left_eq_sub, sub_smul]
  ext x i
  simp [ContinuousLinearMap.smulRight_apply, smul_sub]

/-- `|diag(1, c)| ≤ 1 + |c|`. -/
private theorem tower_layers_reg_aux_diag_norm (c : ℝ) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (c • e 1)‖ ≤ 1 + |c| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (tower_layers_reg_aux_smulRight_norm 0 _).trans ?_
    rw [show (e 0 : R2) = EuclideanSpace.single 0 1 from rfl, PiLp.norm_single, norm_one]
  · refine (tower_layers_reg_aux_smulRight_norm 1 _).trans ?_
    rw [norm_smul, show (e 1 : R2) = EuclideanSpace.single 1 1 from rfl, PiLp.norm_single, norm_one,
        mul_one, Real.norm_eq_abs]

/-- An allowed node has distance to the axis in `[7 r₀/8, 9 r₀/8]`. -/
theorem tower_layers_reg_aux_rad_bounds {x : R2} (hx : g.NodeOK x) : 7 * g.r₀ / 8 ≤ g.rad x ∧
    g.rad x ≤ 9 * g.r₀ / 8 := by
  have h1 : ‖x‖ ≤ g.R₀ / 2 := hx
  have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  constructor
  · change 7 * g.r₀ / 8 ≤ g.r₀ + x 1; linarith [g.R₀_le]
  · change g.r₀ + x 1 ≤ 9 * g.r₀ / 8; linarith [g.R₀_le]

/-- The conjugation factor and its inverse are continuous and bounded by 2 along allowed nodes. -/
theorem tower_field_aux_cf (Z : ℝ → E F) (n : ℕ) (I : Set ℝ) (hZc : ContinuousOn (nodeN F Z n) I)
    (hok : ∀ u ∈ I, g.NodeOK (nodeN F Z n u)) (hok0 : g.NodeOK (nodeN F Z n (F.tIn n))) :
    ContinuousOn (conjFactor F Z n) I ∧ ContinuousOn (fun u ↦ (conjFactor F Z n u)⁻¹) I ∧
    ∀ u ∈ I, |conjFactor F Z n u| ≤ 2 ∧ |(conjFactor F Z n u)⁻¹| ≤ 2 := by
  obtain ⟨hb1, hb2⟩ := tower_layers_reg_aux_rad_bounds (g := g) hok0
  have hr := g.r₀_pos
  have hcf : ContinuousOn (conjFactor F Z n) I := by
    unfold conjFactor
    refine ContinuousOn.div_const ?_ _
    change ContinuousOn (fun u ↦ g.r₀ + (nodeN F Z n u) 1) I
    exact continuousOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp_continuousOn hZc)
  have hne : ∀ u ∈ I, conjFactor F Z n u ≠ 0 := fun u hu ↦ by
    obtain ⟨ha1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g) (hok u hu)
    unfold conjFactor; exact div_ne_zero (by linarith) (by linarith)
  refine ⟨hcf, hcf.inv₀ hne, fun u hu ↦ ?_⟩
  obtain ⟨ha1, ha2⟩ := tower_layers_reg_aux_rad_bounds (g := g) (hok u hu)
  unfold conjFactor
  have hb0 : 0 < g.rad (nodeN F Z n (F.tIn n)) := by linarith
  have ha0 : 0 < g.rad (nodeN F Z n u) := by linarith
  rw [inv_div, abs_of_pos (div_pos ha0 hb0), abs_of_pos (div_pos hb0 ha0),
      div_le_iff₀ hb0, div_le_iff₀ ha0]
  constructor <;> linarith

/-- The diagonal conjugation maps are continuous and bounded by 3 along allowed nodes. -/
theorem tower_layers_reg_aux_conj (Z : ℝ → E F) (n : ℕ) (I : Set ℝ)
    (hZc : ContinuousOn (nodeN F Z n) I)
    (hok : ∀ u ∈ I, g.NodeOK (nodeN F Z n u)) (hok0 : g.NodeOK (nodeN F Z n (F.tIn n))) :
    ContinuousOn (conjDiag F Z n) I ∧ ContinuousOn (conjDiagInv F Z n) I ∧
    (∀ u ∈ I, ‖conjDiag F Z n u‖ ≤ 3) ∧ ∀ u ∈ I, ‖conjDiagInv F Z n u‖ ≤ 3 := by
  obtain ⟨hcf, hcfi, hcfb⟩ := tower_field_aux_cf F Z n I hZc hok hok0
  have hsm : Continuous fun c : ℝ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (c • (e 1 : R2)) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).continuous).comp
      (continuous_id.smul continuous_const)
  refine ⟨?_, ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · unfold conjDiag
    exact continuousOn_const.add (hsm.comp_continuousOn hcf)
  · unfold conjDiagInv
    exact continuousOn_const.add (hsm.comp_continuousOn hcfi)
  · unfold conjDiag
    exact (tower_layers_reg_aux_diag_norm _).trans (by linarith [(hcfb u hu).1])
  · unfold conjDiagInv
    exact (tower_layers_reg_aux_diag_norm _).trans (by linarith [(hcfb u hu).2])

/-- The jets at 0 of a smooth family with `C^Mx` bounds are continuous and bounded. -/
private theorem tower_layers_reg_aux_jetFacts {I : Set ℝ} {S : Set R2} {f : ℝ → R2 → ℝ}
    (hf : Evolution.SmoothFam I S f) (h0 : (0 : R2) ∈ S)
    {Mx : ℕ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ∈ I, Analysis.cnormOn S Mx (f t) ≤ ENNReal.ofReal C)
    (a b : ℕ) (hab : a + b ≤ Mx) :
    ContinuousOn (fun t ↦ Analysis.mixedPartial a b (f t) 0) I ∧
    ∀ t ∈ I, |Analysis.mixedPartial a b (f t) 0| ≤ C := by
  refine ⟨hf.continuousOn_eval _ h0, fun t ht ↦ ?_⟩
  exact Evolution.abs_iterPartial_le_of_cnormOn hC (hb t ht) _ (by simp; omega) 0 h0

/-- The two diagonal conjugation maps are inverse. -/
theorem tower_layers_reg_aux_conjId (Z : ℝ → E F) (n : ℕ) (u : ℝ) (hc : conjFactor F Z n u ≠ 0) :
    (conjDiag F Z n u).comp (conjDiagInv F Z n u) = ContinuousLinearMap.id ℝ R2 ∧
    (conjDiagInv F Z n u).comp (conjDiag F Z n u) = ContinuousLinearMap.id ℝ R2 := by
  constructor <;>
  · ext x i
    fin_cases i <;> simp [conjDiag, conjDiagInv, ContinuousLinearMap.smulRight_apply, e, hc]

/-- An admissible path stays in the region, with allowed centre and nodes. -/
theorem tower_layers_reg_aux_path {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} {t₀ T' : ℝ} {h Z : ℝ → E F}
    (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hadm : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) :
    (∀ s ∈ Icc 0 T', Z s ∈ Region F R γ c r₀) ∧
    ∀ s ∈ Icc 0 T', g.NodeOK (xcOf F Z s) ∧ ∀ m, g.NodeOK (nodeN F Z m s) := by
  have hreg : ∀ s ∈ Icc 0 T', Z s ∈ Region F R γ c r₀ := by
    intro s hs
    by_cases hst : s ≤ t₀
    · rw [hadm.hist s ⟨hs.1, hst⟩]; exact hhR s ⟨hs.1, hst⟩
    · exact hadm.mem s ⟨le_of_not_ge hst, hs.2⟩
  refine ⟨hreg, fun s hs ↦ ⟨(hreg s hs).2.2.2.1, fun m ↦ ?_⟩⟩
  unfold nodeN
  split
  · exact (hreg s hs).2.2.2.2.1 _
  · exact (hreg s hs).2.2.2.2.1 _

/-- Along an admissible path, each layer gets regular ring data `RegDataR`. -/
private theorem tower_layers_reg_aux_regData (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀)
    (Mx : ℕ) (hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx)
    (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ) (h1 : t₀ ≤ T')
    (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) (hH : HistOK F Kop Pr κc ops h υh t₀ R)
    (hadm : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) (i : Fin (F.k + 1))
    (Cb : ℝ) (hCb : 0 ≤ Cb)
    (hB : Evolution.SmoothFam (Icc (F.tIn (i.val + 1)) T') univ
      (bg F Kop Pr κc ops Z υ (i.val + 1)).Th ∧
      Evolution.SmoothFam (Icc (F.tIn (i.val + 1)) T') univ
        (bg F Kop Pr κc ops Z υ (i.val + 1)).Om ∧
      ∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn (i.val + 1)) T') (Metric.ball (0 : R2) g.R₀)
        (fun t x ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).U t x q))
    (hBb : ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      Analysis.cnorm Mx ((bg F Kop Pr κc ops Z υ (i.val + 1)).Th t) ≤ ENNReal.ofReal Cb ∧
      Analysis.cnorm Mx ((bg F Kop Pr κc ops Z υ (i.val + 1)).Om t) ≤ ENNReal.ofReal Cb ∧
      ∀ q : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun x ↦
        (bg F Kop Pr κc ops Z υ (i.val + 1)).U t x q) ≤
        ENNReal.ofReal Cb)
    (hvel : ContinuousOn (nodeVelOf F Z υ (i.val + 1) (fieldsUpTo F Kop Pr κc ops Z υ (i.val + 1)))
      (Icc (F.tIn (i.val + 1)) T') ∧
      ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
        ‖nodeVelOf F Z υ (i.val + 1) (fieldsUpTo F Kop Pr κc ops Z υ (i.val + 1)) t‖ ≤ Cb)
    (hAf : (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.Aflat =
      (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat) :
    RegDataR Pr (F.P (i.val + 1)) κc (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) T'
      (max (max R (9 * R ^ 2)) Cb)
      (γL F r₀ i ^ 2) c (r₀ i) := by
  set I : Set ℝ := Icc (F.tIn (i.val + 1)) T'
  have htIn0 : 0 ≤ F.tIn (i.val + 1) := (hF.tIn_mem (i.val + 1) (by omega)).1
  have htInt₀ : F.tIn (i.val + 1) ≤ t₀ := hH.tIn_le (i.val + 1) (by omega)
  have hI0 : I ⊆ Icc 0 T' := Icc_subset_Icc_left htIn0
  have hZc : ContinuousOn Z I := hadm.cont.mono hI0
  obtain ⟨hreg', hok'⟩ := tower_layers_reg_aux_path F hhR hadm
  have hreg : ∀ s ∈ I, Z s ∈ Region F R γ c r₀ := fun s hs ↦ hreg' s (hI0 hs)
  have hRI := fun s (hs : s ∈ I) ↦ (hreg s hs).2.2.2.2.2 i
  have hXc : Continuous (fun z : E F ↦ (z.2.2.2.2.2 i).1) :=
    ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))).fst
  have hYc : Continuous (fun z : E F ↦ (z.2.2.2.2.2 i).2.1) :=
    ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))).snd.fst
  have hYRc : Continuous (fun z : E F ↦ (z.2.2.2.2.2 i).2.2) :=
    ((continuous_apply _).comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))).snd.snd
  have hnode : ContinuousOn (nodeN F Z (i.val + 1)) I := continuousOn_nodeN F hZc _
  have hokN : ∀ t ∈ I, g.NodeOK (nodeN F Z (i.val + 1) t) := fun t ht ↦
    (hok' t (hI0 ht)).2 _
  have htInI : F.tIn (i.val + 1) ∈ I := ⟨le_rfl, htInt₀.trans h1⟩
  have hcf : ∀ u ∈ I, conjFactor F Z (i.val + 1) u ≠ 0 := fun u hu ↦ by
    unfold conjFactor
    have h1 := (tower_layers_reg_aux_rad_bounds (g := g) (hokN u hu)).1
    have h2 := (tower_layers_reg_aux_rad_bounds (g := g) (hokN _ htInI)).1
    exact div_ne_zero (by linarith [g.r₀_pos]) (by linarith [g.r₀_pos])
  obtain ⟨hDc, hDic, hDb, hDib⟩ :=
    tower_layers_reg_aux_conj F Z (i.val + 1) I hnode hokN (hokN _ htInI)
  obtain ⟨Φc, Φb, Φid, Φco⟩ := Evolution.Tower.tower_layers_reg_aux_kin (YOf F Z i) I (γL F r₀ i)
    (hYc.comp_continuousOn hZc) (fun t ht ↦ (hRI t ht).2.1)
    (fun t ht ↦ (hRI t ht).2.2.2.2.2.2.2.2.2.1) (fun t ht ↦ (hRI t ht).2.2.2.2.2.2.2.2.2.2)
  obtain ⟨Rc, Rb', Rid, Rco⟩ := Evolution.Tower.tower_layers_reg_aux_kin (YROf F Z i) I R
    (hYRc.comp_continuousOn hZc) (fun t ht ↦ (hRI t ht).2.2.2.2.1)
    (fun t ht ↦ (hRI t ht).2.2.2.2.2.1) (fun t ht ↦ (hRI t ht).2.2.2.2.2.2.1)
  obtain ⟨hThF, hOmF, hUF⟩ := hB
  have hM1 : (F.P (i.val + 1)).M + 1 ≤ Mx := hMx (i.val + 1) (by omega)
  have hM : (F.P (i.val + 1)).M ≤ Mx := by omega
  have hjThHi := fun a b (hab : a + b = (F.P (i.val + 1)).M + 1) ↦
    tower_layers_reg_aux_jetFacts hThF (Set.mem_univ _) hCb (fun t ht ↦ by
      rw [Analysis.cnormOn_univ]; exact (hBb t ht).1) a b (by omega)
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
  have hjTh := fun a b (hab : a + b ≤ (F.P (i.val + 1)).M) ↦
    tower_layers_reg_aux_jetFacts hThF (Set.mem_univ _) hCb (fun t ht ↦ by
      rw [Analysis.cnormOn_univ]; exact (hBb t ht).1) a b (hab.trans hM)
  have hjOm := fun a b (hab : a + b ≤ (F.P (i.val + 1)).M) ↦
    tower_layers_reg_aux_jetFacts hOmF (Set.mem_univ _) hCb (fun t ht ↦ by
      rw [Analysis.cnormOn_univ]; exact (hBb t ht).2.1) a b (hab.trans hM)
  have hjU := fun (q : Fin 2) a b (hab : a + b ≤ (F.P (i.val + 1)).M) ↦
    tower_layers_reg_aux_jetFacts (hUF q) h0b hCb (fun t ht ↦ (hBb t ht).2.2 q) a b (hab.trans hM)
  refine
    { planar := ?_
      node_ok := hokN
      r₀_le := hF.r₀_le i
      Rhat_id := fun s hs ↦ by
        change (conjDiag F Z (i.val + 1) s).comp
            (((YROf F Z i s).comp (Ring.inverse (YROf F Z i s))).comp
              (conjDiagInv F Z (i.val + 1) s)) = _
        rw [Rid s hs, ContinuousLinearMap.id_comp,
            (tower_layers_reg_aux_conjId F Z (i.val + 1) s (hcf s hs)).1]
      Rhat_cocycle := fun t ht s hs σ hσ ↦ by
        change (conjDiag F Z (i.val + 1) t).comp
            (((YROf F Z i t).comp (Ring.inverse (YROf F Z i σ))).comp
              (conjDiagInv F Z (i.val + 1) σ)) =
          ((conjDiag F Z (i.val + 1) t).comp
            (((YROf F Z i t).comp (Ring.inverse (YROf F Z i s))).comp
              (conjDiagInv F Z (i.val + 1) s))).comp
            ((conjDiag F Z (i.val + 1) s).comp
              (((YROf F Z i s).comp (Ring.inverse (YROf F Z i σ))).comp
                (conjDiagInv F Z (i.val + 1) σ)))
        rw [← Rco t ht s hs σ hσ]
        simp only [ContinuousLinearMap.comp_assoc]
        rw [← ContinuousLinearMap.comp_assoc (conjDiagInv F Z (i.val + 1) s)
            (conjDiag F Z (i.val + 1) s),
          (tower_layers_reg_aux_conjId F Z (i.val + 1) s (hcf s hs)).2, ContinuousLinearMap.id_comp]
      xc_cont := hnode
      xcdot_cont := hvel.1
      xcdot_bd := fun t ht ↦ (hvel.2 t ht).trans (le_max_right _ _)
      smooth_bg := fun t ht ↦ ⟨contDiffOn_univ.1 (hThF.smooth t ht),
          contDiffOn_univ.1 (hOmF.smooth t ht),
        fun q ↦ (hUF q).smooth t ht⟩
      jTh_hi_cont := fun a b hab ↦ (hjThHi a b hab).1
      jTh_hi_bd := fun t ht a b hab ↦ ((hjThHi a b hab).2 t ht).trans (le_max_right _ _) }
  exact
    { tIn_le := htInt₀.trans h1
      κ_pos := hF.κ_pos
      Aflat := by rw [hAf]; exact (hH.Aflat (i.val + 1) (by omega) (by omega)).1
      R_nonneg := le_max_of_le_right hCb
      γ_one := by nlinarith [hF.γL_one i]
      c_pos := hF.c_pos
      radii := by
        have hℓ : 0 < (F.P (i.val + 1)).ell := (F.P (i.val + 1)).ell_pos
        have hr := hF.radii i
        change γL F r₀ i ^ 2 * (F.P (i.val + 1)).ell < r₀ i
        unfold γL
        rw [Real.sq_sqrt (by positivity)]
        have : r₀ i / (2 * (F.P (i.val + 1)).ell) * (F.P (i.val + 1)).ell =
            r₀ i / 2 := by field_simp
        rw [this]; linarith
      Xt_cont := hXc.comp_continuousOn hZc
      Xt_bd := fun t ht ↦ ((hRI t ht).1).trans ((le_max_left _ _).trans (le_max_left _ _))
      Phi_cont := Φc
      Phi_bd := fun s hs t ht ↦ by rw [sq]; exact Φb s hs t ht
      Phi_id := Φid
      Phi_cocycle := Φco
      Rhat_cont := (hDc.comp continuousOn_fst fun _ ↦ And.left).clm_comp
          (Rc.clm_comp (hDic.comp continuousOn_snd fun z hz ↦ hz.2))
      Rhat_bd := fun s hs t ht ↦ by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_mul (hDb s hs)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (Rb' s hs t ht) (hDib t ht)
          (norm_nonneg _) (by nlinarith [norm_nonneg (YROf F Z i s)]))) (norm_nonneg _)
            (by norm_num)).trans ?_
        have : 3 * (R * R * 3) = 9 * R ^ 2 := by ring
        rw [this]; exact (le_max_right _ _).trans (le_max_left _ _)
      nondeg := fun t ht x hx ↦ (hRI t ht).2.2.2.2.2.2.2.1 x hx
      xiN_bd := fun t ht ↦ (hRI t ht).2.2.2.2.2.2.2.2.1
      jTh_cont := fun a b hab ↦ (hjTh a b hab).1
      jU_cont := fun q a b hab ↦ (hjU q a b hab).1
      jOm_cont := fun a b hab ↦ (hjOm a b hab).1
      jets_bd := fun t ht a b hab ↦ ⟨((hjTh a b hab).2 t ht).trans (le_max_right _ _),
        fun q ↦ ((hjU q a b hab).2 t ht).trans (le_max_right _ _),
          ((hjOm a b hab).2 t ht).trans (le_max_right _ _)⟩ }

/-- The flat value of a layer background only depends on the history. -/
theorem tower_layers_reg_aux_Aflat (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n) (h0 : 0 ≤ F.tIn 0)
    (t₀ : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ) (hZh : ∀ t ∈ Icc 0 t₀, Z t = h t)
    (hυ : ∀ t ∈ Icc 0 t₀, υ t = υh t)
    (n : ℕ) (hn : n < F.k + 1) (htIn : F.tIn (n + 1) ≤ t₀) :
    (bg F Kop Pr κc ops Z υ (n + 1)).toBackground.Aflat =
      (bg F Kop Pr κc ops h υh (n + 1)).toBackground.Aflat := by
  have hcausal := tower_layers_reg_aux_causal F Kop Pr κc ops hmono h0 Z h υ υh t₀ hZh hυ
  have htIn0 : ∀ m, 0 ≤ F.tIn m := fun m ↦ h0.trans (hmono 0 m (Nat.zero_le _))
  obtain ⟨hagree, -⟩ := tower_layers_reg_aux_bgAgree F Kop Pr κc ops hmono Z h υ υh n hn t₀
    (fun t' ht' ↦ hZh t' ⟨(htIn0 _).trans ht'.1, ht'.2⟩) (fun t' ht' ↦
      hυ t' ⟨(htIn0 _).trans ht'.1, ht'.2⟩) fun j _ ↦ hcausal j
  obtain ⟨⟨-, -, -, hbg⟩, -, -⟩ := hagree
  have hTh := (hbg (F.tIn (n + 1)) ⟨le_rfl, htIn⟩).1
  change ‖Layer.Background.G (bg F Kop Pr κc ops Z υ (n + 1)).toBackground (F.tIn (n + 1))‖ =
    ‖Layer.Background.G (bg F Kop Pr κc ops h υh (n + 1)).toBackground (F.tIn (n + 1))‖
  unfold Layer.Background.G
  rw [show (bg F Kop Pr κc ops Z υ (n + 1)).toBackground.Th (F.tIn (n + 1)) =
    (bg F Kop Pr κc ops h υh (n + 1)).toBackground.Th (F.tIn (n + 1)) from hTh]

/-- The base layer is bounded in `C^Mx` along admissible paths. -/
private theorem tower_layers_reg_aux_baseFacts (R : ℝ) (Mx : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (T' : ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ), ContinuousOn Z (Icc 0 T') →
      (∀ s ∈ Icc 0 T', |ψOf F Z s| ≤ R ∧ |Om0Of F Z s| ≤ R ∧ |cOf F Z s| ≤ R ∧
        g.NodeOK (xcOf F Z s) ∧
        g.NodeOK (nodeOf F Z ⟨0, by omega⟩ s)) → 0 ≤ F.tIn 0 →
      Evolution.SmoothFam (Icc (F.tIn 0) T') univ (fieldOf F Kop Pr κc ops Z υ 0).Gam ∧
      Evolution.SmoothFam (Icc (F.tIn 0) T') univ (fieldOf F Kop Pr κc ops Z υ 0).om ∧
      (∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn 0) T') g.halfPlane
        (fun t y ↦ (fieldOf F Kop Pr κc ops Z υ 0).v t (y - nodeN F Z 0 t) q)) ∧
      ∀ t ∈ Icc (F.tIn 0) T', Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ 0).Gam t) ≤
        ENNReal.ofReal Cb ∧
        Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ 0).om t) ≤ ENNReal.ofReal Cb ∧
        ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx
          (fun y ↦ (fieldOf F Kop Pr κc ops Z υ 0).v t (y - nodeN F Z 0 t) q) ≤
            ENNReal.ofReal Cb := by
  obtain ⟨Cb, hCb0, hCb⟩ := tower_layers_reg_aux_rbase F Pr (g := g) R Mx
  refine ⟨Cb, hCb0, fun T' Z υ hZc hR h0 ↦ ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := hCb T' Z hZc hR
  have hI : Icc (F.tIn 0) T' ⊆ Icc 0 T' := Icc_subset_Icc_left h0
  have hn0 : ∀ t, nodeN F Z 0 t = nodeOf F Z ⟨0, by omega⟩ t := fun t ↦ by rfl
  rw [tower_layers_reg_aux_fieldOf_zero]
  simp only [hn0]
  refine ⟨s1.mono hI subset_rfl, s2.mono hI subset_rfl, fun q ↦
      (s3 q).mono hI (Set.subset_univ _), fun t ht ↦ ?_⟩
  obtain ⟨b1, b2, b3⟩ := s4 t (hI ht)
  refine ⟨b1, b2, fun q ↦ ?_⟩
  refine (Analysis.cnormOn_mono_set (Set.subset_univ _) Mx _).trans ?_
  rw [Analysis.cnormOn_univ]
  exact b3 q

/-- The velocity law at a moving node applied to a vorticity family supported in the core is a
smooth family on the half-plane with `C^Mx` bound `CK C`. -/
private theorem tower_layers_reg_aux_Kfam (hK : Ring3D.KaxiFacts g.r₀ Kop) (Mx : ℕ) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (I : Set ℝ) (om : ℝ → R2 → ℝ) (xm : ℝ → R2) (C : ℝ), 0 ≤ C →
      Evolution.SmoothFam I univ om → ContinuousOn xm I → (∀ t ∈ I, g.NodeOK (xm t)) →
      (∀ t ∈ I, Analysis.cnorm Mx (om t) ≤ ENNReal.ofReal C) →
      (∀ t ∈ I, tsupport (om t) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2)) →
      ∀ q : Fin 2, Evolution.SmoothFam I g.halfPlane (fun t y ↦ KN Kop (xm t) (om t) (y - xm t) q) ∧
        ∀ t ∈ I, Analysis.cnormOn g.halfPlane Mx (fun y ↦ KN Kop (xm t) (om t) (y - xm t) q) ≤
          ENNReal.ofReal (CK * C) := by
  obtain ⟨CK, hCK0, hCK⟩ := cnorm_Kop_le Kop hK Mx
  refine ⟨CK, hCK0, fun I om xm C hC hom hxm hok hb hsupp q ↦ ?_⟩
  have hok0 : g.NodeOK (0 : R2) := by
    change ‖(0 : R2)‖ ≤ g.R₀ / 2; rw [norm_zero]; linarith [g.R₀_pos]
  set src : ℝ → R2 → ℝ := fun t y ↦ om t (y - xm t) with hsrc
  have hKN : (fun t y ↦ KN Kop (xm t) (om t) (y - xm t) q) = fun t y ↦ Kop (src t) y q := by
    funext t y; unfold KN; rw [add_sub_cancel]
  have hsrcF : Evolution.SmoothFam I univ src := by
    have h := tower_layers_reg_aux_famTranslate hom hxm.neg
    refine (show src = fun t y ↦ om t (y + -xm t) from ?_) ▸ h
    funext t y; simp only [hsrc, sub_eq_add_neg]
  have hsupp' : ∀ t ∈ I, tsupport (src t) ⊆ Metric.closedBall (0 : R2) g.R₀ ∩
      {x | g.r₀ / 2 ≤ g.rad x} := by
    intro t ht
    have h1 : tsupport (src t) ⊆ Metric.closedBall (xm t) (g.R₀ / 2) := by
      refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
      have : y - xm t ∈ tsupport (om t) := subset_tsupport _ hy
      have := hsupp t ht this
      rw [Metric.mem_closedBall, dist_zero_right] at this
      rw [Metric.mem_closedBall, dist_eq_norm]; exact this
    refine h1.trans fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hxm : ‖xm t‖ ≤ g.R₀ / 2 := hok t ht
    have hy' : ‖y‖ ≤ g.R₀ := by
      calc ‖y‖ = ‖(y - xm t) + xm t‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - xm t‖ + ‖xm t‖ := norm_add_le _ _
        _ ≤ g.R₀ := by linarith
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hy', ?_⟩
    have h2 : |y 1| ≤ ‖y‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + y 1
    linarith [(abs_le.mp h2).1, g.R₀_le, hy', g.r₀_pos]
  rw [hKN]
  refine ⟨smoothFam_Kop Kop hK 0 hok0 hsrcF hsupp' q, fun t ht ↦ ?_⟩
  have hle : Analysis.cnorm Mx (src t) ≤ ENNReal.ofReal C := by
    have := tower_layers_reg_aux_cnorm_translate hC (hb t ht) (-xm t)
    refine (show src t = fun y ↦ om t (y + -xm t) from ?_) ▸ this
    funext y; simp only [hsrc, sub_eq_add_neg]
  have hKN1 : (fun y ↦ KN Kop (xm t) (om t) (y - xm t) q) = fun y ↦ Kop (src t) y q := by
    funext y; unfold KN; rw [add_sub_cancel]
  rw [hKN1]
  exact hCK 0 hok0 (src t) C hC (contDiffOn_univ.1 (hsrcF.smooth t ht)) (hsupp' t ht) hle q

/-- `RegDataR` is monotone in `R`. -/
private theorem tower_layers_reg_aux_regMonoR {p : LayerParams} {B : BgR g}
    {D : Evolution.KinData p.M}
    {τ R R' γ c r₀ : ℝ}
    (h : RegDataR Pr p κc B D τ R γ c r₀) (hR : R ≤ R') : RegDataR Pr p κc B D τ R' γ c r₀ :=
  { planar := Evolution.Tower.tower_layers_reg_aux_regMono h.planar hR
    node_ok := h.node_ok
    r₀_le := h.r₀_le
    Rhat_id := h.Rhat_id
    Rhat_cocycle := h.Rhat_cocycle
    xc_cont := h.xc_cont
    xcdot_cont := h.xcdot_cont
    xcdot_bd := fun t ht ↦ (h.xcdot_bd t ht).trans hR
    smooth_bg := h.smooth_bg
    jTh_hi_cont := h.jTh_hi_cont
    jTh_hi_bd := fun t ht a b hab ↦ (h.jTh_hi_bd t ht a b hab).trans hR }

/-- Induction step of `tower_layers_reg`: the fields and backgrounds of layer `m` are bounded and
the data regular. -/
theorem tower_layers_reg_aux_main (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) (Mx : ℕ) (hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ), 0 ≤ t₀ →
    t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ContinuousOn υ (Icc 0 T') → (∀ s ∈ Icc 0 t₀, υ s = υh s) → (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) →
      ∀ m, m < n → m ≤ F.k + 1 →
        (Evolution.SmoothFam (Icc (F.tIn m) T') univ (fieldOf F Kop Pr κc ops Z υ m).Gam ∧
          Evolution.SmoothFam (Icc (F.tIn m) T') univ (fieldOf F Kop Pr κc ops Z υ m).om ∧
          (∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn m) T') g.halfPlane
            (fun t y ↦ (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q)) ∧
          ∀ t ∈ Icc (F.tIn m) T', Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ m).Gam t) ≤
            ENNReal.ofReal C ∧
            Analysis.cnorm Mx ((fieldOf F Kop Pr κc ops Z υ m).om t) ≤ ENNReal.ofReal C ∧
            ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx
              (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q) ≤
                ENNReal.ofReal C) ∧
        (∀ i : Fin (F.k + 1), i.val + 1 = m →
          RegDataR Pr (F.P (i.val + 1)) κc (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) T' C
            (γL F r₀ i ^ 2) c (r₀ i)) := by
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hm _ ↦
      absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
    obtain ⟨Cn, hCn0, hCn⟩ := ih
    by_cases hnk : n ≤ F.k + 1
    swap
    · exact ⟨Cn, hCn0, fun t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb m hm hmk ↦
        hCn t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb m (by omega) hmk⟩
    have hE : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y :=
      fun h ↦ ENNReal.ofReal_le_ofReal h
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · obtain ⟨Cb, _, hCb⟩ := tower_layers_reg_aux_baseFacts F Kop Pr κc ops (g := g) R Mx
      refine ⟨max Cn Cb, le_max_of_le_left hCn0,
          fun t₀ T' h Z υh υ _ _ _ _ hhR _ hadm _ _ _ m hm hmk ↦ ?_⟩
      obtain rfl : m = 0 := by omega
      obtain ⟨hreg, -⟩ := tower_layers_reg_aux_path F hhR hadm
      obtain ⟨s1, s2, s3, s4⟩ := hCb T' Z υ hadm.cont
        (fun s hs ↦ ⟨(hreg s hs).1, (hreg s hs).2.1, (hreg s hs).2.2.1, (hreg s hs).2.2.2.1,
          (hreg s hs).2.2.2.2.1 ⟨0, by omega⟩⟩) (htIn0 0 (by omega))
      refine ⟨⟨s1, s2, s3, fun t ht ↦
          ⟨(s4 t ht).1.trans (hE (le_max_right _ _)), (s4 t ht).2.1.trans (hE (le_max_right _ _)),
        fun q ↦ ((s4 t ht).2.2 q).trans (hE (le_max_right _ _))⟩⟩, fun i hi ↦ absurd hi (by omega)⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hn' : n' < F.k + 1 := by omega
    obtain ⟨A, hA0, hA⟩ := tower_layers_reg_aux_bgFacts F Kop Pr κc ops (g := g) Mυ Mx
    set Cbg : ℝ := 4 * (A + ((n' + 1 : ℕ) : ℝ) * Cn)
    have hCbg0 : 0 ≤ Cbg := by positivity
    set Rb : ℝ := max (max R (9 * R ^ 2)) Cbg
    obtain ⟨Cs, hCs0, hCs⟩ :=
      ops.size (F.P (n' + 1)) (F.Nof n') T Rb (γL F r₀ ⟨n', hn'⟩ ^ 2) c (r₀ ⟨n', hn'⟩) Mx
    obtain ⟨CK, _, hCK⟩ := tower_layers_reg_aux_Kfam Kop hK Mx (g := g)
    refine ⟨max (max Cn Rb) (max Cs (CK * Cs)), le_max_of_le_left (le_max_of_le_left hCn0),
      fun t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb m hm hmk ↦ ?_⟩
    by_cases hmn : m < n' + 1
    · obtain ⟨⟨f1, f2, f3, f4⟩, f5⟩ := hCn t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc
          hυh hυb m hmn hmk
      have hle : Cn ≤ max (max Cn Rb) (max Cs (CK * Cs)) := le_max_of_le_left (le_max_left _ _)
      exact ⟨⟨f1, f2, f3, fun t ht ↦ ⟨(f4 t ht).1.trans (hE hle), (f4 t ht).2.1.trans (hE hle),
        fun q ↦ ((f4 t ht).2.2 q).trans (hE hle)⟩⟩, fun i hi ↦
          tower_layers_reg_aux_regMonoR Pr κc (f5 i hi) hle⟩
    obtain rfl : m = n' + 1 := by omega
    obtain ⟨_, hok⟩ := tower_layers_reg_aux_path F hhR hadm
    have IH := fun i (hi : i < n' + 1) ↦
        (hCn t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb i hi (by omega)).1
    obtain ⟨hB, hBb, hvelc, hvelb⟩ :=
      hA (n' + 1) Cn hCn0 T' Z υ hadm.cont hυc hυb hok (htIn0 (n' + 1) hmk)
      (fun i hi ↦ hF.tIn_mono i (n' + 1) hi.le) IH
    have hAf := tower_layers_reg_aux_Aflat F Kop Pr κc ops hF.tIn_mono (htIn0 0 (by omega)) t₀ h Z
        υh υ hadm.hist hυh
      n' hn' (hH.tIn_le (n' + 1) hmk)
    have hRD := tower_layers_reg_aux_regData F Kop Pr κc ops T R γ c r₀ hF Mx hMx t₀ T' h Z υh υ h1
        hhR hH hadm ⟨n', hn'⟩
      Cbg hCbg0 hB hBb ⟨hvelc, hvelb⟩ hAf
    have hT : T' - (bg F Kop Pr κc ops Z υ (n' + 1)).toBackground.tIn ≤ T := by
      change T' - F.tIn (n' + 1) ≤ T; linarith [htIn0 (n' + 1) hmk]
    obtain ⟨-, -, hsz⟩ := hCs (bg F Kop Pr κc ops Z υ (n' + 1)) (kinOf F Z ⟨n', hn'⟩) T' hT hRD
    obtain ⟨hGf, hOf, hsupp⟩ :=
      ops.pkg (F.P (n' + 1)) (bg F Kop Pr κc ops Z υ (n' + 1)) (kinOf F Z ⟨n', hn'⟩) (F.Nof n') T'
      Rb (γL F r₀ ⟨n', hn'⟩ ^ 2) c (r₀ ⟨n', hn'⟩) hRD
    have hrad : γL F r₀ ⟨n', hn'⟩ ^ 2 * (F.P (n' + 1)).ell ≤ g.R₀ / 2 := by
      have hℓ : 0 < (F.P (n' + 1)).ell := (F.P (n' + 1)).ell_pos
      have hr := hF.radii ⟨n', hn'⟩
      unfold γL
      rw [Real.sq_sqrt (by positivity)]
      have : r₀ ⟨n', hn'⟩ / (2 * (F.P ((⟨n', hn'⟩ : Fin (F.k + 1)).val + 1)).ell) *
          (F.P (n' + 1)).ell = r₀ ⟨n', hn'⟩ / 2 := by
        cas
      rw [this]; linarith [hF.r₀_le ⟨n', hn'⟩]
    have hsuppO : ∀ t ∈ Icc (F.tIn (n' + 1)) T',
        tsupport (ops.om (F.P (n' + 1)) (bg F Kop Pr κc ops Z υ (n' + 1))
          (kinOf F Z ⟨n', hn'⟩) (F.Nof n') t) ⊆
          Metric.closedBall (0 : R2) (g.R₀ / 2) := by
      intro t ht
      refine (hsupp t ht).2.trans
          (Set.union_subset (Metric.closedBall_subset_closedBall hrad) subset_rfl)
    have hnode : ContinuousOn (nodeN F Z (n' + 1)) (Icc (F.tIn (n' + 1)) T') := hRD.xc_cont
    have hokn : ∀ t ∈ Icc (F.tIn (n' + 1)) T', g.NodeOK (nodeN F Z (n' + 1) t) := hRD.node_ok
    have hv := fun q ↦ hCK (Icc (F.tIn (n' + 1)) T') _ (nodeN F Z (n' + 1)) Cs hCs0 hOf hnode hokn
      (fun t ht ↦ (hsz t ht).2.1) hsuppO q
    have hle1 : Rb ≤ max (max Cn Rb) (max Cs (CK * Cs)) := le_max_of_le_left (le_max_right _ _)
    have hle2 : Cs ≤ max (max Cn Rb) (max Cs (CK * Cs)) := le_max_of_le_right (le_max_left _ _)
    have hle3 : CK * Cs ≤ max (max Cn Rb) (max Cs (CK * Cs)) :=
      le_max_of_le_right (le_max_right _ _)
    rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ n' hn']
    refine ⟨⟨hGf, hOf, fun q ↦ (hv q).1, fun t ht ↦
        ⟨(hsz t ht).1.trans (hE hle2), (hsz t ht).2.1.trans (hE hle2),
      fun q ↦ ((hv q).2 t ht).trans (hE hle3)⟩⟩, fun i hi ↦ ?_⟩
    have hi' : i = ⟨n', hn'⟩ := Fin.ext (by simp at hi; omega)
    subst hi'
    exact tower_layers_reg_aux_regMonoR Pr κc hRD hle1

/-- Regularity of the tower along admissible paths: every background, its jets up to the degree of
its layer, the site gradients and the node gradients are bounded and continuous, and the flat values
only depend on the history. -/
theorem tower_layers_reg (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) :
    ∃ Rb : ℝ, 0 ≤ Rb ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ContinuousOn υ (Icc 0 T') → (∀ s ∈ Icc 0 t₀, υ s = υh s) → (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) →
      (∀ i : Fin (F.k + 1),
        RegDataR Pr (F.P (i.val + 1)) κc (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) T' Rb
          (γL F r₀ i ^ 2) c (r₀ i)) ∧
      (∀ n, n ≤ F.k + 1 →
        ContinuousOn (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n)) (Icc t₀ T') ∧
        ∀ t ∈ Icc t₀ T', ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t‖ ≤ Rb) ∧
      (∀ cw : ℕ → ℝ → ℝ, CentreWeightOK cw →
        ContinuousOn (fun t ↦ UltAtW F cw Z υ (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)) (Icc t₀ T') ∧
        ∀ t ∈ Icc t₀ T', ‖UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t
          (xcOf F Z t)‖ ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ T', ‖siteGrads F Kop Pr κc ops Z υ t i‖ ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ContinuousOn (fun t ↦ siteGrads F Kop Pr κc ops Z υ t i) (Icc t₀ T')) ∧
      (∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ T', ‖nodeGrads F Kop Pr κc ops Z υ t i‖ ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ContinuousOn (fun t ↦ nodeGrads F Kop Pr κc ops Z υ t i) (Icc t₀ T')) ∧
      (∀ i : Fin (F.k + 1),
        (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.Aflat =
          (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat) := by
  set Mx : ℕ := 1 + ∑ m ∈ Finset.range (F.k + 2), (F.P m).M
  have hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx := by
    intro m hm
    have : (F.P m).M ≤ ∑ m ∈ Finset.range (F.k + 2), (F.P m).M :=
      Finset.single_le_sum (f := fun m ↦ (F.P m).M) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  have hMx1 : 1 ≤ Mx := by omega
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hH' : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  obtain ⟨C, hC0, hC⟩ := tower_layers_reg_aux_main F Kop Pr κc ops hK T R γ c r₀ hF Mυ
      Mx hMx (F.k + 2)
  obtain ⟨A, hA0, hA⟩ := tower_layers_reg_aux_bgFacts F Kop Pr κc ops (g := g) Mυ Mx
  set Rb : ℝ := 4 * (A + ((F.k : ℝ) + 2) * C) with hRb
  have hRbC : C ≤ Rb := by rw [hRb]; nlinarith
  refine ⟨Rb, by positivity, fun t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb ↦ ?_⟩
  have hfacts := fun m (hm : m ≤ F.k + 1) ↦
      hC t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb m (by omega) hm
  obtain ⟨_, hok⟩ := tower_layers_reg_aux_path F hhR hadm
  have hxc : ContinuousOn (xcOf F Z) (Icc 0 T') := continuousOn_xcOf F hadm.cont
  have hnode : ∀ m, ContinuousOn (nodeN F Z m) (Icc 0 T') := continuousOn_nodeN F hadm.cont
  have hIt : ∀ m, m ≤ F.k + 1 → Icc t₀ T' ⊆ Icc (F.tIn m) T' :=
    fun m hm ↦ Icc_subset_Icc_left (hH.tIn_le m hm)
  have hI0 : ∀ m, m ≤ F.k + 1 → Icc (F.tIn m) T' ⊆ Icc 0 T' :=
    fun m hm ↦ Icc_subset_Icc_left (htIn0 m hm)
  set W : ℕ → ℝ → R2 → R2 :=
    fun i t y ↦ (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t) with hW
  have hWv : ∀ i t (x : R2), (fieldOf F Kop Pr κc ops Z υ i).v t x = W i t (x + nodeN F Z i t) := by
    intro i t x; simp only [hW, add_sub_cancel_right]
  have hgrad : ∀ i, i ≤ F.k + 1 → ∀ (x : ℝ → R2), ContinuousOn x (Icc 0 T') →
      (∀ t ∈ Icc 0 T', x t ∈ g.halfPlane) →
      ContinuousOn (fun t ↦ fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i).v t) (x t - nodeN F Z i t))
        (Icc (F.tIn i) T') ∧
      ∀ t ∈ Icc (F.tIn i) T', ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i).v t)
        (x t - nodeN F Z i t)‖ ≤ 4 * C := by
    intro i hi x hx hxH
    obtain ⟨⟨-, -, f3, f4⟩, -⟩ := hfacts i hi
    have heq : ∀ t, fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i).v t) (x t - nodeN F Z i t) =
        fderiv ℝ (W i t) (x t) := by
      intro t
      rw [show (fieldOf F Kop Pr κc ops Z υ i).v t = fun y ↦
          W i t (y + nodeN F Z i t) from funext fun y ↦ hWv i t y,
        fderiv_comp_add_right, sub_add_cancel]
    obtain ⟨hc, hb⟩ := tower_layers_reg_aux_fderivPath hH' (W i) f3 (hx.mono (hI0 i hi))
        (fun t ht ↦ hxH t (hI0 i hi ht))
    refine ⟨hc.congr (fun t _ ↦ heq t), fun t ht ↦ ?_⟩
    rw [heq t]
    refine hb t ht C fun q j ↦ ?_
    exact Evolution.abs_iterPartial_le_of_cnormOn hC0 ((f4 t ht).2.2 q)
        [j] (by simp; omega) _ (hxH t (hI0 i hi ht))
  have hxcH : ∀ t ∈ Icc 0 T', xcOf F Z t ∈ g.halfPlane := fun t ht ↦ smoothFam_Kop_aux_half g (by
    have h1 : ‖xcOf F Z t‖ ≤ g.R₀ / 2 := (hok t ht).1
    have h2 : |(xcOf F Z t) 1| ≤ ‖xcOf F Z t‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + (xcOf F Z t) 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hndH : ∀ m, ∀ t ∈ Icc 0 T', nodeN F Z m t ∈ g.halfPlane :=
    fun m t ht ↦ smoothFam_Kop_aux_half g (by
    have h1 : ‖nodeN F Z m t‖ ≤ g.R₀ / 2 := (hok t ht).2 m
    have h2 : |(nodeN F Z m t) 1| ≤ ‖nodeN F Z m t‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + (nodeN F Z m t) 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  refine ⟨fun i ↦ ?_, fun n hn ↦ ?_, ?_, fun i t ht ↦ ?_, fun i ↦ ?_, fun i t ht ↦
      ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact tower_layers_reg_aux_regMonoR Pr κc ((hfacts (i.val + 1) (by omega)).2 i rfl) hRbC
  · obtain ⟨-, -, hvelc, hvelb⟩ := hA n C hC0 T' Z υ hadm.cont hυc hυb hok (htIn0 n hn) (fun i hi ↦
        hF.tIn_mono i n hi.le)
      (fun i hi ↦ (hfacts i (by omega)).1)
    refine ⟨hvelc.mono (hIt n hn), fun t ht ↦ (hvelb t (hIt n hn ht)).trans ?_⟩
    rw [hRb]
    have : (n : ℝ) ≤ F.k + 1 := by exact_mod_cast hn
    nlinarith
  · intro cw hcw
    have hU : ∀ t, UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2))
        t (xcOf F Z t) =
        ∑ i : Fin (F.k + 2), cw i.val t • W i.val t (xcOf F Z t) := by
      intro t
      rw [tower_layers_reg_aux_UltAtW_eq]
      have h0 := vStAt_centre F Z υ t
      unfold vStAt at h0
      rw [h0, zero_add]
    have hcw1 : ∀ i t, |cw i t| ≤ 1 :=
      fun i t ↦ abs_le.2 ⟨by linarith [(hcw.mem i t).1], (hcw.mem i t).2⟩
    have hcomp : ∀ q : Fin 2,
        ContinuousOn (fun t ↦ ∑ i : Fin (F.k + 2),
          cw i.val t * W i.val t (xcOf F Z t) q) (Icc t₀ T') ∧
        ∀ t ∈ Icc t₀ T', |∑ i : Fin (F.k + 2), cw i.val t * W i.val t (xcOf F Z t) q| ≤
          (F.k + 2) * C := by
      intro q
      constructor
      · refine continuousOn_finsetSum _ fun i _ ↦ ?_
        obtain ⟨⟨-, -, f3, -⟩, -⟩ := hfacts i.val (by omega)
        exact ((hcw.smooth i.val).continuous.continuousOn).mul
          ((tower_layers_reg_aux_evalPath (f3 q) (hxc.mono (hI0 i.val (by omega))) (fun t ht ↦
            hxcH t (hI0 i.val (by omega) ht)) []).mono
            (hIt i.val (by omega)))
      · intro t ht
        have hb : ∀ i : Fin (F.k + 2), |cw i.val t * W i.val t (xcOf F Z t) q| ≤ C := fun i ↦ by
          obtain ⟨⟨-, -, -, f4⟩, -⟩ := hfacts i.val (by omega)
          rw [abs_mul]
          have h1 := Evolution.abs_iterPartial_le_of_cnormOn hC0
              ((f4 t (hIt i.val (by omega) ht)).2.2 q)
              [] (by simp) _ (hxcH t ⟨h0.trans ht.1, ht.2⟩)
          calc |cw i.val t| * |W i.val t (xcOf F Z t) q| ≤
                1 * C := mul_le_mul (hcw1 _ _) h1 (abs_nonneg _) zero_le_one
            _ = C := one_mul C
        calc |∑ i : Fin (F.k + 2), cw i.val t * W i.val t (xcOf F Z t) q| ≤ ∑ i : Fin (F.k + 2),
              |cw i.val t * W i.val t (xcOf F Z t) q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin (F.k + 2), C := Finset.sum_le_sum fun i _ ↦ hb i
          _ = (F.k + 2) * C := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsumq : ∀ t (q : Fin 2), (∑ i : Fin (F.k + 2), cw i.val t • W i.val t (xcOf F Z t)) q =
        ∑ i : Fin (F.k + 2), cw i.val t * W i.val t (xcOf F Z t) q := by
      norm_num
    have hfun :
        (fun t ↦ UltAtW F cw Z υ (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)) =
        fun t ↦ (∑ i : Fin (F.k + 2), cw i.val t * W i.val t (xcOf F Z t) 0) • e 0 +
          (∑ i : Fin (F.k + 2), cw i.val t * W i.val t (xcOf F Z t) 1) • e 1 := by
      funext t
      rw [hU, eq_smul_e_add_smul_e (∑ i : Fin (F.k + 2),
          cw i.val t • W i.val t (xcOf F Z t)), hsumq, hsumq]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [hfun]; exact ((hcomp 0).1.smul continuousOn_const).add
          ((hcomp 1).1.smul continuousOn_const)
    · rw [show UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) =
          (fun t ↦ UltAtW F cw Z υ (F.k + 2)
            (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)) t from rfl, hfun]
      refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
      have := (hcomp 0).2 t ht; have := (hcomp 1).2 t ht
      rw [hRb]; nlinarith
  · obtain ⟨-, hb⟩ := hgrad i.val (by omega) (xcOf F Z) hxc hxcH
    refine (hb t (hIt i.val (by omega) ht)).trans ?_
    rw [hRb]; nlinarith
  · obtain ⟨hc, -⟩ := hgrad i.val (by omega) (xcOf F Z) hxc hxcH
    exact hc.mono (hIt i.val (by omega))
  · change ‖∑ m : Fin (i.val + 1),
        fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)‖ ≤ Rb
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ m : Fin (i.val + 1),
        ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)‖ ≤ 4 * C :=
      fun m ↦ (hgrad m.val (by omega) (nodeN F Z (i.val + 1)) (hnode _) (hndH _)).2 t
        (hIt m.val (by omega) ht)
    calc ∑ m : Fin (i.val + 1),
          ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
          (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)‖
        ≤ ∑ m : Fin (i.val + 1), 4 * C := Finset.sum_le_sum fun m _ ↦ hb m
      _ = (i.val + 1) * (4 * C) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Rb := by
          have : (i.val : ℝ) + 1 ≤ F.k + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
          rw [hRb]; nlinarith
  · change ContinuousOn (fun t ↦ ∑ m : Fin (i.val + 1),
      fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)) (Icc t₀ T')
    refine continuousOn_finsetSum _ fun m _ ↦ ?_
    exact ((hgrad m.val (by omega) (nodeN F Z (i.val + 1)) (hnode _) (hndH _)).1).mono
        (hIt m.val (by omega))
  · exact tower_layers_reg_aux_Aflat F Kop Pr κc ops hF.tIn_mono (htIn0 0 (by omega)) t₀ h Z υh
        υ hadm.hist hυh
      i.val i.isLt (hH.tIn_le (i.val + 1) (by omega))

/-- Paths and rates that agree up to `s` give the same site and node gradients at every time up to
`s` after all entries. -/
theorem tower_causal (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀)
    (Z W : ℝ → E F) (υ υ' : ℝ → ℝ) (s : ℝ)
    (hZW : ∀ t ∈ Icc 0 s, Z t = W t) (hυ : ∀ t ∈ Icc 0 s, υ t = υ' t) :
    (∀ i : Fin (F.k + 1), F.tIn (i.val + 1) ≤ s →
      DataAgreeR (bg F Kop Pr κc ops Z υ (i.val + 1)) (bg F Kop Pr κc ops W υ' (i.val + 1))
        (kinOf F Z i) (kinOf F W i) s) ∧
    (∀ n, ∀ t ∈ Icc 0 s, F.tIn n ≤ t →
      (fieldOf F Kop Pr κc ops Z υ n).Gam t = (fieldOf F Kop Pr κc ops W υ' n).Gam t ∧
      (fieldOf F Kop Pr κc ops Z υ n).om t = (fieldOf F Kop Pr κc ops W υ' n).om t ∧
      (fieldOf F Kop Pr κc ops Z υ n).v t = (fieldOf F Kop Pr κc ops W υ' n).v t) ∧
    ∀ t ∈ Icc 0 s, (∀ m, m ≤ F.k + 1 → F.tIn m ≤ t) →
      siteGrads F Kop Pr κc ops Z υ t = siteGrads F Kop Pr κc ops W υ' t ∧
      nodeGrads F Kop Pr κc ops Z υ t = nodeGrads F Kop Pr κc ops W υ' t := by
  have h0 : 0 ≤ F.tIn 0 := (hF.tIn_mem 0 (by omega)).1
  have htIn0 : ∀ m, 0 ≤ F.tIn m := fun m ↦ h0.trans (hF.tIn_mono 0 m (Nat.zero_le _))
  have hc := tower_layers_reg_aux_causal F Kop Pr κc ops hF.tIn_mono h0 Z W υ υ' s hZW hυ
  refine ⟨fun i _ ↦ ?_, fun n t ht hn ↦ hc n t ⟨hn, ht.2⟩, fun t ht hall ↦ ?_⟩
  · exact (tower_layers_reg_aux_bgAgree F Kop Pr κc ops hF.tIn_mono Z W υ υ' i.val i.isLt s
      (fun t' ht' ↦ hZW t' ⟨(htIn0 _).trans ht'.1, ht'.2⟩) (fun t' ht' ↦
        hυ t' ⟨(htIn0 _).trans ht'.1, ht'.2⟩) fun j _ ↦ hc j).1
  · have hZt : Z t = W t := hZW t ht
    have hv : ∀ m, m ≤ F.k + 1 → (fieldOf F Kop Pr κc ops Z υ m).v t =
        (fieldOf F Kop Pr κc ops W υ' m).v t :=
      fun m hm ↦ (hc m t ⟨hall m hm, ht.2⟩).2.2
    have hxc : xcOf F Z t = xcOf F W t := by unfold xcOf; rw [hZt]
    constructor
    · funext i
      change fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (xcOf F Z t - nodeN F Z i.val t) =
        fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' i.val).v t) (xcOf F W t - nodeN F W i.val t)
      rw [hv i.val (by omega), hxc, tower_layers_reg_aux_nodeN_congr F hZt]
    · funext i
      change ∑ m : Fin (i.val + 1),
          fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
          (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) =
        ∑ m : Fin (i.val + 1), fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' m.val).v t)
          (nodeN F W (i.val + 1) t - nodeN F W m.val t)
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hv m.val (by omega), tower_layers_reg_aux_nodeN_congr F hZt,
          tower_layers_reg_aux_nodeN_congr F hZt]

end Evolution
end Ring
end EulerBlowup
