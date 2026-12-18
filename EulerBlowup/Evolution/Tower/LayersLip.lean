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

public import EulerBlowup.Evolution.Tower.LayersLip.Backgrounds

/-!
# Lipschitz dependence of the tower layers on the path

When two admissible paths differ by at most `C`, the ring data of each layer are close in the sense
of `DataCloseR`, and by induction on the layers the backgrounds, their jets and the site gradients
move by at most a constant times `C` (`tower_layers_lip`). The site gradients are also Lipschitz in
the stirrer rate and in time (`tower_J_vlip`, `tower_J_tlip`). The Lipschitz bounds on the base
layer, the stirrer, the velocity law and the backgrounds of a layer are in
`EulerBlowup.Evolution.Tower.LayersLip.Backgrounds`.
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

/-- The diagonal conjugation maps are `4 / r₀`-Lipschitz in the nodes. -/
private theorem tower_layers_lip_aux_conjLip (Z W : ℝ → E F) (n : ℕ) (u : ℝ) (C : ℝ)
    (hZu : g.NodeOK (nodeN F Z n u)) (hWu : g.NodeOK (nodeN F W n u))
    (hZ0 : g.NodeOK (nodeN F Z n (F.tIn n))) (hW0 : g.NodeOK (nodeN F W n (F.tIn n)))
    (hdu : ‖nodeN F Z n u - nodeN F W n u‖ ≤ C)
    (hd0 : ‖nodeN F Z n (F.tIn n) - nodeN F W n (F.tIn n)‖ ≤ C) :
    ‖conjDiag F Z n u - conjDiag F W n u‖ ≤ 4 / g.r₀ * C ∧
    ‖conjDiagInv F Z n u - conjDiagInv F W n u‖ ≤ 4 / g.r₀ * C := by
  obtain ⟨hf, hfi⟩ := tower_field_aux_cfLip F Z W n u C hZu hWu hZ0 hW0 hdu hd0
  have hn1 : ∀ c : ℝ, ‖(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (c • (e 1 : R2))‖ ≤
      |c| := fun c ↦ by
    refine (tower_layers_reg_aux_smulRight_norm 1 _).trans ?_
    rw [norm_smul, show (e 1 : R2) = EuclideanSpace.single 1 1 from rfl, PiLp.norm_single, norm_one,
        mul_one, Real.norm_eq_abs]
  constructor
  · unfold conjDiag; rw [tower_layers_reg_aux_diag_sub]; exact (hn1 _).trans hf
  · unfold conjDiagInv; rw [tower_layers_reg_aux_diag_sub]; exact (hn1 _).trans hfi

/-- Along two paths within `C`, the ring data of a layer are close in the sense of `DataCloseR`,
with an explicit multiple of `C`. -/
private theorem tower_layers_lip_aux_dataClose (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀)
    (Mx : ℕ) (hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx) (i : Fin (F.k + 1)) (t : ℝ)
    (Z W : ℝ → E F) (υ υ' : ℝ → ℝ)
    (C δb Cr : ℝ) (hC : 0 ≤ C) (hδb : 0 ≤ δb)
    (hregZ : ∀ s ∈ Icc (F.tIn (i.val + 1)) t, Z s ∈ Region F R γ c r₀)
    (hregW : ∀ s ∈ Icc (F.tIn (i.val + 1)) t, W s ∈ Region F R γ c r₀)
    (hRZ : RegDataR Pr (F.P (i.val + 1)) κc (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t Cr
      (γL F r₀ i ^ 2) c (r₀ i))
    (hRW : RegDataR Pr (F.P (i.val + 1)) κc (bg F Kop Pr κc ops W υ' (i.val + 1)) (kinOf F W i) t Cr
      (γL F r₀ i ^ 2) c (r₀ i))
    (hZW : ∀ s ∈ Icc (F.tIn (i.val + 1)) t, ‖Z s - W s‖ ≤ C)
    (hbg : ∀ s ∈ Icc (F.tIn (i.val + 1)) t,
      Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).Th s x -
        (bg F Kop Pr κc ops W υ' (i.val + 1)).Th s x) ≤ ENNReal.ofReal δb ∧
      Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).Om s x -
        (bg F Kop Pr κc ops W υ' (i.val + 1)).Om s x) ≤ ENNReal.ofReal δb ∧
      (∀ q : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx
        (fun x ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).U s x q -
          (bg F Kop Pr κc ops W υ' (i.val + 1)).U s x q) ≤ ENNReal.ofReal δb) ∧
      ‖nodeVelOf F Z υ (i.val + 1) (fieldsUpTo F Kop Pr κc ops Z υ (i.val + 1)) s -
        nodeVelOf F W υ' (i.val + 1) (fieldsUpTo F Kop Pr κc ops W υ' (i.val + 1)) s‖ ≤ δb) :
    DataCloseR (bg F Kop Pr κc ops Z υ (i.val + 1)) (bg F Kop Pr κc ops W υ' (i.val + 1))
      (kinOf F Z i) (kinOf F W i) t
      (max ((γL F r₀ i ^ 3 + γL F r₀ i + 9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀ + 1) * C) δb) := by
  set I : Set ℝ := Icc (F.tIn (i.val + 1)) t
  have hγ1 : 1 ≤ γL F r₀ i := hF.γL_one i
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hregZ _ ⟨le_rfl, hRZ.planar.tIn_le⟩).1
  have hlay : ∀ s, ‖XtOf F Z i s - XtOf F W i s‖ ≤ ‖Z s - W s‖ ∧
      ‖YOf F Z i s - YOf F W i s‖ ≤ ‖Z s - W s‖ ∧
      ‖YROf F Z i s - YROf F W i s‖ ≤ ‖Z s - W s‖ := by
    intro s
    have h2 : ‖(Z s - W s).2‖ ≤ ‖Z s - W s‖ := norm_snd_le _
    have h22 : ‖(Z s - W s).2.2‖ ≤ ‖(Z s - W s).2‖ := norm_snd_le _
    have h222 : ‖(Z s - W s).2.2.2‖ ≤ ‖(Z s - W s).2.2‖ := norm_snd_le _
    have h2222 : ‖(Z s - W s).2.2.2.2‖ ≤ ‖(Z s - W s).2.2.2‖ := norm_snd_le _
    have h5 : ‖(Z s - W s).2.2.2.2.2‖ ≤ ‖(Z s - W s).2.2.2.2‖ := norm_snd_le _
    have hi : ‖(Z s - W s).2.2.2.2.2 i‖ ≤ ‖(Z s - W s).2.2.2.2.2‖ := norm_le_pi_norm _ i
    have hT : ‖(Z s - W s).2.2.2.2.2 i‖ ≤ ‖Z s - W s‖ :=
      hi.trans (h5.trans (h2222.trans (h222.trans (h22.trans h2))))
    refine ⟨(norm_fst_le _).trans hT, ((norm_fst_le _).trans (norm_snd_le _)).trans hT,
        ((norm_snd_le _).trans (norm_snd_le _)).trans hT⟩
  have hRI := fun s (hs : s ∈ I) ↦ (hregZ s hs).2.2.2.2.2 i
  have hRI' := fun s (hs : s ∈ I) ↦ (hregW s hs).2.2.2.2.2 i
  have hΦ := Evolution.Tower.tower_layers_lip_aux_kinLip (YOf F Z i) (YOf F W i) I (γL F r₀ i) C
    (fun s hs ↦ (hRI s hs).2.1) (fun s hs ↦ (hRI' s hs).2.1) (fun s hs ↦
      (hRI s hs).2.2.2.2.2.2.2.2.2.1)
    (fun s hs ↦ (hRI s hs).2.2.2.2.2.2.2.2.2.2) (fun s hs ↦ (hRI' s hs).2.2.2.2.2.2.2.2.2.2)
      (fun s hs ↦ ((hlay s).2.1).trans (hZW s hs))
  have hΡ := Evolution.Tower.tower_layers_lip_aux_kinLip (YROf F Z i) (YROf F W i) I R C
    (fun s hs ↦ (hRI s hs).2.2.2.2.1) (fun s hs ↦ (hRI' s hs).2.2.2.2.1) (fun s hs ↦
      (hRI s hs).2.2.2.2.2.1)
    (fun s hs ↦ (hRI s hs).2.2.2.2.2.2.1) (fun s hs ↦ (hRI' s hs).2.2.2.2.2.2.1) (fun s hs ↦
      ((hlay s).2.2).trans (hZW s hs))
  set δ := max ((γL F r₀ i ^ 3 + γL F r₀ i + 9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀ + 1) * C) δb
  have hr0 := g.r₀_pos
  have hR3' : 0 ≤ R ^ 3 + R := by positivity
  have hR2' : 0 ≤ 24 * R ^ 2 / g.r₀ := by positivity
  have hγ3' : 0 ≤ γL F r₀ i ^ 3 + γL F r₀ i := by positivity
  have hδC : C ≤ δ := le_max_of_le_left (le_mul_of_one_le_left hC (by linarith))
  have hδΦ : (γL F r₀ i ^ 3 + γL F r₀ i) * C ≤ δ :=
    le_max_of_le_left (mul_le_mul_of_nonneg_right (by linarith) hC)
  have hδΡ : (9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀) * C ≤ δ :=
    le_max_of_le_left (mul_le_mul_of_nonneg_right (by linarith) hC)
  have hokZ : ∀ u ∈ I, g.NodeOK (nodeN F Z (i.val + 1) u) := hRZ.node_ok
  have hokW : ∀ u ∈ I, g.NodeOK (nodeN F W (i.val + 1) u) := hRW.node_ok
  have htInI : F.tIn (i.val + 1) ∈ I := ⟨le_rfl, hRZ.planar.tIn_le⟩
  obtain ⟨-, -, _, hDibZ⟩ :=
    tower_layers_reg_aux_conj F Z (i.val + 1) I hRZ.xc_cont hokZ (hokZ _ htInI)
  obtain ⟨-, -, hDbW, _⟩ :=
    tower_layers_reg_aux_conj F W (i.val + 1) I hRW.xc_cont hokW (hokW _ htInI)
  have hnd : ∀ u ∈ I, ‖nodeN F Z (i.val + 1) u - nodeN F W (i.val + 1) u‖ ≤ C := fun u hu ↦ by
    unfold nodeN
    split <;> exact ((tower_layers_lip_aux_comps F (Z u) (W u)).2.2.2.2 _).trans (hZW u hu)
  have hRhat : ∀ s ∈ I, ∀ s' ∈ I,
      ‖(conjDiag F Z (i.val + 1) s).comp
        (((YROf F Z i s).comp (Ring.inverse (YROf F Z i s'))).comp
          (conjDiagInv F Z (i.val + 1) s')) -
        (conjDiag F W (i.val + 1) s).comp
          (((YROf F W i s).comp (Ring.inverse (YROf F W i s'))).comp
            (conjDiagInv F W (i.val + 1) s'))‖ ≤
      (9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀) * C := by
    intro s hs s' hs'
    have hBZ : ‖(YROf F Z i s).comp (Ring.inverse (YROf F Z i s'))‖ ≤ R * R :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hRI s hs).2.2.2.2.2.1 (hRI s' hs').2.2.2.2.2.2.1 (norm_nonneg _) hR0)
    have hBW : ‖(YROf F W i s).comp (Ring.inverse (YROf F W i s'))‖ ≤ R * R :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hRI' s hs).2.2.2.2.2.1 (hRI' s' hs').2.2.2.2.2.2.1 (norm_nonneg _) hR0)
    have hΔB := hΡ s hs s' hs'
    obtain ⟨hΔD, -⟩ := tower_layers_lip_aux_conjLip F Z W (i.val + 1) s C (hokZ s hs) (hokW s hs)
        (hokZ _ htInI) (hokW _ htInI) (hnd s hs) (hnd _ htInI)
    obtain ⟨-, hΔDi⟩ := tower_layers_lip_aux_conjLip F Z W (i.val + 1) s' C (hokZ s' hs')
        (hokW s' hs') (hokZ _ htInI) (hokW _ htInI) (hnd s' hs') (hnd _ htInI)
    have hX := tower_layers_lip_aux_comp_diff ((YROf F Z i s).comp (Ring.inverse (YROf F Z i s')))
        ((YROf F W i s).comp (Ring.inverse (YROf F W i s')))
      (conjDiagInv F Z (i.val + 1) s') (conjDiagInv F W (i.val + 1) s')
    have hXn : ‖((YROf F Z i s).comp (Ring.inverse (YROf F Z i s'))).comp
        (conjDiagInv F Z (i.val + 1) s')‖ ≤ R * R * 3 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hBZ (hDibZ s' hs') (norm_nonneg _) (by nlinarith))
    have htot := tower_layers_lip_aux_comp_diff (conjDiag F Z (i.val + 1) s)
        (conjDiag F W (i.val + 1) s)
      (((YROf F Z i s).comp (Ring.inverse (YROf F Z i s'))).comp (conjDiagInv F Z (i.val + 1) s'))
      (((YROf F W i s).comp (Ring.inverse (YROf F W i s'))).comp (conjDiagInv F W (i.val + 1) s'))
    have hXd : ‖((YROf F Z i s).comp (Ring.inverse (YROf F Z i s'))).comp
        (conjDiagInv F Z (i.val + 1) s') -
        ((YROf F W i s).comp (Ring.inverse (YROf F W i s'))).comp
          (conjDiagInv F W (i.val + 1) s')‖ ≤
        (R ^ 3 + R) * C * 3 + R * R * (4 / g.r₀ * C) :=
      hX.trans (add_le_add (mul_le_mul hΔB (hDibZ s' hs') (norm_nonneg _) (by positivity))
        (mul_le_mul hBW hΔDi (norm_nonneg _) (by nlinarith)))
    refine htot.trans ?_
    have h1 : ‖conjDiag F Z (i.val + 1) s - conjDiag F W (i.val + 1) s‖ *
        ‖((YROf F Z i s).comp (Ring.inverse (YROf F Z i s'))).comp
          (conjDiagInv F Z (i.val + 1) s')‖ ≤ (4 / g.r₀ * C) * (R * R * 3) :=
      mul_le_mul hΔD hXn (norm_nonneg _) (by positivity)
    have h2 : ‖conjDiag F W (i.val + 1) s‖ *
        ‖((YROf F Z i s).comp (Ring.inverse (YROf F Z i s'))).comp
        (conjDiagInv F Z (i.val + 1) s') -
        ((YROf F W i s).comp (Ring.inverse (YROf F W i s'))).comp
          (conjDiagInv F W (i.val + 1) s')‖ ≤ 3 * ((R ^ 3 + R) * C * 3 + R * R * (4 / g.r₀ * C)) :=
      mul_le_mul (hDbW s hs) hXd (norm_nonneg _) (by norm_num)
    have e : (4 / g.r₀ * C) * (R * R * 3) + 3 * ((R ^ 3 + R) * C * 3 + R * R * (4 / g.r₀ * C)) =
        (9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀) * C := by
      ring
    linarith
  have hδb' : δb ≤ δ := le_max_right _ _
  have hM1 : (F.P (i.val + 1)).M + 1 ≤ Mx := hMx (i.val + 1) (by omega)
  have hM : (F.P (i.val + 1)).M ≤ Mx := by omega
  have hjet : ∀ (f₁ f₂ : R2 → ℝ), ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
      Analysis.cnorm Mx (fun x ↦ f₁ x - f₂ x) ≤ ENNReal.ofReal δb →
      ∀ a b : ℕ, a + b ≤ Mx → |Analysis.mixedPartial a b f₁ 0 -
        Analysis.mixedPartial a b f₂ 0| ≤ δ := by
    intro f₁ f₂ hf hg hfg a b hab
    rw [← Analysis.cnormOn_univ] at hfg
    have := Evolution.abs_iterPartial_le_of_cnormOn hδb hfg
        (List.replicate a 0 ++ List.replicate b 1)
        (by simp; omega) 0 (Set.mem_univ _)
    rw [Evolution.cnormOn_sub_le_aux_eq isOpen_univ hf.contDiffOn
        hg.contDiffOn _ (Set.mem_univ 0)] at this
    exact this.trans hδb'
  have hjetB : ∀ (f₁ f₂ : R2 → ℝ), ContDiffOn ℝ ∞ f₁ (Metric.ball (0 : R2) g.R₀) →
      ContDiffOn ℝ ∞ f₂ (Metric.ball (0 : R2) g.R₀) →
      Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun x ↦ f₁ x - f₂ x) ≤ ENNReal.ofReal δb →
      ∀ a b : ℕ, a + b ≤ (F.P (i.val + 1)).M →
      |Analysis.mixedPartial a b f₁ 0 - Analysis.mixedPartial a b f₂ 0| ≤ δ := by
    intro f₁ f₂ hf hg hfg a b hab
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
    have := Evolution.abs_iterPartial_le_of_cnormOn hδb hfg
        (List.replicate a 0 ++ List.replicate b 1)
        (by simp; omega) 0 h0
    rw [Evolution.cnormOn_sub_le_aux_eq Metric.isOpen_ball hf hg _ h0] at this
    exact this.trans hδb'
  refine
    { planar := ?_
      xc := fun s hs ↦ by
        change ‖nodeN F Z (i.val + 1) s - nodeN F W (i.val + 1) s‖ ≤ δ
        unfold nodeN
        split <;> exact ((tower_layers_lip_aux_comps F (Z s) (W s)).2.2.2.2 _).trans
            ((hZW s hs).trans hδC)
      xcdot := fun s hs ↦ (hbg s hs).2.2.2.trans hδb'
      jTh_hi := fun s hs a b hab ↦
          hjet _ _ (hRZ.smooth_bg s hs).1 (hRW.smooth_bg s hs).1 (hbg s hs).1 a b (by omega) }
  exact
      { Xt := fun s hs ↦ ((hlay s).1.trans (hZW s hs)).trans hδC
        Phi := fun s hs s' hs' ↦ (hΦ s hs s' hs').trans hδΦ
        Rhat := fun s hs s' hs' ↦ (hRhat s hs s' hs').trans hδΡ
        jTh := fun s hs a b hab ↦
            hjet _ _ (hRZ.smooth_bg s hs).1 (hRW.smooth_bg s hs).1 (hbg s hs).1 a b (hab.trans hM)
        jU := fun s hs q a b hab ↦
            hjetB _ _ ((hRZ.smooth_bg s hs).2.2 q) ((hRW.smooth_bg s hs).2.2 q)
            ((hbg s hs).2.2.1 q) a b hab
        jOm := fun s hs a b hab ↦
            hjet _ _ (hRZ.smooth_bg s hs).2.1 (hRW.smooth_bg s hs).2.1 (hbg s hs).2.1 a b
            (hab.trans hM) }

/-- `DataCloseR` is monotone in `δ`. -/
private theorem tower_layers_lip_aux_closeMono {M : ℕ} {B₁ B₂ : BgR g}
    {D₁ D₂ : Evolution.KinData M} {τ δ δ' : ℝ}
    (h : DataCloseR B₁ B₂ D₁ D₂ τ δ) (hδ : δ ≤ δ') : DataCloseR B₁ B₂ D₁ D₂ τ δ' :=
  { planar :=
      { Xt := fun s hs ↦ (h.planar.Xt s hs).trans hδ
        Phi := fun s hs s' hs' ↦ (h.planar.Phi s hs s' hs').trans hδ
        Rhat := fun s hs s' hs' ↦ (h.planar.Rhat s hs s' hs').trans hδ
        jTh := fun s hs a b hab ↦ (h.planar.jTh s hs a b hab).trans hδ
        jU := fun s hs q a b hab ↦ (h.planar.jU s hs q a b hab).trans hδ
        jOm := fun s hs a b hab ↦ (h.planar.jOm s hs a b hab).trans hδ }
    jTh_hi := fun s hs a b hab ↦ (h.jTh_hi s hs a b hab).trans hδ
    xc := fun s hs ↦ (h.xc s hs).trans hδ
    xcdot := fun s hs ↦ (h.xcdot s hs).trans hδ }

/-- Induction step of `tower_layers_lip`: the layer fields along two paths within `C`, with rates
within `C'`, differ in `C^Mx` by at most `Λ (C + C')`. -/
private theorem tower_layers_lip_aux_main (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) (Mx : ℕ) (hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx) :
    ∀ n : ℕ, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (t₀ t : ℝ) (h Z W : ℝ → E F) (υh υ υ' : ℝ → ℝ) (C C' : ℝ), 0 ≤ t₀ →
    t₀ ≤ t → t ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) W →
      ContinuousOn υ (Icc 0 t) → ContinuousOn υ' (Icc 0 t) → (∀ s ∈ Icc 0 t₀, υ s = υh s) →
      (∀ s ∈ Icc 0 t₀, υ' s = υh s) →
      (∀ s ∈ Icc 0 t, |υ s| ≤ Mυ) → (∀ s ∈ Icc 0 t, |υ' s| ≤ Mυ) → 0 ≤ C → 0 ≤ C' →
      (∀ s ∈ Icc 0 t, ‖Z s - W s‖ ≤ C) → (∀ s ∈ Icc 0 t, |υ s - υ' s| ≤ C') →
      ∀ m, m < n → m ≤ F.k + 1 → ∀ s ∈ Icc (F.tIn m) t,
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ m).Gam s x -
          (fieldOf F Kop Pr κc ops W υ' m).Gam s x) ≤ ENNReal.ofReal (Λ * (C + C')) ∧
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ m).om s x -
          (fieldOf F Kop Pr κc ops W υ' m).om s x) ≤ ENNReal.ofReal (Λ * (C + C')) ∧
        ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx (fun y ↦
          (fieldOf F Kop Pr κc ops Z υ m).v s (y - nodeN F Z m s) q -
          (fieldOf F Kop Pr κc ops W υ' m).v s (y - nodeN F W m s) q) ≤
            ENNReal.ofReal (Λ * (C + C')) := by
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hMx' : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx + 1 :=
    fun m hm ↦ (hMx m hm).trans (Nat.le_succ _)
  obtain ⟨Cr, hCr0, hCr⟩ :=
    tower_layers_reg_aux_main F Kop Pr κc ops hK T R γ c r₀ hF Mυ (Mx + 1) hMx' (F.k + 2)
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hm ↦
      absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
    obtain ⟨Λn, hΛn0, hΛn⟩ := ih
    by_cases hnk : n ≤ F.k + 1
    swap
    · refine ⟨Λn, hΛn0,
          fun t₀ t h Z W υh υ υ' C C' h0 h1 h2 hh hhR hH haZ haW hυc hυ'c hυh hυ'h hυb hυ'b hC hC'
          hZW hυυ m hm hmk ↦
        hΛn t₀ t h Z W υh υ υ' C C' h0 h1 h2 hh hhR hH haZ haW hυc hυ'c hυh hυ'h hυb hυ'b hC hC' hZW
          hυυ m (by omega) hmk⟩
    have hE : ∀ {x y : ℝ}, x ≤ y → ENNReal.ofReal x ≤ ENNReal.ofReal y :=
      fun h ↦ ENNReal.ofReal_le_ofReal h
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · obtain ⟨Lb, hLb0, hLb⟩ := tower_layers_lip_aux_baseLipR F Pr (g := g) R Mx
      refine ⟨max Λn Lb, le_max_of_le_left hΛn0,
          fun t₀ t h Z W υh υ υ' C C' _ _ _ _ hhR _ haZ haW _ _ _ _ _ _ hC hC' hZW
          _ m hm hmk s hs ↦ ?_⟩
      obtain rfl : m = 0 := by omega
      obtain ⟨hregZ, -⟩ := tower_layers_reg_aux_path F hhR haZ
      obtain ⟨hregW, -⟩ := tower_layers_reg_aux_path F hhR haW
      have hs0 : s ∈ Icc 0 t := ⟨(htIn0 0 (by omega)).trans hs.1, hs.2⟩
      have rZ := hregZ s hs0
      have rW := hregW s hs0
      obtain ⟨b1, b2, b3⟩ := hLb Z W s rZ.1 rZ.2.1 rZ.2.2.1 rZ.2.2.2.1 rW.1 rW.2.1
          rW.2.2.1 rW.2.2.2.1
      have hle : Lb * ‖Z s - W s‖ ≤ max Λn Lb * (C + C') := by
        have := hZW s hs0
        calc Lb * ‖Z s - W s‖ ≤ Lb * C := mul_le_mul_of_nonneg_left this hLb0
          _ ≤ max Λn Lb * (C + C') := by nlinarith [le_max_right Λn Lb]
      have hn0 : ∀ (V' : ℝ → E F) t, nodeN F V' 0 t = nodeOf F V' ⟨0, by omega⟩ t := fun V' t ↦ by
        rfl
      rw [tower_layers_reg_aux_fieldOf_zero, tower_layers_reg_aux_fieldOf_zero]
      refine ⟨b1.trans (hE hle), b2.trans (hE hle), fun q ↦ ?_⟩
      rw [hn0, hn0]
      refine (Analysis.cnormOn_mono_set (Set.subset_univ _) Mx _).trans ?_
      rw [Analysis.cnormOn_univ]; exact (b3 q).trans (hE hle)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hn' : n' < F.k + 1 := by omega
    obtain ⟨A1, hA10, hA1⟩ :=
      tower_layers_lip_aux_bgDiffA F Kop Pr κc ops (g := g) Mυ Mx (n' + 1) Cr hCr0
    obtain ⟨A2, hA20, hA2⟩ :=
      tower_layers_lip_aux_bgDiffB F Kop Pr κc ops (g := g) Mυ Mx (n' + 1) Cr hCr0
    obtain ⟨Lc, hLc0, hLc⟩ :=
      ops.lip (F.P (n' + 1)) (F.Nof n') T Cr (γL F r₀ ⟨n', hn'⟩ ^ 2) c (r₀ ⟨n', hn'⟩) Mx
    obtain ⟨CK, hCK0, hCK⟩ := tower_layers_lip_aux_Kdiff Kop hK Mx (g := g)
    set Kδ : ℝ := (A1 + A2 + 1) * (Λn + 1) +
        (γL F r₀ ⟨n', hn'⟩ ^ 3 + γL F r₀ ⟨n', hn'⟩ + 9 * (R ^ 3 + R) +
          24 * R ^ 2 / g.r₀ + 1) with hKδ
    set Λ' : ℝ := max Λn (max (Lc * Kδ) (CK * (Lc * Kδ + 2 * Cr)))
    refine ⟨max Λ' 0, le_max_right _ _,
        fun t₀ t h Z W υh υ υ' C C' h0 h1 h2 hh hhR hH haZ haW hυc hυ'c hυh hυ'h hυb hυ'b hC hC' hZW
        hυυ m hm hmk s hs ↦ ?_⟩
    have IHall := hΛn t₀ t h Z W υh υ υ' C C' h0 h1 h2 hh hhR hH haZ haW hυc hυ'c hυh hυ'h hυb
        hυ'b hC hC' hZW hυυ
    have hCC : 0 ≤ C + C' := by positivity
    by_cases hmn : m < n' + 1
    · obtain ⟨f1, f2, f3⟩ := IHall m hmn hmk s hs
      have hle : Λn * (C + C') ≤ max Λ' 0 * (C + C') :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hCC
      exact ⟨f1.trans (hE hle), f2.trans (hE hle), fun q ↦ (f3 q).trans (hE hle)⟩
    obtain rfl : m = n' + 1 := by omega
    obtain ⟨hregZ, hokZ⟩ := tower_layers_reg_aux_path F hhR haZ
    obtain ⟨hregW, hokW⟩ := tower_layers_reg_aux_path F hhR haW
    have factsZ := fun m (hm : m ≤ F.k + 1) ↦
        hCr t₀ t h Z υh υ h0 h1 h2 hh hhR hH haZ hυc hυh hυb m (by omega) hm
    have factsW := fun m (hm : m ≤ F.k + 1) ↦
        hCr t₀ t h W υh υ' h0 h1 h2 hh hhR hH haW hυ'c hυ'h hυ'b m (by omega) hm
    have hRZ := (factsZ (n' + 1) hmk).2 ⟨n', hn'⟩ rfl
    have hRW := (factsW (n' + 1) hmk).2 ⟨n', hn'⟩ rfl
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hregZ 0 ⟨le_rfl, h0.trans h1⟩).1
    have hγ1 : 1 ≤ γL F r₀ ⟨n', hn'⟩ := hF.γL_one _
    have hD0 : 0 ≤ Λn * (C + C') := by positivity
    have hIH : ∀ i, i < n' + 1 → ∀ s ∈ Icc (F.tIn i) t,
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).Gam s x -
          (fieldOf F Kop Pr κc ops W υ' i).Gam s x) ≤ ENNReal.ofReal (Λn * (C + C')) ∧
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).om s x -
          (fieldOf F Kop Pr κc ops W υ' i).om s x) ≤ ENNReal.ofReal (Λn * (C + C')) ∧
        ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx (fun y ↦
          (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q -
          (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q) ≤
            ENNReal.ofReal (Λn * (C + C')) :=
      fun i hi ↦ IHall i hi (by omega)
    have hbgA := hA1 t Z W υ υ' (Λn * (C + C')) C C' hD0 hC hC' haZ.cont haW.cont hυc hυ'c hυb hυ'b
        hokZ hokW (htIn0 _ hmk)
      (fun i hi ↦ hF.tIn_mono i (n' + 1) hi.le) (fun i hi ↦ (factsZ i (by omega)).1) (fun i hi ↦
        (factsW i (by omega)).1) hIH hZW hυυ
    have hbgB := hA2 t Z W υ υ' (Λn * (C + C')) C C' hD0 hC hC' haZ.cont haW.cont hυc hυ'c hυb hυ'b
        hokZ hokW (htIn0 _ hmk)
      (fun i hi ↦ hF.tIn_mono i (n' + 1) hi.le) (fun i hi ↦ (factsZ i (by omega)).1) (fun i hi ↦
        (factsW i (by omega)).1) hIH hZW hυυ
    set δb : ℝ := (A1 + A2) * (Λn * (C + C') + C + C') with hδb
    have hδb0 : 0 ≤ δb := by positivity
    have hbg : ∀ s ∈ Icc (F.tIn (n' + 1)) t,
        Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ (n' + 1)).Th s x -
          (bg F Kop Pr κc ops W υ' (n' + 1)).Th s x) ≤ ENNReal.ofReal δb ∧
        Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ (n' + 1)).Om s x -
          (bg F Kop Pr κc ops W υ' (n' + 1)).Om s x) ≤ ENNReal.ofReal δb ∧
        (∀ q : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx
          (fun x ↦ (bg F Kop Pr κc ops Z υ (n' + 1)).U s x q -
            (bg F Kop Pr κc ops W υ' (n' + 1)).U s x q) ≤ ENNReal.ofReal δb) ∧
        ‖nodeVelOf F Z υ (n' + 1) (fieldsUpTo F Kop Pr κc ops Z υ (n' + 1)) s -
          nodeVelOf F W υ' (n' + 1) (fieldsUpTo F Kop Pr κc ops W υ' (n' + 1)) s‖ ≤ δb := by
      intro s hs
      obtain ⟨a1, a2⟩ := hbgA s hs
      obtain ⟨b1, b2⟩ := hbgB s hs
      have h1 : A1 * (Λn * (C + C') + C + C') ≤ δb := by rw [hδb]; nlinarith
      have h2 : A2 * (Λn * (C + C') + C + C') ≤ δb := by rw [hδb]; nlinarith
      exact ⟨a1.trans (hE h1), a2.trans (hE h1), fun q ↦ (b1 q).trans (hE h2), b2.trans h2⟩
    have hIt : Icc (F.tIn (n' + 1)) t ⊆ Icc 0 t := Icc_subset_Icc_left (htIn0 _ hmk)
    have hclose := tower_layers_lip_aux_dataClose F Kop Pr κc ops T R γ c r₀ hF Mx hMx ⟨n', hn'⟩ t Z
        W υ υ' C δb Cr hC hδb0
      (fun s hs ↦ hregZ s (hIt hs)) (fun s hs ↦ hregW s (hIt hs)) hRZ hRW
        (fun s hs ↦ hZW s (hIt hs)) hbg
    set δ : ℝ :=
      max ((γL F r₀ ⟨n', hn'⟩ ^ 3 + γL F r₀ ⟨n', hn'⟩ + 9 * (R ^ 3 + R) +
          24 * R ^ 2 / g.r₀ + 1) * C) δb
    have hδ0 : 0 ≤ δ := le_max_of_le_right hδb0
    have hδK : δ ≤ Kδ * (C + C') := by
      have hr0 := g.r₀_pos
      have hR3 : 0 ≤ R ^ 3 + R := by positivity
      have hR2 : 0 ≤ 24 * R ^ 2 / g.r₀ := by positivity
      have hγ3 : 0 ≤ γL F r₀ ⟨n', hn'⟩ ^ 3 + γL F r₀ ⟨n', hn'⟩ := by positivity
      have hco0 : 0 ≤ γL F r₀ ⟨n', hn'⟩ ^ 3 + γL F r₀ ⟨n', hn'⟩ + 9 * (R ^ 3 + R) +
          24 * R ^ 2 / g.r₀ + 1 := by positivity
      have hA0 : 0 ≤ (A1 + A2 + 1) * (Λn + 1) := by positivity
      refine max_le ?_ ?_
      · calc (γL F r₀ ⟨n', hn'⟩ ^ 3 + γL F r₀ ⟨n', hn'⟩ + 9 * (R ^ 3 + R) +
              24 * R ^ 2 / g.r₀ + 1) * C
            ≤ (γL F r₀ ⟨n', hn'⟩ ^ 3 + γL F r₀ ⟨n', hn'⟩ + 9 * (R ^ 3 + R) +
              24 * R ^ 2 / g.r₀ + 1) * (C + C') :=
              mul_le_mul_of_nonneg_left (by linarith) hco0
          _ ≤ Kδ * (C + C') := mul_le_mul_of_nonneg_right (by rw [hKδ]; linarith) hCC
      · rw [hδb]
        have e : (A1 + A2) * (Λn * (C + C') + C + C') = ((A1 + A2) * (Λn + 1)) * (C + C') := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hCC
        rw [hKδ]; nlinarith
    have hAfZ := tower_layers_reg_aux_Aflat F Kop Pr κc ops hF.tIn_mono (htIn0 0 (by omega)) t₀ h Z
        υh υ haZ.hist hυh n' hn' (hH.tIn_le _ hmk)
    have hAfW := tower_layers_reg_aux_Aflat F Kop Pr κc ops hF.tIn_mono (htIn0 0 (by omega)) t₀ h W
        υh υ' haW.hist hυ'h n' hn' (hH.tIn_le _ hmk)
    have hT : t - (bg F Kop Pr κc ops Z υ (n' + 1)).toBackground.tIn ≤ T := by
      change t - F.tIn (n' + 1) ≤ T; linarith [htIn0 _ hmk]
    have hlip := hLc (bg F Kop Pr κc ops Z υ (n' + 1)) (bg F Kop Pr κc ops W υ' (n' + 1))
        (kinOf F Z ⟨n', hn'⟩) (kinOf F W ⟨n', hn'⟩) t hT rfl
      (hAfZ.trans hAfW.symm) hRZ hRW δ hδ0 hclose s hs
    obtain ⟨hG, hO, -, -⟩ := hlip
    have hfin1 : Lc * δ ≤ max Λ' 0 * (C + C') := by
      calc Lc * δ ≤ Lc * (Kδ * (C + C')) := mul_le_mul_of_nonneg_left hδK hLc0
        _ = (Lc * Kδ) * (C + C') := by ring
        _ ≤ max Λ' 0 * (C + C') :=
          mul_le_mul_of_nonneg_right
              ((le_max_of_le_right (le_max_left _ _)).trans (le_max_left _ _)) hCC
    rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ n' hn',
        tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops W υ' n' hn']
    refine ⟨hG.trans (hE hfin1), hO.trans (hE hfin1), fun q ↦ ?_⟩
    obtain ⟨⟨-, hOfZ, -, f4Z⟩, -⟩ := factsZ (n' + 1) hmk
    obtain ⟨⟨-, hOfW, -, f4W⟩, -⟩ := factsW (n' + 1) hmk
    rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ n' hn'] at hOfZ f4Z
    rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops W υ' n' hn'] at hOfW f4W
    obtain ⟨-, -, hsuppZ⟩ := ops.pkg (F.P (n' + 1)) (bg F Kop Pr κc ops Z υ (n' + 1))
        (kinOf F Z ⟨n', hn'⟩) (F.Nof n') t Cr
      (γL F r₀ ⟨n', hn'⟩ ^ 2) c (r₀ ⟨n', hn'⟩) hRZ
    obtain ⟨-, -, hsuppW⟩ := ops.pkg (F.P (n' + 1)) (bg F Kop Pr κc ops W υ' (n' + 1))
        (kinOf F W ⟨n', hn'⟩) (F.Nof n') t Cr
      (γL F r₀ ⟨n', hn'⟩ ^ 2) c (r₀ ⟨n', hn'⟩) hRW
    have hrad : γL F r₀ ⟨n', hn'⟩ ^ 2 * (F.P (n' + 1)).ell ≤ g.R₀ / 2 := by
      have hℓ : 0 < (F.P (n' + 1)).ell := (F.P (n' + 1)).ell_pos
      have hr := hF.radii ⟨n', hn'⟩
      unfold γL
      rw [Real.sq_sqrt (by positivity)]
      have : r₀ ⟨n', hn'⟩ / (2 * (F.P ((⟨n', hn'⟩ : Fin (F.k + 1)).val + 1)).ell) *
          (F.P (n' + 1)).ell = r₀ ⟨n', hn'⟩ / 2 := by
        cas
      rw [this]; linarith [hF.r₀_le ⟨n', hn'⟩]
    have hsub : Metric.closedBall (0 : R2) (γL F r₀ ⟨n', hn'⟩ ^ 2 * (F.P (n' + 1)).ell) ∪
        Metric.closedBall (0 : R2) (g.R₀ / 2) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) :=
          Set.union_subset (Metric.closedBall_subset_closedBall hrad) subset_rfl
    have hK := hCK _ _ (nodeN F Z (n' + 1) s) (nodeN F W (n' + 1) s) (Lc * δ) Cr
        (by positivity) hCr0
      (contDiffOn_univ.1 (hOfZ.smooth s hs)) (contDiffOn_univ.1 (hOfW.smooth s hs))
        ((hokZ s (hIt hs)).2 _) ((hokW s (hIt hs)).2 _)
      ((hsuppZ s hs).2.trans hsub) ((hsuppW s hs).2.trans hsub) hO (f4W s hs).2.1 q
    refine hK.trans (hE ?_)
    have hdn : ‖nodeN F Z (n' + 1) s - nodeN F W (n' + 1) s‖ ≤ C := by
      unfold nodeN
      split <;> exact ((tower_layers_lip_aux_comps F (Z s) (W s)).2.2.2.2 _).trans (hZW s (hIt hs))
    calc CK * (Lc * δ + 2 * Cr * ‖nodeN F Z (n' + 1) s - nodeN F W (n' + 1) s‖)
        ≤ CK * (Lc * (Kδ * (C + C')) + 2 * Cr * (C + C')) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hδK hLc0) ?_) hCK0
          exact mul_le_mul_of_nonneg_left (hdn.trans (by linarith)) (by positivity)
      _ = (CK * (Lc * Kδ + 2 * Cr)) * (C + C') := by ring
      _ ≤ max Λ' 0 * (C + C') :=
        mul_le_mul_of_nonneg_right
            ((le_max_of_le_right (le_max_right _ _)).trans (le_max_left _ _)) hCC

set_option maxHeartbeats 400000 in
-- 200897 heartbeats: 24 `omega`, 17 `positivity`, 14 `linarith`; 313-line proof, 27-line statement
/-- Lipschitz dependence of the tower on the path: for two admissible paths within `C` and rates
within `C'`, the weighted velocity at the centre, the site gradients and the node gradients move by
at most `Λ (C + C')`. -/
theorem tower_layers_lip (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F) (υh υ υ' : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) W →
      ContinuousOn υ (Icc 0 T') → ContinuousOn υ' (Icc 0 T') →
      (∀ s ∈ Icc 0 t₀, υ s = υh s) → (∀ s ∈ Icc 0 t₀, υ' s = υh s) →
      (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) → (∀ s ∈ Icc 0 T', |υ' s| ≤ Mυ) →
      ∀ t ∈ Icc t₀ T', ∀ C C' : ℝ, (∀ s ∈ Icc t₀ t, ‖Z s - W s‖ ≤ C) →
      (∀ s ∈ Icc t₀ t, |υ s - υ' s| ≤ C') →
        (∀ i : Fin (F.k + 1),
          DataCloseR (bg F Kop Pr κc ops Z υ (i.val + 1)) (bg F Kop Pr κc ops W υ' (i.val + 1))
            (kinOf F Z i) (kinOf F W i) t
            (Λ * (C + C'))) ∧
        (∀ n, n ≤ F.k + 1 →
          ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t -
              nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) t‖ ≤ Λ * (C + C')) ∧
        (∀ cw : ℕ → ℝ → ℝ, CentreWeightOK cw →
          ‖UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) -
              UltAtW F cw W υ' (F.k + 2) (fieldsUpTo F Kop Pr κc ops W υ' (F.k + 2)) t
                (xcOf F W t)‖ ≤ Λ * (C + C')) ∧
        (∀ i : Fin (F.k + 1), ‖siteGrads F Kop Pr κc ops Z υ t i -
          siteGrads F Kop Pr κc ops W υ' t i‖ ≤ Λ * (C + C')) ∧
        ∀ i : Fin (F.k + 1), ‖nodeGrads F Kop Pr κc ops Z υ t i -
          nodeGrads F Kop Pr κc ops W υ' t i‖ ≤ Λ * (C + C') := by
  set Mx : ℕ := 1 + ∑ m ∈ Finset.range (F.k + 2), (F.P m).M
  have hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx := by
    intro m hm
    have : (F.P m).M ≤ ∑ m ∈ Finset.range (F.k + 2), (F.P m).M :=
      Finset.single_le_sum (f := fun m ↦ (F.P m).M) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  have hMx1 : 1 ≤ Mx := by omega
  have hMx' : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx + 1 :=
    fun m hm ↦ (hMx m hm).trans (Nat.le_succ _)
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hH' : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hHc : Convex ℝ g.halfPlane := tower_layers_lip_aux_Hconv g
  obtain ⟨Λ, hΛ0, hΛ⟩ := tower_layers_lip_aux_main F Kop Pr κc ops hK T R γ c r₀ hF Mυ
      Mx hMx (F.k + 2)
  obtain ⟨Cr, hCr0, hCr⟩ :=
    tower_layers_reg_aux_main F Kop Pr κc ops hK T R γ c r₀ hF Mυ (Mx + 1) hMx' (F.k + 2)
  have hAB : ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ _ :=
    fun n ↦ tower_layers_lip_aux_bgDiffA F Kop Pr κc ops (g := g) Mυ Mx n Cr hCr0
  choose A1 hA10 hA1 using hAB
  have hBB : ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ _ :=
    fun n ↦ tower_layers_lip_aux_bgDiffB F Kop Pr κc ops (g := g) Mυ Mx n Cr hCr0
  choose A2 hA20 hA2 using hBB
  obtain ⟨Abig, hAbig0, hA1le, hA2le⟩ : ∃ Abig : ℝ, 0 ≤ Abig ∧ (∀ n, n ≤ F.k + 1 → A1 n ≤ Abig) ∧
      ∀ n, n ≤ F.k + 1 → A2 n ≤ Abig := by
    refine ⟨∑ n ∈ Finset.range (F.k + 2), (A1 n + A2 n), Finset.sum_nonneg fun n _ ↦
        add_nonneg (hA10 n) (hA20 n), fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · have := Finset.single_le_sum (f := fun n ↦ A1 n + A2 n) (fun n _ ↦
          add_nonneg (hA10 n) (hA20 n)) (Finset.mem_range.2 (show n < F.k + 2 by omega))
      linarith [hA20 n]
    · have := Finset.single_le_sum (f := fun n ↦ A1 n + A2 n) (fun n _ ↦
          add_nonneg (hA10 n) (hA20 n)) (Finset.mem_range.2 (show n < F.k + 2 by omega))
      linarith [hA10 n]
  have hγ1 : 1 ≤ γ := (hF.γL_one ⟨0, by omega⟩).trans (hF.γL_le ⟨0, by omega⟩)
  set KK : ℝ := Abig * (Λ + 1) + (γ ^ 3 + γ + 9 * (|R| ^ 3 + |R|) + 24 * R ^ 2 / g.r₀ + 1) with hKK
  have hr0pos := g.r₀_pos
  have hKK0 : 0 ≤ KK := by positivity
  set Λf : ℝ := KK + 8 * ((F.k : ℝ) + 2) * (Λ + 2 * Cr) with hΛf
  refine ⟨Λf, by positivity,
      fun t₀ T' h Z W υh υ υ' h0 _ h2 hh hhR hH hadmZ hadmW hυc hυ'c hυh hυ'h hυb hυ'b t
      ht C C' hZW hυυ ↦ ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hZW t₀ ⟨le_rfl, ht.1⟩)
  have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hυυ t₀ ⟨le_rfl, ht.1⟩)
  have hCC : 0 ≤ C + C' := by positivity
  have htT : t ≤ T := ht.2.trans h2
  have haZ : Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) Z :=
    ⟨hadmZ.hist, hadmZ.cont.mono (Icc_subset_Icc_right ht.2), fun s hs ↦
      hadmZ.mem s ⟨hs.1, hs.2.trans ht.2⟩⟩
  have haW : Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) W :=
    ⟨hadmW.hist, hadmW.cont.mono (Icc_subset_Icc_right ht.2), fun s hs ↦
      hadmW.mem s ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hZW' : ∀ s ∈ Icc 0 t, ‖Z s - W s‖ ≤ C := by
    intro s hs
    by_cases hst : s ≤ t₀
    · rw [hadmZ.hist s ⟨hs.1, hst⟩, hadmW.hist s ⟨hs.1, hst⟩, sub_self, norm_zero]; exact hC0
    · exact hZW s ⟨le_of_not_ge hst, hs.2⟩
  have hυυ' : ∀ s ∈ Icc 0 t, |υ s - υ' s| ≤ C' := by
    intro s hs
    by_cases hst : s ≤ t₀
    · rw [hυh s ⟨hs.1, hst⟩, hυ'h s ⟨hs.1, hst⟩, sub_self, abs_zero]; exact hC'0
    · exact hυυ s ⟨le_of_not_ge hst, hs.2⟩
  have hυct := hυc.mono (Icc_subset_Icc_right ht.2)
  have hυ'ct := hυ'c.mono (Icc_subset_Icc_right ht.2)
  have hυbt : ∀ s ∈ Icc 0 t, |υ s| ≤ Mυ := fun s hs ↦ hυb s ⟨hs.1, hs.2.trans ht.2⟩
  have hυ'bt : ∀ s ∈ Icc 0 t, |υ' s| ≤ Mυ := fun s hs ↦ hυ'b s ⟨hs.1, hs.2.trans ht.2⟩
  have hdiff := hΛ t₀ t h Z W υh υ υ' C C' h0 ht.1 htT hh hhR hH haZ haW hυct hυ'ct hυh hυ'h hυbt
      hυ'bt hC0 hC'0 hZW' hυυ'
  have factsZ := fun m (hm : m ≤ F.k + 1) ↦
      hCr t₀ t h Z υh υ h0 ht.1 htT hh hhR hH haZ hυct hυh hυbt m (by omega) hm
  have factsW := fun m (hm : m ≤ F.k + 1) ↦
      hCr t₀ t h W υh υ' h0 ht.1 htT hh hhR hH haW hυ'ct hυ'h hυ'bt m (by omega) hm
  obtain ⟨hregZ, hokZ⟩ := tower_layers_reg_aux_path F hhR haZ
  obtain ⟨hregW, hokW⟩ := tower_layers_reg_aux_path F hhR haW
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hregZ 0 ⟨le_rfl, h0.trans ht.1⟩).1
  have hRabs : |R| = R := abs_of_nonneg hR0
  have htt : t ∈ Icc 0 t := ⟨h0.trans ht.1, le_rfl⟩
  have hIH : ∀ n, n ≤ F.k + 1 → ∀ i, i < n → ∀ s ∈ Icc (F.tIn i) t,
      Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).Gam s x -
        (fieldOf F Kop Pr κc ops W υ' i).Gam s x) ≤ ENNReal.ofReal (Λ * (C + C')) ∧
      Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).om s x -
        (fieldOf F Kop Pr κc ops W υ' i).om s x) ≤ ENNReal.ofReal (Λ * (C + C')) ∧
      ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q -
        (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q) ≤
          ENNReal.ofReal (Λ * (C + C')) :=
    fun n hn i hi ↦ hdiff i (by omega) (by omega)
  have hD0 : 0 ≤ Λ * (C + C') := by positivity
  have hbg : ∀ n, n ≤ F.k + 1 → ∀ s ∈ Icc (F.tIn n) t,
      Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ n).Th s x -
        (bg F Kop Pr κc ops W υ' n).Th s x) ≤ ENNReal.ofReal (Abig * (Λ + 1) * (C + C')) ∧
      Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ n).Om s x -
        (bg F Kop Pr κc ops W υ' n).Om s x) ≤ ENNReal.ofReal (Abig * (Λ + 1) * (C + C')) ∧
      (∀ q : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx
        (fun x ↦ (bg F Kop Pr κc ops Z υ n).U s x q - (bg F Kop Pr κc ops W υ' n).U s x q) ≤
          ENNReal.ofReal (Abig * (Λ + 1) * (C + C'))) ∧
      ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s -
        nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s‖ ≤
        Abig * (Λ + 1) * (C + C') := by
    intro n hn s hs
    have a := hA1 n t Z W υ υ' (Λ * (C + C')) C C' hD0 hC0 hC'0 haZ.cont haW.cont hυct hυ'ct hυbt
        hυ'bt hokZ hokW (htIn0 n hn)
      (fun i hi ↦ hF.tIn_mono i n hi.le) (fun i hi ↦ (factsZ i (by omega)).1) (fun i hi ↦
        (factsW i (by omega)).1) (hIH n hn) hZW' hυυ' s hs
    have b := hA2 n t Z W υ υ' (Λ * (C + C')) C C' hD0 hC0 hC'0 haZ.cont haW.cont hυct hυ'ct hυbt
        hυ'bt hokZ hokW (htIn0 n hn)
      (fun i hi ↦ hF.tIn_mono i n hi.le) (fun i hi ↦ (factsZ i (by omega)).1) (fun i hi ↦
        (factsW i (by omega)).1) (hIH n hn) hZW' hυυ' s hs
    have e : Λ * (C + C') + C + C' = (Λ + 1) * (C + C') := by ring
    rw [e] at a b
    have h1 : A1 n * ((Λ + 1) * (C + C')) ≤ Abig * (Λ + 1) * (C + C') := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hA1le n hn) (by positivity)
    have h2 : A2 n * ((Λ + 1) * (C + C')) ≤ Abig * (Λ + 1) * (C + C') := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hA2le n hn) (by positivity)
    exact ⟨a.1.trans (ENNReal.ofReal_le_ofReal h1), a.2.trans (ENNReal.ofReal_le_ofReal h1),
      fun q ↦ (b.1 q).trans (ENNReal.ofReal_le_ofReal h2), b.2.trans h2⟩
  have hΛCr : 0 ≤ Λ + 2 * Cr := by positivity
  have hKKΛ : KK ≤ Λf := by
    rw [hΛf]; have : 0 ≤ 8 * ((F.k : ℝ) + 2) * (Λ + 2 * Cr) := by positivity
    linarith
  have hKKle : KK * (C + C') ≤ Λf * (C + C') := mul_le_mul_of_nonneg_right hKKΛ hCC
  have hcore : Λ * (C + C') + 2 * Cr * C ≤ (Λ + 2 * Cr) * (C + C') := by
    nlinarith [mul_nonneg hCr0 hC'0]
  have hbig : 8 * ((F.k : ℝ) + 2) * ((Λ + 2 * Cr) * (C + C')) ≤ Λf * (C + C') := by
    rw [hΛf]; nlinarith [mul_nonneg hKK0 hCC]
  have hWfacts : ∀ i, i ≤ F.k + 1 → ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t) q)
        g.halfPlane ∧
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i).v t (y - nodeN F W i t) q)
        g.halfPlane ∧
      Analysis.cnormOn g.halfPlane Mx (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t) q -
        (fieldOf F Kop Pr κc ops W υ' i).v t (y - nodeN F W i t) q) ≤
          ENNReal.ofReal (Λ * (C + C')) ∧
      Analysis.cnormOn g.halfPlane (Mx + 1) (fun y ↦
        (fieldOf F Kop Pr κc ops W υ' i).v t (y - nodeN F W i t) q) ≤ ENNReal.ofReal Cr := by
    intro i hi q
    have hti : t ∈ Icc (F.tIn i) t := ⟨hH.tIn_le i hi |>.trans ht.1, le_rfl⟩
    obtain ⟨⟨-, -, f3, _⟩, -⟩ := factsZ i hi
    obtain ⟨⟨-, -, g3, g4⟩, -⟩ := factsW i hi
    exact ⟨(f3 q).smooth t hti, (g3 q).smooth t hti,
        (hdiff i (by omega) hi t hti).2.2 q, (g4 t hti).2.2 q⟩
  have hxcZH : xcOf F Z t ∈ g.halfPlane := smoothFam_Kop_aux_half g (by
    have h1 : ‖xcOf F Z t‖ ≤ g.R₀ / 2 := (hokZ t htt).1
    have h2 : |(xcOf F Z t) 1| ≤ ‖xcOf F Z t‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + (xcOf F Z t) 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hxcWH : xcOf F W t ∈ g.halfPlane := smoothFam_Kop_aux_half g (by
    have h1 : ‖xcOf F W t‖ ≤ g.R₀ / 2 := (hokW t htt).1
    have h2 : |(xcOf F W t) 1| ≤ ‖xcOf F W t‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + (xcOf F W t) 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hndH : ∀ (V' : ℝ → E F), (∀ m, g.NodeOK (nodeN F V' m t)) → ∀ m, nodeN F V' m t ∈
      g.halfPlane := fun V' hV m ↦
    smoothFam_Kop_aux_half g (by
      have h1 : ‖nodeN F V' m t‖ ≤ g.R₀ / 2 := hV m
      have h2 : |(nodeN F V' m t) 1| ≤ ‖nodeN F V' m t‖ := abs_apply_le_norm _ 1
      change g.r₀ / 2 ≤ g.r₀ + (nodeN F V' m t) 1
      linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  obtain ⟨-, -, -, c4, c5⟩ := tower_layers_lip_aux_comps F (Z t) (W t)
  have hdZt : ‖Z t - W t‖ ≤ C := hZW' t htt
  have hdxc : ‖xcOf F Z t - xcOf F W t‖ ≤ C := c4.trans hdZt
  have hdnd : ∀ m, ‖nodeN F Z m t - nodeN F W m t‖ ≤ C := fun m ↦ by
    unfold nodeN; split <;> exact (c5 _).trans hdZt
  have hgrad : ∀ i, i ≤ F.k + 1 → ∀ (a b : R2), a ∈ g.halfPlane → b ∈ g.halfPlane → ‖a - b‖ ≤ C →
      ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i).v t) (a - nodeN F Z i t) -
        fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' i).v t) (b - nodeN F W i t)‖ ≤
        4 * (Λ * (C + C') + 2 * Cr * C) := by
    intro i hi a b ha hb hab
    have eZ : fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i).v t) (a - nodeN F Z i t) =
        fderiv ℝ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t)) a := by
      rw [show (fun y ↦ (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t)) = fun y ↦
          (fieldOf F Kop Pr κc ops Z υ i).v t (y + -nodeN F Z i t)
        from by simp only [sub_eq_add_neg], fderiv_comp_add_right, ← sub_eq_add_neg]
    have eW : fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' i).v t) (b - nodeN F W i t) =
        fderiv ℝ (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i).v t (y - nodeN F W i t)) b := by
      rw [show (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i).v t (y - nodeN F W i t)) = fun y ↦
          (fieldOf F Kop Pr κc ops W υ' i).v t (y + -nodeN F W i t)
        from by simp only [sub_eq_add_neg], fderiv_comp_add_right, ← sub_eq_add_neg]
    rw [eZ, eW]
    refine tower_layers_lip_aux_fderivDiffPt hH' (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t))
      (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i).v t (y - nodeN F W i t))
        (fun q ↦ (hWfacts i hi q).1) (fun q ↦ (hWfacts i hi q).2.1) ha hb _
      fun q j ↦ ?_
    obtain ⟨f1, f2, f3, f4⟩ := hWfacts i hi q
    exact (tower_layers_lip_aux_ptViaW hH' hHc f1 f2 hD0 hCr0 f3 f4 [j]
        (by simp; omega) ha hb).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity)))
  have hgradle : 4 * (Λ * (C + C') + 2 * Cr * C) ≤ 8 * ((Λ + 2 * Cr) * (C + C')) := by
    nlinarith [mul_nonneg hΛCr hCC]
  refine ⟨fun i ↦ ?_, fun n hn ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hti : Icc (F.tIn (i.val + 1)) t ⊆ Icc 0 t := Icc_subset_Icc_left (htIn0 _ (by omega))
    have hcl := tower_layers_lip_aux_dataClose F Kop Pr κc ops T R γ c r₀ hF Mx hMx i t Z W υ υ' C
        (Abig * (Λ + 1) * (C + C')) Cr hC0
      (by positivity) (fun s hs ↦ hregZ s (hti hs)) (fun s hs ↦ hregW s (hti hs))
      ((factsZ (i.val + 1) (by omega)).2 i rfl) ((factsW (i.val + 1) (by omega)).2 i rfl)
        (fun s hs ↦ hZW' s (hti hs))
      (hbg (i.val + 1) (by omega))
    have hle : max ((γL F r₀ i ^ 3 + γL F r₀ i + 9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀ + 1) * C)
        (Abig * (Λ + 1) * (C + C')) ≤ Λf * (C + C') := by
      refine max_le ?_ ?_
      · have hγL : γL F r₀ i ≤ γ := hF.γL_le i
        have hγL1 : 1 ≤ γL F r₀ i := hF.γL_one i
        have h3 : γL F r₀ i ^ 3 ≤ γ ^ 3 := by gcongr
        refine le_trans ?_ hKKle
        have hA0 : 0 ≤ Abig * (Λ + 1) := by positivity
        have hcoef : γL F r₀ i ^ 3 + γL F r₀ i + 9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀ + 1 ≤ KK := by
          rw [hKK, hRabs]; linarith
        have hcoef0 : 0 ≤ γL F r₀ i ^ 3 + γL F r₀ i + 9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀ + 1 := by
          positivity
        calc (γL F r₀ i ^ 3 + γL F r₀ i + 9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀ + 1) * C ≤
              (γL F r₀ i ^ 3 + γL F r₀ i + 9 * (R ^ 3 + R) + 24 * R ^ 2 / g.r₀ + 1) * (C + C') :=
              mul_le_mul_of_nonneg_left (by linarith) hcoef0
          _ ≤ KK * (C + C') := mul_le_mul_of_nonneg_right hcoef hCC
      · refine le_trans ?_ hKKle
        have hx : 0 ≤ γ ^ 3 + γ + 9 * (|R| ^ 3 + |R|) + 24 * R ^ 2 / g.r₀ + 1 := by positivity
        have : Abig * (Λ + 1) ≤ KK := by rw [hKK]; linarith
        exact mul_le_mul_of_nonneg_right this hCC
    exact tower_layers_lip_aux_closeMono hcl hle
  · refine ((hbg n hn t ⟨(hH.tIn_le n hn).trans ht.1, le_rfl⟩).2.2.2).trans (le_trans ?_ hKKle)
    have hx : 0 ≤ γ ^ 3 + γ + 9 * (|R| ^ 3 + |R|) + 24 * R ^ 2 / g.r₀ + 1 := by positivity
    have : Abig * (Λ + 1) ≤ KK := by rw [hKK]; linarith
    exact mul_le_mul_of_nonneg_right this hCC
  · intro cw hcw
    have hcw1 : ∀ i, |cw i t| ≤ 1 :=
      fun i ↦ abs_le.2 ⟨by linarith [(hcw.mem i t).1], (hcw.mem i t).2⟩
    have hU : ∀ (V' : ℝ → E F) (w : ℝ → ℝ),
        UltAtW F cw V' w (F.k + 2) (fieldsUpTo F Kop Pr κc ops V' w (F.k + 2)) t (xcOf F V' t) =
        ∑ i : Fin (F.k + 2), cw i.val t • (fieldOf F Kop Pr κc ops V' w i.val).v t
          (xcOf F V' t - nodeN F V' i.val t) := by
      intro V' w
      rw [tower_layers_reg_aux_UltAtW_eq]
      have h0 := vStAt_centre F V' w t
      unfold vStAt at h0
      rw [h0, zero_add]
    rw [hU, hU, ← Finset.sum_sub_distrib]
    have hq : ∀ q : Fin 2, |(∑ i : Fin (F.k + 2),
        (cw i.val t • (fieldOf F Kop Pr κc ops Z υ i.val).v t (xcOf F Z t - nodeN F Z i.val t) -
        cw i.val t • (fieldOf F Kop Pr κc ops W υ' i.val).v t (xcOf F W t - nodeN F W i.val t)))
          q| ≤ (F.k + 2) * (Λ * (C + C') + 2 * Cr * C) := by
      intro q
      rw [tower_layers_reg_aux_sumApplyFin]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb : ∀ i : Fin (F.k + 2),
          |(cw i.val t • (fieldOf F Kop Pr κc ops Z υ i.val).v t (xcOf F Z t - nodeN F Z i.val t) -
          cw i.val t • (fieldOf F Kop Pr κc ops W υ' i.val).v t (xcOf F W t - nodeN F W i.val t))
            q| ≤ Λ * (C + C') + 2 * Cr * C := by
        intro i
        rw [← smul_sub, PiLp.smul_apply, smul_eq_mul, abs_mul, PiLp.sub_apply]
        obtain ⟨f1, f2, f3, f4⟩ := hWfacts i.val (by omega) q
        have h := (tower_layers_lip_aux_ptVia hH' hHc f1 f2 hD0 hCr0 f3 f4 hxcZH hxcWH).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdxc (by positivity)))
        calc |cw i.val t| * |((fieldOf F Kop Pr κc ops Z υ i.val).v t
              (xcOf F Z t - nodeN F Z i.val t)) q -
              ((fieldOf F Kop Pr κc ops W υ' i.val).v t (xcOf F W t - nodeN F W i.val t)) q| ≤
                1 * (Λ * (C + C') + 2 * Cr * C) :=
              mul_le_mul (hcw1 _) h (abs_nonneg _) zero_le_one
          _ = Λ * (C + C') + 2 * Cr * C := one_mul _
      calc ∑ i : Fin (F.k + 2),
            |(cw i.val t • (fieldOf F Kop Pr κc ops Z υ i.val).v t
              (xcOf F Z t - nodeN F Z i.val t) -
            cw i.val t • (fieldOf F Kop Pr κc ops W υ' i.val).v t
              (xcOf F W t - nodeN F W i.val t)) q|
          ≤ ∑ _i : Fin (F.k + 2), (Λ * (C + C') + 2 * Cr * C) := Finset.sum_le_sum fun i _ ↦ hb i
        _ = (F.k + 2) * (Λ * (C + C') + 2 * Cr * C) := by cas
    rw [eq_smul_e_add_smul_e (∑ i : Fin (F.k + 2),
        (cw i.val t • (fieldOf F Kop Pr κc ops Z υ i.val).v t (xcOf F Z t - nodeN F Z i.val t) -
        cw i.val t • (fieldOf F Kop Pr κc ops W υ' i.val).v t (xcOf F W t - nodeN F W i.val t)))]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    have h0' := hq 0; have h1' := hq 1
    have hk2 : (0 : ℝ) ≤ F.k + 2 := by positivity
    have hstep : ((F.k : ℝ) + 2) * (Λ * (C + C') + 2 * Cr * C) ≤
        ((F.k : ℝ) + 2) * ((Λ + 2 * Cr) * (C + C')) :=
      mul_le_mul_of_nonneg_left hcore hk2
    linarith
  · change ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (xcOf F Z t - nodeN F Z i.val t) -
      fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' i.val).v t) (xcOf F W t - nodeN F W i.val t)‖ ≤
        Λf * (C + C')
    refine (hgrad i.val (by omega) _ _ hxcZH hxcWH hdxc).trans (hgradle.trans ?_)
    nlinarith [mul_nonneg hΛCr hCC]
  · change ‖∑ m : Fin (i.val + 1),
        fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) -
      ∑ m : Fin (i.val + 1), fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' m.val).v t)
        (nodeN F W (i.val + 1) t - nodeN F W m.val t)‖ ≤ Λf * (C + C')
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ m : Fin (i.val + 1),
        ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) -
        fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' m.val).v t)
          (nodeN F W (i.val + 1) t - nodeN F W m.val t)‖ ≤ 8 * ((Λ + 2 * Cr) * (C + C')) :=
      fun m ↦
        (hgrad m.val (by omega) _ _ (hndH Z (hokZ t htt).2 _)
          (hndH W (hokW t htt).2 _) (hdnd _)).trans hgradle
    calc ∑ m : Fin (i.val + 1),
          ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
          (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) -
          fderiv ℝ ((fieldOf F Kop Pr κc ops W υ' m.val).v t)
            (nodeN F W (i.val + 1) t - nodeN F W m.val t)‖
        ≤ ∑ _m : Fin (i.val + 1), 8 * ((Λ + 2 * Cr) * (C + C')) := Finset.sum_le_sum fun m _ ↦ hb m
      _ = (i.val + 1) * (8 * ((Λ + 2 * Cr) * (C + C'))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Λf * (C + C') := by
          have hi1 : (i.val : ℝ) + 1 ≤ F.k + 2 := by
            have : (i.val : ℝ) + 1 ≤ F.k + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
            linarith
          have hp : 0 ≤ 8 * ((Λ + 2 * Cr) * (C + C')) := by positivity
          calc ((i.val : ℝ) + 1) * (8 * ((Λ + 2 * Cr) * (C + C'))) ≤
                ((F.k : ℝ) + 2) * (8 * ((Λ + 2 * Cr) * (C + C'))) :=
                mul_le_mul_of_nonneg_right hi1 hp
            _ ≤ Λf * (C + C') := by linarith

/-- The site and node gradients are Lipschitz in the rate: two rates that agree up to `s` and differ
by `C` after give gradients within `Cv (t - s) C`. -/
theorem tower_J_vlip (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ υ' : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ContinuousOn υ (Icc 0 T') → ContinuousOn υ' (Icc 0 T') →
      (∀ s ∈ Icc 0 t₀, υ s = υh s) → (∀ s ∈ Icc 0 t₀, υ' s = υh s) →
      (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) → (∀ s ∈ Icc 0 T', |υ' s| ≤ Mυ) →
      ∀ s ∈ Icc t₀ T', (∀ r ∈ Icc 0 s, υ r = υ' r) →
        ∀ t ∈ Icc s T', ∀ C : ℝ, (∀ r ∈ Icc s t, |υ r - υ' r| ≤ C) →
          ∀ i : Fin (F.k + 1),
            ‖siteGrads F Kop Pr κc ops Z υ t i - siteGrads F Kop Pr κc ops Z υ' t i‖ ≤
              Cv * (t - s) * C ∧
            ‖nodeGrads F Kop Pr κc ops Z υ t i - nodeGrads F Kop Pr κc ops Z υ' t i‖ ≤
              Cv * (t - s) * C := by
  set Mx : ℕ := 1 + ∑ m ∈ Finset.range (F.k + 2), (F.P m).M
  have hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M ≤ Mx := by
    intro m hm
    have : (F.P m).M ≤ ∑ m ∈ Finset.range (F.k + 2), (F.P m).M :=
      Finset.single_le_sum (f := fun m ↦ (F.P m).M) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  have hMx1 : 1 ≤ Mx := by omega
  have hMx' : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx + 1 := fun m hm ↦ Nat.succ_le_succ (hMx m hm)
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hH' : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  obtain ⟨Λ, hΛ0, hΛ⟩ := tower_layers_lip F Kop Pr κc ops hK T R γ c r₀ hF Mυ
  obtain ⟨Cr, hCr0, hCr⟩ :=
    tower_layers_reg_aux_main F Kop Pr κc ops hK T R γ c r₀ hF Mυ (Mx + 1) hMx' (F.k + 2)
  have hLv : ∀ i : Fin (F.k + 1), ∃ Lv : ℝ, 0 ≤ Lv ∧ _ :=
    fun i ↦ ops.vlip (F.P (i.val + 1)) (F.Nof i.val) T Cr (γL F r₀ i ^ 2) c (r₀ i) Mx
  choose Lv hLv0 hLv using hLv
  obtain ⟨CK, hCK0, hCK⟩ := tower_layers_lip_aux_Kdiff Kop hK Mx (g := g)
  set Lvbig : ℝ := ∑ i : Fin (F.k + 1), Lv i
  have hLvbig0 : 0 ≤ Lvbig := Finset.sum_nonneg fun i _ ↦ hLv0 i
  have hLvle : ∀ i, Lv i ≤ Lvbig :=
    fun i ↦ Finset.single_le_sum (f := fun i ↦ Lv i) (fun i _ ↦ hLv0 i) (Finset.mem_univ i)
  set Cv : ℝ := 4 * CK * Lvbig * Λ * ((F.k : ℝ) + 2) with hCv
  refine ⟨Cv, by positivity,
      fun t₀ T' h Z υh υ υ' h0 h1 h2 hh hhR hH hadm hυc hυ'c hυh hυ'h hυb hυ'b s hs
      hagr t ht C hC i ↦ ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC s ⟨le_rfl, ht.1⟩)
  have hts : 0 ≤ t - s := by linarith [ht.1]
  have htT' : t ≤ T' := ht.2
  have ht0 : t₀ ≤ t := hs.1.trans ht.1
  have htT : t ≤ T := htT'.trans h2
  have hυυ : ∀ r ∈ Icc t₀ t, |υ r - υ' r| ≤ C := by
    intro r hr
    by_cases hrs : r ≤ s
    · rw [hagr r ⟨h0.trans hr.1, hrs⟩, sub_self, abs_zero]; exact hC0
    · exact hC r ⟨le_of_not_ge hrs, hr.2⟩
  have hcl := hΛ t₀ T' h Z Z υh υ υ' h0 h1 h2 hh hhR hH hadm hadm hυc hυ'c hυh hυ'h hυb hυ'b t
      ⟨ht0, htT'⟩ 0 C
    (fun r _ ↦ by rw [sub_self, norm_zero]) hυυ
  obtain ⟨hclose, -, -, -, -⟩ := hcl
  simp only [zero_add] at hclose
  have haZ : Kit.VolterraAdm 0 t₀ t h (Region F R γ c r₀) Z :=
    ⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right htT'), fun r hr ↦
      hadm.mem r ⟨hr.1, hr.2.trans htT'⟩⟩
  have hυct := hυc.mono (Icc_subset_Icc_right htT')
  have hυ'ct := hυ'c.mono (Icc_subset_Icc_right htT')
  have hυbt : ∀ r ∈ Icc 0 t, |υ r| ≤ Mυ := fun r hr ↦ hυb r ⟨hr.1, hr.2.trans htT'⟩
  have hυ'bt : ∀ r ∈ Icc 0 t, |υ' r| ≤ Mυ := fun r hr ↦ hυ'b r ⟨hr.1, hr.2.trans htT'⟩
  have facts := fun m (hm : m ≤ F.k + 1) ↦
      hCr t₀ t h Z υh υ h0 ht0 htT hh hhR hH haZ hυct hυh hυbt m (by omega) hm
  have facts' := fun m (hm : m ≤ F.k + 1) ↦
      hCr t₀ t h Z υh υ' h0 ht0 htT hh hhR hH haZ hυ'ct hυ'h hυ'bt m (by omega) hm
  obtain ⟨_, hok⟩ := tower_layers_reg_aux_path F hhR haZ
  have htt : t ∈ Icc 0 t := ⟨h0.trans ht0, le_rfl⟩
  have hvl : ∀ j : Fin (F.k + 1),
      Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ (j.val + 1)).om t x -
        (fieldOf F Kop Pr κc ops Z υ' (j.val + 1)).om t x) ≤
        ENNReal.ofReal (Lvbig * (t - s) * (Λ * C)) := by
    intro j
    have hRZ := (facts (j.val + 1) (by omega)).2 j rfl
    have hRW := (facts' (j.val + 1) (by omega)).2 j rfl
    have hAf := tower_layers_reg_aux_Aflat F Kop Pr κc ops hF.tIn_mono (htIn0 0 (by omega)) t₀ h Z
        υh υ hadm.hist hυh j.val j.isLt (hH.tIn_le _ (by omega))
    have hAf' := tower_layers_reg_aux_Aflat F Kop Pr κc ops hF.tIn_mono (htIn0 0 (by omega)) t₀ h Z
        υh υ' hadm.hist hυ'h j.val j.isLt (hH.tIn_le _ (by omega))
    have hTj : t - (bg F Kop Pr κc ops Z υ (j.val + 1)).toBackground.tIn ≤ T := by
      change t - F.tIn (j.val + 1) ≤ T; linarith [htIn0 (j.val + 1) (by omega)]
    have htInj : (bg F Kop Pr κc ops Z υ (j.val + 1)).toBackground.tIn ≤ s :=
      (hH.tIn_le (j.val + 1) (by omega)).trans hs.1
    obtain ⟨hagree, -, -⟩ := tower_causal F Kop Pr κc ops T R γ c r₀ hF Z Z υ υ' s
        (fun _ _ ↦ rfl) hagr
    have hD := hLv j (bg F Kop Pr κc ops Z υ (j.val + 1)) (bg F Kop Pr κc ops Z υ' (j.val + 1))
        (kinOf F Z j) t s hTj rfl htInj
      (hAf.trans hAf'.symm) hRZ hRW (hagree j htInj) (Λ * C) (by positivity) (hclose j)
        t ⟨ht.1, le_rfl⟩
    rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ j.val j.isLt,
        tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ' j.val j.isLt]
    refine hD.2.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (t - s) * (Λ * C) := by positivity
    nlinarith [hLvle j]
  have hW : ∀ m, m ≤ F.k + 1 → ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q)
        g.halfPlane ∧
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ' m).v t (y - nodeN F Z m t) q)
        g.halfPlane ∧
      Analysis.cnormOn g.halfPlane Mx (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q -
        (fieldOf F Kop Pr κc ops Z υ' m).v t (y - nodeN F Z m t) q) ≤
          ENNReal.ofReal (CK * Lvbig * Λ * (t - s) * C) := by
    intro m hm q
    have htm : t ∈ Icc (F.tIn m) t := ⟨(hH.tIn_le m hm).trans ht0, le_rfl⟩
    obtain ⟨⟨-, hO, f3, f4⟩, -⟩ := facts m hm
    obtain ⟨⟨-, hO', g3, g4⟩, -⟩ := facts' m hm
    refine ⟨(f3 q).smooth t htm, (g3 q).smooth t htm, ?_⟩
    rcases m with _ | j
    · rw [tower_layers_reg_aux_fieldOf_zero, tower_layers_reg_aux_fieldOf_zero]
      simp only [sub_self]
      exact (Evolution.cnormOn_const_le _ _ _).trans
          (by rw [abs_zero]; exact ENNReal.ofReal_le_ofReal (by positivity))
    · have hj : j < F.k + 1 := by omega
      have hRZ := (facts (j + 1) hm).2 ⟨j, hj⟩ rfl
      have hRW := (facts' (j + 1) hm).2 ⟨j, hj⟩ rfl
      rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ j hj] at hO f4 ⊢
      rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ' j hj] at hO' g4 ⊢
      obtain ⟨-, -, hsupp⟩ := ops.pkg (F.P (j + 1)) (bg F Kop Pr κc ops Z υ (j + 1))
          (kinOf F Z ⟨j, hj⟩) (F.Nof j) t Cr
        (γL F r₀ ⟨j, hj⟩ ^ 2) c (r₀ ⟨j, hj⟩) hRZ
      obtain ⟨-, -, hsupp'⟩ := ops.pkg (F.P (j + 1)) (bg F Kop Pr κc ops Z υ' (j + 1))
          (kinOf F Z ⟨j, hj⟩) (F.Nof j) t Cr
        (γL F r₀ ⟨j, hj⟩ ^ 2) c (r₀ ⟨j, hj⟩) hRW
      have hrad : γL F r₀ ⟨j, hj⟩ ^ 2 * (F.P (j + 1)).ell ≤ g.R₀ / 2 := by
        have hℓ : 0 < (F.P (j + 1)).ell := (F.P (j + 1)).ell_pos
        have hr := hF.radii ⟨j, hj⟩
        unfold γL
        rw [Real.sq_sqrt (by positivity)]
        have : r₀ ⟨j, hj⟩ / (2 * (F.P ((⟨j, hj⟩ : Fin (F.k + 1)).val + 1)).ell) *
            (F.P (j + 1)).ell = r₀ ⟨j, hj⟩ / 2 := by
          cas
        rw [this]; linarith [hF.r₀_le ⟨j, hj⟩]
      have hsub : Metric.closedBall (0 : R2) (γL F r₀ ⟨j, hj⟩ ^ 2 * (F.P (j + 1)).ell) ∪
          Metric.closedBall (0 : R2) (g.R₀ / 2) ⊆
          Metric.closedBall (0 : R2) (g.R₀ / 2) :=
            Set.union_subset (Metric.closedBall_subset_closedBall hrad) subset_rfl
      have hd := hvl ⟨j, hj⟩
      rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ j hj,
          tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ' j hj] at hd
      have hK := hCK _ _ (nodeN F Z (j + 1) t) (nodeN F Z (j + 1) t) (Lvbig * (t - s) * (Λ * C)) Cr
          (by positivity) hCr0
        (contDiffOn_univ.1 (hO.smooth t htm)) (contDiffOn_univ.1 (hO'.smooth t htm))
          ((hok t htt).2 _) ((hok t htt).2 _)
        ((hsupp t htm).2.trans hsub) ((hsupp' t htm).2.trans hsub) hd (g4 t htm).2.1 q
      refine hK.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [sub_self, norm_zero]; ring
  have hxcH : xcOf F Z t ∈ g.halfPlane := smoothFam_Kop_aux_half g (by
    have h1 : ‖xcOf F Z t‖ ≤ g.R₀ / 2 := (hok t htt).1
    have h2 : |(xcOf F Z t) 1| ≤ ‖xcOf F Z t‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + (xcOf F Z t) 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hndH : ∀ m, nodeN F Z m t ∈ g.halfPlane := fun m ↦ smoothFam_Kop_aux_half g (by
    have h1 : ‖nodeN F Z m t‖ ≤ g.R₀ / 2 := (hok t htt).2 m
    have h2 : |(nodeN F Z m t) 1| ≤ ‖nodeN F Z m t‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + (nodeN F Z m t) 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hgrad : ∀ m, m ≤ F.k + 1 → ∀ (a : R2), a ∈ g.halfPlane →
      ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m).v t) (a - nodeN F Z m t) -
        fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ' m).v t) (a - nodeN F Z m t)‖ ≤
        4 * (CK * Lvbig * Λ * (t - s) * C) := by
    intro m hm a ha
    have eZ : ∀ (w : ℝ → ℝ), fderiv ℝ ((fieldOf F Kop Pr κc ops Z w m).v t) (a - nodeN F Z m t) =
        fderiv ℝ (fun y ↦ (fieldOf F Kop Pr κc ops Z w m).v t (y - nodeN F Z m t)) a := by
      intro w
      rw [show (fun y ↦ (fieldOf F Kop Pr κc ops Z w m).v t (y - nodeN F Z m t)) = fun y ↦
          (fieldOf F Kop Pr κc ops Z w m).v t (y + -nodeN F Z m t)
        from by simp only [sub_eq_add_neg], fderiv_comp_add_right, ← sub_eq_add_neg]
    rw [eZ υ, eZ υ']
    refine tower_layers_lip_aux_fderivDiffPt hH' (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t))
      (fun y ↦ (fieldOf F Kop Pr κc ops Z υ' m).v t (y - nodeN F Z m t)) (fun q ↦ (hW m hm q).1)
        (fun q ↦ (hW m hm q).2.1) ha ha _
      fun q j ↦ ?_
    obtain ⟨f1, f2, f3⟩ := hW m hm q
    have := Evolution.abs_iterPartial_le_of_cnormOn (by positivity) f3 [j] (by simp; omega) a ha
    rwa [Evolution.cnormOn_sub_le_aux_eq hH' f1 f2 [j] ha] at this
  have hfin : 4 * (CK * Lvbig * Λ * (t - s) * C) ≤ Cv * (t - s) * C := by
    rw [hCv]; have : 0 ≤ CK * Lvbig * Λ * (t - s) * C := by positivity
    nlinarith
  constructor
  · change ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (xcOf F Z t - nodeN F Z i.val t) -
      fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ' i.val).v t) (xcOf F Z t - nodeN F Z i.val t)‖ ≤
        Cv * (t - s) * C
    exact (hgrad i.val (by omega) _ hxcH).trans hfin
  · change ‖∑ m : Fin (i.val + 1),
        fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) -
      ∑ m : Fin (i.val + 1), fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ' m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)‖ ≤ Cv * (t - s) * C
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m : Fin (i.val + 1),
          ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
          (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) -
          fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ' m.val).v t)
            (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)‖
        ≤ ∑ _m : Fin (i.val + 1), 4 * (CK * Lvbig * Λ * (t - s) * C) := Finset.sum_le_sum fun m _ ↦
          hgrad m.val (by omega) _ (hndH _)
      _ = (i.val + 1) * (4 * (CK * Lvbig * Λ * (t - s) * C)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cv * (t - s) * C := by
          have hi1 : (i.val : ℝ) + 1 ≤ F.k + 2 := by
            have : (i.val : ℝ) + 1 ≤ F.k + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
            linarith
          have hp : 0 ≤ 4 * (CK * Lvbig * Λ * (t - s) * C) := by positivity
          calc ((i.val : ℝ) + 1) * (4 * (CK * Lvbig * Λ * (t - s) * C)) ≤
                ((F.k : ℝ) + 2) * (4 * (CK * Lvbig * Λ * (t - s) * C)) :=
                mul_le_mul_of_nonneg_right hi1 hp
            _ = Cv * (t - s) * C := by rw [hCv]; ring

/-- The layer components of a state are 1-Lipschitz. -/
private theorem tower_J_tlip_aux_lcomps (z z' : E F) (i : Fin (F.k + 1)) :
    ‖(z.2.2.2.2.2 i).1 - (z'.2.2.2.2.2 i).1‖ ≤ ‖z - z'‖ ∧
    ‖(z.2.2.2.2.2 i).2.1 - (z'.2.2.2.2.2 i).2.1‖ ≤ ‖z - z'‖ ∧
    ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ ≤ ‖z - z'‖ := by
  have hL : ‖z.2.2.2.2.2 i - z'.2.2.2.2.2 i‖ ≤ ‖z - z'‖ := by
    have h1 : ‖(z - z').2.2.2.2.2 i‖ ≤ ‖(z - z').2.2.2.2.2‖ := norm_le_pi_norm _ i
    exact h1.trans ((norm_snd_le _).trans
        ((norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _)))))
  exact ⟨(norm_fst_le _).trans hL, ((norm_fst_le _).trans (norm_snd_le _)).trans hL,
      ((norm_snd_le _).trans (norm_snd_le _)).trans hL⟩

/-- The diagonal conjugation map moves in time by at most `2 / r₀` times the node displacement. -/
private theorem tower_J_tlip_aux_conjT (Z : ℝ → E F) (n : ℕ) (s t : ℝ)
    (h0 : g.NodeOK (nodeN F Z n (F.tIn n))) :
    ‖conjDiag F Z n t - conjDiag F Z n s‖ ≤ 2 / g.r₀ * ‖nodeN F Z n t - nodeN F Z n s‖ := by
  obtain ⟨h0a, -⟩ := tower_layers_reg_aux_rad_bounds (g := g) h0
  have hr := g.r₀_pos
  have hpos : 0 < g.rad (nodeN F Z n (F.tIn n)) := by linarith
  unfold conjDiag
  rw [tower_layers_reg_aux_diag_sub]
  refine (tower_layers_reg_aux_smulRight_norm 1 _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, show ‖(e 1 : R2)‖ = 1 from by simp [e], mul_one]
  unfold conjFactor
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hd : |g.rad (nodeN F Z n t) - g.rad (nodeN F Z n s)| ≤ ‖nodeN F Z n t - nodeN F Z n s‖ := by
    have e1 : g.rad (nodeN F Z n t) - g.rad (nodeN F Z n s) =
        (nodeN F Z n t - nodeN F Z n s) 1 := by
      change g.r₀ + (nodeN F Z n t) 1 - (g.r₀ + (nodeN F Z n s) 1) = _
      rw [PiLp.sub_apply]; ring
    rw [e1]; exact abs_apply_le_norm _ 1
  have hn := norm_nonneg (nodeN F Z n t - nodeN F Z n s)
  have h1 : 1 ≤ 2 / g.r₀ * g.rad (nodeN F Z n (F.tIn n)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
  nlinarith

/-- The kinematic modulus of a layer between two times is at most a constant times the state
difference. -/
private theorem tower_J_tlip_aux_kinT {R γ c : ℝ} {r₀ : Fin (F.k + 1) → ℝ} (Z : ℝ → E F)
    (i : Fin (F.k + 1)) (s t : ℝ)
    (hs : Z s ∈ Region F R γ c r₀) (ht : Z t ∈ Region F R γ c r₀)
    (hns : g.NodeOK (nodeN F Z (i.val + 1) s))
    (hn0 : g.NodeOK (nodeN F Z (i.val + 1) (F.tIn (i.val + 1))))
    (hR : 0 ≤ R) :
    kinTmod (kinOf F Z i) s t ≤ (1 + γL F r₀ i + 3 * R * (2 / g.r₀ * R + 3)) * ‖Z t - Z s‖ := by
  obtain ⟨hX, hY, hYR⟩ := tower_J_tlip_aux_lcomps F (Z t) (Z s) i
  have hRs := hs.2.2.2.2.2 i
  have hRt := ht.2.2.2.2.2 i
  have hYtu : IsUnit ((Z t).2.2.2.2.2 i).2.1 := hRt.2.1
  have hYRsu : IsUnit ((Z s).2.2.2.2.2 i).2.2 := hRs.2.2.2.2.1
  have hYinv : ‖Ring.inverse ((Z t).2.2.2.2.2 i).2.1‖ ≤ γL F r₀ i := hRt.2.2.2.2.2.2.2.2.2.2
  have hYRt : ‖((Z t).2.2.2.2.2 i).2.2‖ ≤ R := hRt.2.2.2.2.2.1
  have hYRsinv : ‖Ring.inverse ((Z s).2.2.2.2.2 i).2.2‖ ≤ R := hRs.2.2.2.2.2.2.1
  have hγL : 0 ≤ γL F r₀ i := (norm_nonneg _).trans hYinv
  obtain ⟨-, -, hDb, hDib⟩ :=
    tower_layers_reg_aux_conj F Z (i.val + 1) {s} (continuousOn_singleton _ _) (fun u hu ↦ by
    rw [Set.mem_singleton_iff.1 hu]; exact hns) hn0
  have hDs : ‖conjDiag F Z (i.val + 1) s‖ ≤ 3 := hDb s (Set.mem_singleton s)
  have hDis : ‖conjDiagInv F Z (i.val + 1) s‖ ≤ 3 := hDib s (Set.mem_singleton s)
  have hcf : conjFactor F Z (i.val + 1) s ≠ 0 := by
    unfold conjFactor
    have h1 := (tower_layers_reg_aux_rad_bounds (g := g) hns).1
    have h2 := (tower_layers_reg_aux_rad_bounds (g := g) hn0).1
    exact div_ne_zero (by linarith [g.r₀_pos]) (by linarith [g.r₀_pos])
  have hnode : ‖nodeN F Z (i.val + 1) t - nodeN F Z (i.val + 1) s‖ ≤ ‖Z t - Z s‖ := by
    unfold nodeN
    split <;> exact (tower_layers_lip_aux_comps F (Z t) (Z s)).2.2.2.2 _
  have hcD := tower_J_tlip_aux_conjT F Z (i.val + 1) s t hn0
  have hZ0 := norm_nonneg (Z t - Z s)
  have e1 : (kinOf F Z i).Xt t - (kinOf F Z i).Xt s = ((Z t).2.2.2.2.2 i).1 -
      ((Z s).2.2.2.2.2 i).1 := rfl
  have e2 : (kinOf F Z i).Phi s t - ContinuousLinearMap.id ℝ R2 =
      (((Z s).2.2.2.2.2 i).2.1 - ((Z t).2.2.2.2.2 i).2.1).comp
        (Ring.inverse ((Z t).2.2.2.2.2 i).2.1) := by
    change (((Z s).2.2.2.2.2 i).2.1).comp (Ring.inverse ((Z t).2.2.2.2.2 i).2.1) -
        ContinuousLinearMap.id ℝ R2 = _
    rw [ContinuousLinearMap.sub_comp, sub_right_inj, ← ContinuousLinearMap.one_def,
        ← ContinuousLinearMap.mul_def,
      Ring.mul_inverse_cancel _ hYtu]
  have hPhi : ‖(kinOf F Z i).Phi s t - ContinuousLinearMap.id ℝ R2‖ ≤ γL F r₀ i * ‖Z t - Z s‖ := by
    rw [e2]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_sub_rev, mul_comm]
    exact mul_le_mul hYinv hY (norm_nonneg _) hγL
  have e3 : (kinOf F Z i).Rhat t s - ContinuousLinearMap.id ℝ R2 =
      (conjDiag F Z (i.val + 1) t).comp
        ((((Z t).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
          (conjDiagInv F Z (i.val + 1) s)) -
      (conjDiag F Z (i.val + 1) s).comp
        ((((Z s).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
          (conjDiagInv F Z (i.val + 1) s)) := by
    change (conjDiag F Z (i.val + 1) t).comp
        ((((Z t).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
          (conjDiagInv F Z (i.val + 1) s)) -
      ContinuousLinearMap.id ℝ R2 = _
    congr 1
    rw [← ContinuousLinearMap.mul_def (((Z s).2.2.2.2.2 i).2.2), Ring.mul_inverse_cancel _ hYRsu,
        ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp, (tower_layers_reg_aux_conjId F Z (i.val + 1) s hcf).1]
  have hRhat : ‖(kinOf F Z i).Rhat t s - ContinuousLinearMap.id ℝ R2‖ ≤
      3 * R * (2 / g.r₀ * R + 3) * ‖Z t - Z s‖ := by
    rw [e3]
    refine (tower_layers_lip_aux_comp_diff _ _ _ _).trans ?_
    have hP : ‖(((Z t).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
        (conjDiagInv F Z (i.val + 1) s)‖ ≤ R * R * 3 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hYRt hYRsinv (norm_nonneg _) hR)) hDis (norm_nonneg _) (by positivity))
    have hQ : ‖(((Z t).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
        (conjDiagInv F Z (i.val + 1) s) -
        (((Z s).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
          (conjDiagInv F Z (i.val + 1) s)‖ ≤ ‖Z t - Z s‖ * R * 3 := by
      rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.sub_comp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hYR hYRsinv (norm_nonneg _) hZ0)) hDis (norm_nonneg _) (by positivity))
    calc ‖conjDiag F Z (i.val + 1) t - conjDiag F Z (i.val + 1) s‖ *
          ‖(((Z t).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
            (conjDiagInv F Z (i.val + 1) s)‖ +
        ‖conjDiag F Z (i.val + 1) s‖ *
          ‖(((Z t).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
            (conjDiagInv F Z (i.val + 1) s) -
            (((Z s).2.2.2.2.2 i).2.2.comp (Ring.inverse ((Z s).2.2.2.2.2 i).2.2)).comp
              (conjDiagInv F Z (i.val + 1) s)‖
        ≤ (2 / g.r₀ * ‖Z t - Z s‖) * (R * R * 3) + 3 * (‖Z t - Z s‖ * R * 3) :=
          add_le_add
            (mul_le_mul
              (hcD.trans (mul_le_mul_of_nonneg_left hnode (div_nonneg (by norm_num) g.r₀_pos.le)))
              hP (norm_nonneg _)
              (mul_nonneg (div_nonneg (by norm_num) g.r₀_pos.le) hZ0))
            (mul_le_mul hDs hQ (norm_nonneg _) (by norm_num))
      _ = 3 * R * (2 / g.r₀ * R + 3) * ‖Z t - Z s‖ := by ring
  unfold kinTmod
  rw [e1]
  have : (1 + γL F r₀ i + 3 * R * (2 / g.r₀ * R + 3)) * ‖Z t - Z s‖ =
      ‖Z t - Z s‖ + γL F r₀ i * ‖Z t - Z s‖ + 3 * R * (2 / g.r₀ * R + 3) * ‖Z t - Z s‖ := by ring
  rw [this]
  exact add_le_add (add_le_add hX hPhi) hRhat

set_option maxHeartbeats 400000 in
-- 209160 heartbeats: 5 `nlinarith`, 13 `omega`, 12 `positivity`; 208-line proof, 13-line statement
/-- The site and node gradients are Lipschitz in time along an admissible path:
`ΛJ (|t - s| + |Z t - Z s|)`. -/
theorem tower_J_tlip (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) :
    ∃ ΛJ : ℝ, 0 ≤ ΛJ ∧ ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z → ContinuousOn υ (Icc 0 T') →
      (∀ s ∈ Icc 0 t₀, υ s = υh s) →
      (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) →
      ∀ i : Fin (F.k + 1), ∀ s ∈ Icc t₀ T', ∀ t ∈ Icc t₀ T',
        ‖siteGrads F Kop Pr κc ops Z υ t i - siteGrads F Kop Pr κc ops Z υ s i‖ ≤
          ΛJ * (|t - s| + ‖Z t - Z s‖) ∧
        ‖nodeGrads F Kop Pr κc ops Z υ t i - nodeGrads F Kop Pr κc ops Z υ s i‖ ≤
          ΛJ * (|t - s| + ‖Z t - Z s‖) := by
  set Mx : ℕ := 1 + ∑ m ∈ Finset.range (F.k + 2), (F.P m).M
  have hMx : ∀ m, m ≤ F.k + 1 → (F.P m).M ≤ Mx := by
    intro m hm
    have : (F.P m).M ≤ ∑ m ∈ Finset.range (F.k + 2), (F.P m).M :=
      Finset.single_le_sum (f := fun m ↦ (F.P m).M) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  have hMx1 : 1 ≤ Mx := by omega
  have hMx' : ∀ m, m ≤ F.k + 1 → (F.P m).M + 1 ≤ Mx + 1 := fun m hm ↦ Nat.succ_le_succ (hMx m hm)
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hH' : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hHc : Convex ℝ g.halfPlane := tower_layers_lip_aux_Hconv g
  obtain ⟨Cr, hCr0, hCr⟩ :=
    tower_layers_reg_aux_main F Kop Pr κc ops hK T R γ c r₀ hF Mυ (Mx + 1) hMx' (F.k + 2)
  have hCt : ∀ i : Fin (F.k + 1), ∃ Ct : ℝ, 0 ≤ Ct ∧ _ :=
    fun i ↦ ops.tlip (F.P (i.val + 1)) (F.Nof i.val) T Cr (γL F r₀ i ^ 2) c (r₀ i) Mx
  choose Ct hCt0 hCt using hCt
  obtain ⟨CK, hCK0, hCK⟩ := tower_layers_lip_aux_Kdiff Kop hK Mx (g := g)
  obtain ⟨Lb, hLb0, hLb⟩ := tower_layers_lip_aux_baseLipR F (Pr := Pr) (g := g) R Mx
  set Ctbig : ℝ := ∑ i : Fin (F.k + 1), Ct i
  have hCtbig0 : 0 ≤ Ctbig := Finset.sum_nonneg fun i _ ↦ hCt0 i
  have hCtle : ∀ i, Ct i ≤ Ctbig :=
    fun i ↦ Finset.single_le_sum (f := fun i ↦ Ct i) (fun i _ ↦ hCt0 i) (Finset.mem_univ i)
  set γmax : ℝ := ∑ i : Fin (F.k + 1), γL F r₀ i
  have hγmax0 : 0 ≤ γmax := Finset.sum_nonneg fun i _ ↦ by unfold γL; positivity
  have hγle : ∀ i, γL F r₀ i ≤ γmax :=
    fun i ↦ Finset.single_le_sum (f := fun i ↦ γL F r₀ i) (fun i _ ↦ by
      unfold γL; positivity) (Finset.mem_univ i)
  have hR0 : 0 ≤ R := hF.R_nonneg
  set Ck : ℝ := 1 + γmax + 3 * R * (2 / g.r₀ * R + 3) with hCk
  have hr₀ := g.r₀_pos
  have hCk0 : 0 ≤ Ck := by rw [hCk]; positivity
  set A : ℝ := Lb + CK * (Ctbig * (1 + Ck) + 2 * Cr) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  set ΛJ : ℝ := 4 * (A + 2 * Cr) * ((F.k : ℝ) + 2) with hΛJ
  refine ⟨ΛJ, by positivity,
      fun t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb i s hs t ht ↦ ?_⟩
  have hs0 : 0 ≤ s := h0.trans hs.1
  have ht0 : 0 ≤ t := h0.trans ht.1
  have facts := fun m (hm : m ≤ F.k + 1) ↦
      hCr t₀ T' h Z υh υ h0 h1 h2 hh hhR hH hadm hυc hυh hυb m (by omega) hm
  obtain ⟨hreg, hok⟩ := tower_layers_reg_aux_path F hhR hadm
  have hsT : s ∈ Icc 0 T' := ⟨hs0, hs.2⟩
  have htT : t ∈ Icc 0 T' := ⟨ht0, ht.2⟩
  set dZ : ℝ := |t - s| + ‖Z t - Z s‖ with hdZ
  have hdZ0 : 0 ≤ dZ := by positivity
  have hZle : ‖Z t - Z s‖ ≤ dZ := by rw [hdZ]; linarith [abs_nonneg (t - s)]
  have hnodes : ∀ m, ‖nodeN F Z m t - nodeN F Z m s‖ ≤ dZ := fun m ↦ by
    refine le_trans ?_ hZle
    unfold nodeN
    split <;> exact (tower_layers_lip_aux_comps F (Z t) (Z s)).2.2.2.2 _
  have hxc : ‖xcOf F Z t - xcOf F Z s‖ ≤ dZ :=
    ((tower_layers_lip_aux_comps F (Z t) (Z s)).2.2.2.1).trans hZle
  have hptH : ∀ (x : R2), g.NodeOK x → x ∈ g.halfPlane := fun x hx ↦ smoothFam_Kop_aux_half g (by
    have h1 : ‖x‖ ≤ g.R₀ / 2 := hx
    have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + x 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hW : ∀ m, m ≤ F.k + 1 → ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q)
        g.halfPlane ∧
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v s (y - nodeN F Z m s) q)
        g.halfPlane ∧
      Analysis.cnormOn g.halfPlane Mx (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q -
        (fieldOf F Kop Pr κc ops Z υ m).v s (y - nodeN F Z m s) q) ≤ ENNReal.ofReal (A * dZ) ∧
      Analysis.cnormOn g.halfPlane (Mx + 1) (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v s (y - nodeN F Z m s) q) ≤ ENNReal.ofReal Cr := by
    intro m hm q
    have htm : t ∈ Icc (F.tIn m) T' := ⟨(hH.tIn_le m hm).trans ht.1, ht.2⟩
    have hsm : s ∈ Icc (F.tIn m) T' := ⟨(hH.tIn_le m hm).trans hs.1, hs.2⟩
    obtain ⟨⟨-, hO, f3, f4⟩, hRD⟩ := facts m hm
    refine ⟨(f3 q).smooth t htm, (f3 q).smooth s hsm, ?_, (f4 s hsm).2.2 q⟩
    rcases m with _ | j
    · rw [tower_layers_reg_aux_fieldOf_zero]
      have hb := hLb Z (fun _ ↦ Z s) t (hreg t htT).1 (hreg t htT).2.1
          (hreg t htT).2.2.1 (hok t htT).1
        (hreg s hsT).1 (hreg s hsT).2.1 (hreg s hsT).2.2.1 (hok s hsT).1
      have e : (fun y ↦ (baseLF F Pr Z).v t (y - nodeN F Z 0 t) q -
          (baseLF F Pr Z).v s (y - nodeN F Z 0 s) q) =
          fun y ↦ (baseLF F Pr Z).v t (y - nodeOf F Z ⟨0, by omega⟩ t) q -
            (baseLF F Pr (fun _ ↦ Z s)).v t (y - nodeOf F (fun _ ↦ Z s) ⟨0, by omega⟩ t) q := by
        rfl
      rw [e]
      refine ((Analysis.cnormOn_mono_set (Set.subset_univ _) Mx _).trans ?_)
      rw [Analysis.cnormOn_univ]
      refine (hb.2.2 q).trans (ENNReal.ofReal_le_ofReal ?_)
      have : Lb * ‖Z t - Z s‖ ≤ Lb * dZ := mul_le_mul_of_nonneg_left hZle hLb0
      refine this.trans ?_
      rw [hA]; nlinarith [mul_nonneg hCK0
          (add_nonneg (mul_nonneg hCtbig0 (add_nonneg zero_le_one hCk0))
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCr0))]
    · have hj : j < F.k + 1 := by omega
      have hRZ := hRD ⟨j, hj⟩ rfl
      rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ j hj] at hO f4 ⊢
      obtain ⟨-, -, hsupp⟩ := ops.pkg (F.P (j + 1)) (bg F Kop Pr κc ops Z υ (j + 1))
          (kinOf F Z ⟨j, hj⟩) (F.Nof j) T' Cr
        (γL F r₀ ⟨j, hj⟩ ^ 2) c (r₀ ⟨j, hj⟩) hRZ
      have hrad : γL F r₀ ⟨j, hj⟩ ^ 2 * (F.P (j + 1)).ell ≤ g.R₀ / 2 := by
        have hℓ : 0 < (F.P (j + 1)).ell := (F.P (j + 1)).ell_pos
        have hr := hF.radii ⟨j, hj⟩
        unfold γL
        rw [Real.sq_sqrt (by positivity)]
        have : r₀ ⟨j, hj⟩ / (2 * (F.P ((⟨j, hj⟩ : Fin (F.k + 1)).val + 1)).ell) *
            (F.P (j + 1)).ell = r₀ ⟨j, hj⟩ / 2 := by
          cas
        rw [this]; linarith [hF.r₀_le ⟨j, hj⟩]
      have hsub : Metric.closedBall (0 : R2) (γL F r₀ ⟨j, hj⟩ ^ 2 * (F.P (j + 1)).ell) ∪
          Metric.closedBall (0 : R2) (g.R₀ / 2) ⊆
          Metric.closedBall (0 : R2) (g.R₀ / 2) :=
            Set.union_subset (Metric.closedBall_subset_closedBall hrad) subset_rfl
      have hTj : T' - (bg F Kop Pr κc ops Z υ (j + 1)).toBackground.tIn ≤ T := by
        change T' - F.tIn (j + 1) ≤ T; linarith [htIn0 (j + 1) (by omega)]
      have hd :=
        (hCt ⟨j, hj⟩ (bg F Kop Pr κc ops Z υ (j + 1)) (kinOf F Z ⟨j, hj⟩) T' hTj hRZ s hsm t htm).2
      have hkin : kinTmod (kinOf F Z ⟨j, hj⟩) s t ≤ Ck * dZ := by
        have hk := tower_J_tlip_aux_kinT F Z ⟨j, hj⟩ s t (hreg s hsT) (hreg t htT) ((hok s hsT).2 _)
          ((hok (F.tIn (j + 1)) ⟨htIn0 _ (by omega), (hH.tIn_le _ (by omega)).trans h1⟩).2 _) hR0
        refine hk.trans ?_
        have hc1 : 1 + γL F r₀ ⟨j, hj⟩ + 3 * R * (2 / g.r₀ * R + 3) ≤ Ck := by
          rw [hCk]; linarith [hγle ⟨j, hj⟩]
        have hc0 : 0 ≤ 1 + γL F r₀ ⟨j, hj⟩ + 3 * R * (2 / g.r₀ * R + 3) := by
          have := hγle ⟨j, hj⟩; unfold γL at *; positivity
        calc (1 + γL F r₀ ⟨j, hj⟩ + 3 * R * (2 / g.r₀ * R + 3)) * ‖Z t - Z s‖ ≤
              (1 + γL F r₀ ⟨j, hj⟩ + 3 * R * (2 / g.r₀ * R + 3)) * dZ :=
              mul_le_mul_of_nonneg_left hZle hc0
          _ ≤ Ck * dZ := mul_le_mul_of_nonneg_right hc1 hdZ0
      have hd' : Analysis.cnorm Mx (fun y ↦
          ops.om (F.P (j + 1)) (bg F Kop Pr κc ops Z υ (j + 1)) (kinOf F Z ⟨j, hj⟩) (F.Nof j) t y -
          ops.om (F.P (j + 1)) (bg F Kop Pr κc ops Z υ (j + 1)) (kinOf F Z ⟨j, hj⟩) (F.Nof j) s y) ≤
            ENNReal.ofReal (Ctbig * (1 + Ck) * dZ) := by
        refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
        calc Ct ⟨j, hj⟩ * (|t - s| + kinTmod (kinOf F Z ⟨j, hj⟩) s t) ≤
              Ct ⟨j, hj⟩ * (dZ + Ck * dZ) := by
              refine mul_le_mul_of_nonneg_left
                  (add_le_add (by rw [hdZ]; linarith [norm_nonneg (Z t - Z s)]) hkin) (hCt0 _)
          _ ≤ Ctbig * (1 + Ck) * dZ := by have := hCtle ⟨j, hj⟩; nlinarith [mul_nonneg hCk0 hdZ0]
      have hK := hCK _ _ (nodeN F Z (j + 1) t) (nodeN F Z (j + 1) s) (Ctbig * (1 + Ck) * dZ) Cr
          (by positivity) hCr0
        (contDiffOn_univ.1 (hO.smooth t htm)) (contDiffOn_univ.1 (hO.smooth s hsm))
          ((hok t htT).2 _) ((hok s hsT).2 _)
        ((hsupp t htm).2.trans hsub) ((hsupp s hsm).2.trans hsub) hd' (f4 s hsm).2.1 q
      refine hK.trans (ENNReal.ofReal_le_ofReal ?_)
      calc CK * (Ctbig * (1 + Ck) * dZ + 2 * Cr * ‖nodeN F Z (j + 1) t - nodeN F Z (j + 1) s‖)
          ≤ CK * (Ctbig * (1 + Ck) * dZ + 2 * Cr * dZ) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnodes (j + 1)) (by positivity))) hCK0
        _ ≤ A * dZ := by rw [hA]; nlinarith [mul_nonneg hLb0 hdZ0]
  have hxcH : ∀ τ ∈ Icc 0 T', xcOf F Z τ ∈ g.halfPlane := fun τ hτ ↦ hptH _ (hok τ hτ).1
  have hndH : ∀ τ ∈ Icc 0 T', ∀ m, nodeN F Z m τ ∈ g.halfPlane :=
    fun τ hτ m ↦ hptH _ ((hok τ hτ).2 m)
  have hgrad : ∀ m, m ≤ F.k + 1 → ∀ (a b : R2), a ∈ g.halfPlane → b ∈ g.halfPlane → ‖a - b‖ ≤ dZ →
      ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m).v t) (a - nodeN F Z m t) -
        fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m).v s) (b - nodeN F Z m s)‖ ≤
        4 * ((A + 2 * Cr) * dZ) := by
    intro m hm a b ha hb hab
    have eZ : ∀ τ (p : R2), fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m).v τ) (p - nodeN F Z m τ) =
        fderiv ℝ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v τ (y - nodeN F Z m τ)) p := by
      intro τ p
      rw [show (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v τ (y - nodeN F Z m τ)) = fun y ↦
          (fieldOf F Kop Pr κc ops Z υ m).v τ (y + -nodeN F Z m τ)
        from by simp only [sub_eq_add_neg], fderiv_comp_add_right, ← sub_eq_add_neg]
    rw [eZ t a, eZ s b]
    refine tower_layers_lip_aux_fderivDiffPt hH' (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t))
      (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v s (y - nodeN F Z m s)) (fun q ↦ (hW m hm q).1)
        (fun q ↦ (hW m hm q).2.1) ha hb _
      fun q j ↦ ?_
    obtain ⟨f1, f2, f3, f4⟩ := hW m hm q
    have h := tower_layers_lip_aux_ptViaW hH' hHc f1 f2 (mul_nonneg hA0 hdZ0) hCr0 f3 f4 [j]
        (by simp; omega) ha hb
    refine h.trans ?_
    nlinarith [mul_nonneg hCr0 (norm_nonneg (a - b))]
  have hfin : 4 * ((A + 2 * Cr) * dZ) ≤ ΛJ * dZ := by
    rw [hΛJ]; have : 0 ≤ (A + 2 * Cr) * dZ := by positivity
    nlinarith
  constructor
  · change ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v t) (xcOf F Z t - nodeN F Z i.val t) -
      fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ i.val).v s) (xcOf F Z s - nodeN F Z i.val s)‖ ≤
        ΛJ * (|t - s| + ‖Z t - Z s‖)
    exact (hgrad i.val (by omega) _ _ (hxcH t htT) (hxcH s hsT) hxc).trans hfin
  · change ‖∑ m : Fin (i.val + 1),
        fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) -
      ∑ m : Fin (i.val + 1), fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v s)
        (nodeN F Z (i.val + 1) s - nodeN F Z m.val s)‖ ≤ ΛJ * (|t - s| + ‖Z t - Z s‖)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m : Fin (i.val + 1),
          ‖fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
          (nodeN F Z (i.val + 1) t - nodeN F Z m.val t) -
          fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v s)
            (nodeN F Z (i.val + 1) s - nodeN F Z m.val s)‖
        ≤ ∑ _m : Fin (i.val + 1), 4 * ((A + 2 * Cr) * dZ) :=
          Finset.sum_le_sum fun m _ ↦
            hgrad m.val (by omega) _ _ (hndH t htT _) (hndH s hsT _) (hnodes _)
      _ = (i.val + 1) * (4 * ((A + 2 * Cr) * dZ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ΛJ * dZ := by
          have hi1 : (i.val : ℝ) + 1 ≤ F.k + 2 := by
            have : (i.val : ℝ) + 1 ≤ F.k + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
            linarith
          have hp : 0 ≤ 4 * ((A + 2 * Cr) * dZ) := by positivity
          calc ((i.val : ℝ) + 1) * (4 * ((A + 2 * Cr) * dZ)) ≤
                ((F.k : ℝ) + 2) * (4 * ((A + 2 * Cr) * dZ)) :=
                mul_le_mul_of_nonneg_right hi1 hp
            _ = ΛJ * dZ := by rw [hΛJ]; ring

end Evolution
end Ring
end EulerBlowup
