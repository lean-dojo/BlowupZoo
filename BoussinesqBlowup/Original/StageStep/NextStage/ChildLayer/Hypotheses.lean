/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.CurlInversion.Basic
import BoussinesqBlowup.Original.Evolution.TowerTimeSmooth

public import BoussinesqBlowup.Original.StageStep.NextStage.DriveWindow
import BoussinesqBlowup.Original.StageStep.NextStage.LeverBudget
import CAS.CEGA
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.WellFormed

/-!
# The well formed base and the stage hypotheses of a layer

The base background is well formed when the stirrer is smooth (`wf_base`). A built layer of a run
has the burn in facts (`chain_pde_layer_burnin`), its deformation bound `γ⋆` is at most
`log N^(8 / β + 4)` (`chain_pde_layer_gammaStar`), and the gauge hypothesis passes to another
background with the same flat value (`chain_pde_layer_gauge`). A layer with a matching recipe, a
well formed background and Taylor bounds on its background jets satisfies the hypotheses `S4Hyp` of
section 4 (`chain_pde_layer_s4hyp`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- Curl and divergence are homogeneous. -/
private theorem wf_base_aux_curl_div_smul (c : ℝ) (f : R2 → R2) (hf : Differentiable ℝ f) (x : R2) :
    curl2 (fun y ↦ c • f y) x = c * curl2 f x ∧ div2 (fun y ↦ c • f y) x = c * div2 f x := by
  have hfi : ∀ i : Fin 2, Differentiable ℝ (fun y ↦ (f y) i) := fun i y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hf y)
  have hpd : ∀ i j : Fin 2, pd j (fun y ↦ (c • f y) i) x = c * pd j (fun y ↦ (f y) i) x := by
    intro i j
    change fderiv ℝ (fun y ↦ (c • f y) i) x (e j) = _
    rw [show (fun y ↦ (c • f y) i) = c • fun y ↦ (f y) i from by funext y; simp [smul_eq_mul],
      fderiv_const_smul (hfi i x) c]
    rfl
  unfold curl2 div2
  rw [hpd 1 0, hpd 0 1, hpd 0 0, hpd 1 1]
  constructor <;> ring

/-- The perpendicular gradient of an even function is odd. -/
theorem wf_base_aux_perpGrad_odd (g : R2 → ℝ) (hg : ∀ x, g (-x) = g x) (x : R2) :
    perpGrad g (-x) = -perpGrad g x := by
  have key : ∀ i : Fin 2, pd i g (-x) = -pd i g x := by
    intro i
    have h1 := CurlInversion.pd_comp_neg g i x
    have h2 : (fun y ↦ g (-y)) = g := funext hg
    rw [h2] at h1
    have : pd i g (- -x) = pd i g x := by rw [neg_neg]
    linarith
  unfold perpGrad; rw [key 0, key 1]; simp [neg_smul]; abel

/-- The perpendicular gradient of a smooth `g` has curl `Δg` and divergence `0`. -/
private theorem wf_base_aux_curl_div_perpGrad (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (x : R2) :
    curl2 (perpGrad g) x = Layer.lap g x ∧ div2 (perpGrad g) x = 0 := by
  have hpg0 : (fun y ↦ perpGrad g y 0) = fun y ↦ -(pd 1 g y) := by funext y; simp [perpGrad, e]
  have hpg1 : (fun y ↦ perpGrad g y 1) = pd 0 g := by funext y; simp [perpGrad, e]
  have hneg : ∀ i : Fin 2, pd i (fun y ↦ -(pd 1 g y)) x = -pd i (pd 1 g) x := by
    intro i
    unfold pd
    rw [show (fun y ↦ -(fderiv ℝ g y) (e 1)) = -(fun y ↦ fderiv ℝ g y (e 1)) from rfl, fderiv_neg]
    rfl
  constructor
  · unfold curl2 Layer.lap; rw [hpg1, hpg0, hneg 1]; ring
  · unfold div2; rw [hpg0, hpg1, hneg 0, lerayQ_ker_auxPdComm g hg 0 1 x]; ring

/-- The background of layer 1 is well formed when the stirrer is smooth up to `τ`. -/
theorem wf_base {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (hB : T'.BaseOK) (τ : ℝ) (hτ : 0 < τ)
    (hψ : ContDiffOn ℝ ∞ T'.ψ (Icc 0 τ)) (hψτ : DifferentiableAt ℝ T'.ψ τ) :
      (T'.bg 1 τ).WellFormed := by
  have hI : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  have ht0 : T'.t 0 = 0 := hB.t_zero
  have hκA : 0 < κ * T'.base.A0 := by rw [hB.normalisation]; norm_num
  have hσ : 0 < Real.sqrt (κ * T'.base.A0) := Real.sqrt_pos.mpr hκA
  have hg : ContDiffOn ℝ ∞ (derivWithin T'.ψ (Icc 0 τ)) (Icc 0 τ) :=
    ((contDiffOn_infty_iff_derivWithin hI).mp hψ).2
  have hwin : ∀ s ∈ Icc 0 τ, s ≤ T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0) →
      T'.ψ s = 0 :=
    fun s hs hsw ↦ hB.free_window s ⟨hs.1, hsw⟩
  have hw : 0 < T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0) :=
    div_pos T'.base.firstFreeLength_pos hσ
  have hdw0 : derivWithin T'.ψ (Icc 0 τ) 0 = 0 := by
    have hev : T'.ψ =ᶠ[𝓝[Icc (0 : ℝ) τ] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      have hmem : Icc (0 : ℝ) τ ∩ Iio (T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0)) ∈
          𝓝[Icc (0 : ℝ) τ] (0 : ℝ) :=
        inter_mem_nhdsWithin _ (Iio_mem_nhds hw)
      filter_upwards [hmem] with s hs
      exact hwin s hs.1 (le_of_lt hs.2)
    rw [hev.derivWithin_eq (by simp [hwin 0 ⟨le_rfl, hτ.le⟩ hw.le])]
    exact congrFun (derivWithin_const (Icc (0 : ℝ) τ) (0 : ℝ)) 0
  have hd0 : deriv T'.ψ 0 = 0 := by
    by_cases h : DifferentiableAt ℝ T'.ψ 0
    · rw [← h.derivWithin (hI 0 ⟨le_rfl, hτ.le⟩)]; exact hdw0
    · exact deriv_zero_of_not_differentiableAt h
  have hder_eq : ∀ t ∈ Icc 0 τ, deriv T'.ψ t = derivWithin T'.ψ (Icc 0 τ) t := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hd0, hdw0]
    rcases ht.2.lt_or_eq with h1 | h1
    · exact (derivWithin_of_mem_nhds (Icc_mem_nhds h0 h1)).symm
    · rw [h1]; exact (hψτ.derivWithin (hI τ ⟨hτ.le, le_rfl⟩)).symm
  have hdψ : ContDiffOn ℝ ∞ (fun t ↦ deriv T'.ψ t) (Icc 0 τ) := hg.congr hder_eq
  have hsinψ : ContinuousOn (fun s ↦ Real.sin (T'.ψ s)) (Icc 0 τ) :=
    Real.continuous_sin.comp_continuousOn hψ.continuousOn
  have hOm0der : ∀ t ∈ Icc 0 τ, HasDerivWithinAt T'.Om0 (κ * T'.base.A0 * Real.sin (T'.ψ t))
      (Icc 0 τ) t := by
    intro t ht
    have : Fact (t ∈ Set.Icc (0 : ℝ) τ) := ⟨ht⟩
    have hint : IntervalIntegrable (fun s ↦ Real.sin (T'.ψ s)) volume 0 t :=
      (hsinψ.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ Real.sin (T'.ψ s)) (𝓝[Icc 0 τ] t) volume :=
      hsinψ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have h := intervalIntegral.integral_hasDerivWithinAt_right hint (s := Icc 0 τ)
        (t := Icc 0 τ) hmeas (hsinψ t ht)
    unfold TowerData.Om0
    exact h.const_mul _
  have hOm0 : ContDiffOn ℝ ∞ T'.Om0 (Icc 0 τ) := by
    rw [contDiffOn_infty_iff_derivWithin hI]
    refine ⟨fun t ht ↦ (hOm0der t ht).differentiableWithinAt, ?_⟩
    have : ContDiffOn ℝ ∞ (fun t ↦ κ * T'.base.A0 * Real.sin (T'.ψ t)) (Icc 0 τ) :=
      contDiffOn_const.mul hψ.sin
    exact this.congr fun t ht ↦ (hOm0der t ht).derivWithin (hI t ht)
  have hfθ := Evolution.Tower.tower_timeSmooth_aux_baseFamN Pr (n := ⊤) T'.base.N0
      (fun _ ↦ T'.base.Theta0) contDiff_const
    Real.sin Real.contDiff_sin
  have hfψ := Evolution.Tower.tower_timeSmooth_aux_baseFamN Pr (n := ⊤) T'.base.N0 (fun p ↦
      -(p.2 / T'.base.N0 ^ 2))
    (by fun_prop) Real.cos Real.contDiff_cos
  let πZ : ℝ → ℝ × ℝ := fun s ↦ (T'.ψ s, T'.Om0 s)
  have hπc : ContDiffOn ℝ ∞ πZ (Icc 0 τ) := hψ.prodMk hOm0
  have hxi0 : ∀ s, T'.xi 0 s = T'.base.N0 • frameE2 (T'.ψ s) := by
    intro s; unfold TowerData.xi TowerData.N TowerData.xiN; simp
  have hθfam : Evolution.SmoothFamN ⊤ (Icc 0 τ) univ (fun s x ↦ T'.θL 0 s x) := by
    have h := hfθ.comp_param πZ (by exact_mod_cast hπc) (mapsTo_univ _ _)
    refine ⟨fun s hs ↦ ?_, fun w ↦ ?_⟩
    · refine (h.smooth s hs).congr fun x _ ↦ ?_
      change T'.θL 0 s x = T'.base.Theta0 * Real.sin (inner ℝ (T'.base.N0 • frameE2 (T'.ψ s)) x) *
          Pr.χ0 (rot (-(T'.ψ s)) x)
      rw [← hxi0]; exact hB.theta0 s hs.1 x
    · refine (h.joint w).congr fun q hq ↦ ?_
      have hq1 : q.1 ∈ Icc 0 τ := (mem_prod.mp hq).1
      change iteratedPartialDeriv w (T'.θL 0 q.1) q.2 =
          iteratedPartialDeriv w (fun x ↦ T'.base.Theta0 *
        Real.sin (inner ℝ (T'.base.N0 • frameE2 (πZ q.1).1) x) * Pr.χ0 (rot (-(πZ q.1).1) x)) q.2
      have hf : T'.θL 0 q.1 = fun x ↦ T'.base.Theta0 *
          Real.sin (inner ℝ (T'.base.N0 • frameE2 (πZ q.1).1) x) * Pr.χ0 (rot (-(πZ q.1).1) x) := by
        funext x; rw [← hxi0]; exact hB.theta0 q.1 hq1.1 x
      rw [hf]
  have hΨfam : Evolution.SmoothFamN ⊤ (Icc 0 τ) univ (fun s x ↦ T'.basePsi s x) := by
    have h := hfψ.comp_param πZ (by exact_mod_cast hπc) (mapsTo_univ _ _)
    refine ⟨fun s hs ↦ ?_, fun w ↦ ?_⟩
    · refine (h.smooth s hs).congr fun x _ ↦ ?_
      show T'.basePsi s x = -((πZ s).2 / T'.base.N0 ^ 2) *
          Real.cos (inner ℝ (T'.base.N0 • frameE2 (πZ s).1) x) *
        Pr.χ0 (rot (-(πZ s).1) x)
      rw [← hxi0]; rfl
    · refine (h.joint w).congr fun q _ ↦ ?_
      change iteratedPartialDeriv w (T'.basePsi q.1) q.2 =
          iteratedPartialDeriv w (fun x ↦ -((πZ q.1).2 / T'.base.N0 ^ 2) *
        Real.cos (inner ℝ (T'.base.N0 • frameE2 (πZ q.1).1) x) * Pr.χ0 (rot (-(πZ q.1).1) x)) q.2
      have hf : T'.basePsi q.1 = fun x ↦ -((πZ q.1).2 / T'.base.N0 ^ 2) *
          Real.cos (inner ℝ (T'.base.N0 • frameE2 (πZ q.1).1) x) * Pr.χ0 (rot (-(πZ q.1).1) x) := by
        rfl
      rw [hf]
  have hΨx : ∀ s ∈ Icc 0 τ, ContDiff ℝ ∞ (T'.basePsi s) :=
    fun s hs ↦ contDiffOn_univ.mp (hΨfam.smooth s hs)
  have hH : ContDiff ℝ ∞ Pr.H := Pr.hH.smooth
  have hu0 : ∀ s ∈ Icc 0 τ, T'.uL 0 s = perpGrad (T'.basePsi s) := fun s hs ↦ funext (hB.u0 s hs.1)
  have hom0 : ∀ s ∈ Icc 0 τ, ∀ x, T'.omL 0 s x = curl2 (T'.uL 0 s) x := fun s hs x ↦ hB.om0 s hs.1 x
  have EU : ∀ t x, (T'.bg 1 τ).U t x = T'.uSt (min t τ) x + T'.uL 0 (min t τ) x := by
    intro t x; change T'.Ult 1 (min t τ) x = _; unfold TowerData.Ult; simp
  have ETh : ∀ t x, (T'.bg 1 τ).Th t x = T'.θL 0 (min t τ) x := by
    intro t x; change T'.Thlt 1 (min t τ) x = _; unfold TowerData.Thlt; simp
  have EOm : ∀ t x, (T'.bg 1 τ).Om t x = T'.omSt (min t τ) x + T'.omL 0 (min t τ) x := by
    intro t x; change T'.Omlt 1 (min t τ) x = _; unfold TowerData.Omlt; simp
  have EtIn : (T'.bg 1 τ).tIn = 0 := by change T'.t (1 - 1) = 0; exact ht0
  have Eτ : (T'.bg 1 τ).τ = τ := rfl
  have hpg0 : ∀ (g : R2 → ℝ) (x : R2), perpGrad g x 0 = (-1 : ℝ) * ∂[1] g x := fun g x ↦ by
    have : perpGrad g x 0 = -(pd 1 g x) := by simp [perpGrad, e]
    rw [this, neg_one_mul]; rfl
  have hpg1 : ∀ (g : R2 → ℝ) (x : R2), perpGrad g x 1 = ∂[0] g x := fun g x ↦ by
    have : perpGrad g x 1 = pd 0 g x := by simp [perpGrad, e]
    exact this
  have hHfam : Evolution.SmoothFamN ⊤ (Icc 0 τ) univ (fun (_ : ℝ) x ↦ Pr.H x) :=
    Evolution.smoothFamN_fixed _ _ hH
  have hfamU : ∀ q : Fin 2, Evolution.SmoothFamN ⊤ (Icc 0 τ) univ
      (fun t x ↦ (T'.uSt t x + perpGrad (T'.basePsi t) x) q) := by
    intro q
    fin_cases q
    · have e1 :
          (fun t x ↦ (T'.uSt t x + perpGrad (T'.basePsi t) x) ((fun i ↦ i) ⟨0, by norm_num⟩)) =
          fun t x ↦ deriv T'.ψ t * ((-1 : ℝ) * ∂[1] Pr.H x) +
            (-1 : ℝ) * ∂[1] (T'.basePsi t) x := by
        funext t x
        change (T'.uSt t x + perpGrad (T'.basePsi t) x) 0 = _
        rw [PiLp.add_apply]; unfold TowerData.uSt; rw [PiLp.smul_apply, smul_eq_mul, hpg0, hpg0]
      rw [e1]
      exact Evolution.smoothFamN_add isOpen_univ
        (Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ hdψ)
          (Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ contDiffOn_const)
            (BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd isOpen_univ hHfam 1)))
        (Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ contDiffOn_const)
          (BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd isOpen_univ hΨfam 1))
    · have e1 :
          (fun t x ↦ (T'.uSt t x + perpGrad (T'.basePsi t) x) ((fun i ↦ i) ⟨1, by norm_num⟩)) =
          fun t x ↦ deriv T'.ψ t * ∂[0] Pr.H x + ∂[0] (T'.basePsi t) x := by
        funext t x
        change (T'.uSt t x + perpGrad (T'.basePsi t) x) 1 = _
        rw [PiLp.add_apply]; unfold TowerData.uSt; rw [PiLp.smul_apply, smul_eq_mul, hpg1, hpg1]
      rw [e1]
      exact Evolution.smoothFamN_add isOpen_univ
        (Evolution.smoothFamN_mul isOpen_univ (Evolution.smoothFamN_const univ hdψ)
          (BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd isOpen_univ hHfam 0))
        (BoussinesqBlowup.Evolution.smoothFamN_localOp_aux_pd isOpen_univ hΨfam 0)
  have hpdH : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Pr.H) := fun i ↦ contDiff_top_partialDeriv (i := i) hH
  have hdgH : Differentiable ℝ (perpGrad Pr.H) := by
    have h0 := (hpdH 0).differentiable (by simp); have h1 := (hpdH 1).differentiable (by simp)
    unfold perpGrad; fun_prop
  have hdgΨ : ∀ s ∈ Icc 0 τ, Differentiable ℝ (perpGrad (T'.basePsi s)) := by
    intro s hs
    have h0 : Differentiable ℝ (pd 0 (T'.basePsi s)) :=
      (contDiff_top_partialDeriv (hΨx s hs)).differentiable (by simp)
    have h1 : Differentiable ℝ (pd 1 (T'.basePsi s)) :=
      (contDiff_top_partialDeriv (hΨx s hs)).differentiable (by simp)
    unfold perpGrad; fun_prop
  have hrot : ∀ a (x : R2), rot a (-x) = -rot a x := by
    intro a x; unfold rot; simp only [PiLp.neg_apply]
    rw [show (Real.cos a * -x 0 - Real.sin a * -x 1) =
        -(Real.cos a * x 0 - Real.sin a * x 1) by ring,
      show (Real.sin a * -x 0 + Real.cos a * -x 1) = -(Real.sin a * x 0 + Real.cos a * x 1) by ring,
      neg_smul, neg_smul, neg_add]
  have hHeven : ∀ x : R2, Pr.H (-x) = Pr.H x := fun x ↦ Pr.hH.radial _ _ (norm_neg x)
  have hΨeven : ∀ s (x : R2), T'.basePsi s (-x) = T'.basePsi s x := by
    intro s x; unfold TowerData.basePsi; rw [inner_neg_right, Real.cos_neg, hrot, Pr.hχ.even]
  have hθodd : ∀ s, 0 ≤ s → ∀ x : R2, T'.θL 0 s (-x) = -T'.θL 0 s x := by
    intro s hs x
    rw [hB.theta0 s hs, hB.theta0 s hs, inner_neg_right, Real.sin_neg, hrot, Pr.hχ.even]
    ring
  have hUfun : ∀ t ∈ Icc 0 τ, (T'.bg 1 τ).U t = fun y ↦
      deriv T'.ψ t • perpGrad Pr.H y + perpGrad (T'.basePsi t) y := by
    intro t ht; funext y; rw [EU, min_eq_left ht.2, hu0 t ht]; rfl
  refine ⟨by rw [EtIn]; exact hτ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EtIn, Eτ, contDiffOn_euclidean]
    intro q
    have hj := (hfamU q).joint []
    simp only [iteratedPartialDeriv_word] at hj
    refine hj.congr (fun z hz ↦ ?_)
    have hz1 : z.1 ∈ Icc 0 τ := (mem_prod.mp hz).1
    change (T'.bg 1 τ).U z.1 z.2 q = (T'.uSt z.1 z.2 + perpGrad (T'.basePsi z.1) z.2) q
    rw [EU, min_eq_left hz1.2, hu0 z.1 hz1]
  · rw [EtIn, Eτ]
    have hj := hθfam.joint []
    simp only [iteratedPartialDeriv_word] at hj
    refine hj.congr (fun z hz ↦ ?_)
    have hz1 : z.1 ∈ Icc 0 τ := (mem_prod.mp hz).1
    change (T'.bg 1 τ).Th z.1 z.2 = T'.θL 0 z.1 z.2
    rw [ETh, min_eq_left hz1.2]
  · rw [EtIn, Eτ]
    exact hψ.congr fun t ht ↦ by change T'.ψ (min t τ) = T'.ψ t; rw [min_eq_left ht.2]
  · rw [EtIn, Eτ]; intro t ht x
    rw [hUfun t ht]
    change deriv T'.ψ t • perpGrad Pr.H (-x) + perpGrad (T'.basePsi t) (-x) =
      -(deriv T'.ψ t • perpGrad Pr.H x + perpGrad (T'.basePsi t) x)
    rw [wf_base_aux_perpGrad_odd _ hHeven, wf_base_aux_perpGrad_odd _ (hΨeven t), smul_neg, neg_add]
  · rw [EtIn, Eτ]; intro t ht x
    rw [ETh, ETh, min_eq_left ht.2]; exact hθodd t ht.1 x
  · rw [EtIn, Eτ]; intro t ht x
    have hd1 : Differentiable ℝ (fun y ↦ deriv T'.ψ t • perpGrad Pr.H y) :=
      hdgH.const_smul (deriv T'.ψ t)
    rw [EOm, min_eq_left ht.2, hom0 t ht x, hu0 t ht, hUfun t ht,
      (wf_base_aux_curl_div_add _ _ hd1 (hdgΨ t ht) x).1,
      (wf_base_aux_curl_div_smul _ _ hdgH x).1, (wf_base_aux_curl_div_perpGrad _ hH x).1]
    rfl
  · rw [EtIn, Eτ]; intro t ht x
    have hd1 : Differentiable ℝ (fun y ↦ deriv T'.ψ t • perpGrad Pr.H y) :=
      hdgH.const_smul (deriv T'.ψ t)
    rw [hUfun t ht, (wf_base_aux_curl_div_add _ _ hd1 (hdgΨ t ht) x).2,
      (wf_base_aux_curl_div_smul _ _ hdgH x).2, (wf_base_aux_curl_div_perpGrad _ hH x).2,
      (wf_base_aux_curl_div_perpGrad _ (hΨx t ht) x).2]
    ring

/-- The flat value of the background of layer `m` is at most the sum of the older gradient sizes,
each up to its jet error. -/
private theorem chain_pde_layer_burnin_aux_G {κ : ℝ} {Pr : Profiles}
    (T' : TowerData κ Pr) (eps : ℕ → ℝ)
    (m : ℕ) (ts : ℝ)
    (hts : T'.tIn m ≤ ts) (hj : ∀ i < m, SiteJetBounds T' eps i (T'.tIn m)) :
    (T'.bg m ts).Aflat ≤ ∑ i ∈ Finset.range m, (1 + eps i) * T'.Agrad i (T'.tIn m) := by
  set s := T'.tIn m
  have hTh : (T'.bg m ts).Th (T'.bg m ts).tIn = fun x ↦ ∑ i ∈ Finset.range m, T'.θL i s x := by
    funext x
    change T'.Thlt m (min (T'.tIn m) ts) x = _
    rw [min_eq_left hts]; rfl
  have hdiff : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T'.θL i s) 0 := fun i hi ↦
    (hj i (Finset.mem_range.1 hi)).diffθ
  have hpd : ∀ j : Fin 2, pd j ((T'.bg m ts).Th (T'.bg m ts).tIn) 0 = ∑ i ∈ Finset.range m,
      pd j (T'.θL i s) 0 := by
    intro j
    unfold pd
    rw [hTh, fderiv_fun_sum hdiff, sum_apply]
  have hG : (T'.bg m ts).G (T'.bg m ts).tIn =
      ∑ i ∈ Finset.range m, ((pd 0 (T'.θL i s) 0) • e 0 + (pd 1 (T'.θL i s) 0) • e 1) := by
    unfold Background.G
    rw [hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  unfold Background.Aflat
  rw [hG]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hθ := (hj i (Finset.mem_range.1 hi)).theta
  have hA : ‖T'.Theta i s • T'.xi i s‖ = T'.Agrad i s := by
    rw [norm_smul, Real.norm_eq_abs]; rfl
  calc ‖(pd 0 (T'.θL i s) 0) • e 0 + (pd 1 (T'.θL i s) 0) • e 1‖
      ≤ ‖(pd 0 (T'.θL i s) 0) • e 0 + (pd 1 (T'.θL i s) 0) • e 1 - T'.Theta i s • T'.xi i s‖ +
          ‖T'.Theta i s • T'.xi i s‖ := norm_le_norm_sub_add _ _
    _ ≤ eps i * T'.Agrad i s + T'.Agrad i s := add_le_add hθ hA.le
    _ = (1 + eps i) * T'.Agrad i s := by ring

/-- The burn in facts of a layer: positive parent frequency, the rate `sqrt (κ Aflat4)` and
`N (m - 1)⁻¹ ≤ 2 / σ`. -/
theorem chain_pde_layer_burnin {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (Kexp : ℕ)
    (T' : TowerData κ Pr) (k : ℕ)
    (hS : T'.State Cg k) (hB : T'.BaseOK)
    (hN : ∀ i, 1 ≤ i → i ≤ k → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T'.P i).β ≤ T'.N i)
    (hCg : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ Cg (T'.P i).β)
    (hjets : ∀ i, i ≤ k → ∀ s ∈ Icc (T'.t i) (T'.t k), SiteJetBounds T' (T'.epsJ Cε) i s)
    (habs : T'.Abs10Sched Cε (k + 1))
    (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (ts : ℝ) (hts : T'.tIn m ≤ ts) :
    0 < T'.N (m - 1) ∧ (T'.bg m ts).sigma κ = Real.sqrt (κ * T'.Aflat4 m) ∧
      (T'.N (m - 1))⁻¹ ≤ 2 / (T'.bg m ts).sigma κ := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hR := hS.1
  have htmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have hAf : ∀ τ, T'.tIn m ≤ τ → (T'.bg m τ).Aflat = T'.Aflat4 m := fun τ hτ ↦ by
    simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G, TowerData.bg,
        min_self, min_eq_left hτ]
  have hσ : (T'.bg m ts).sigma κ = Real.sqrt (κ * T'.Aflat4 m) := by
    unfold Background.sigma; rw [hAf ts hts]
  have hsq : Real.sqrt (κ * T'.base.A0) = Real.sqrt 1e5 := by rw [hB.normalisation]
  have hN0 : 0 < T'.base.N0 := by
    have h1 := hB.N0_ge
    rw [hsq] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hNpos : ∀ i, 0 < T'.N i := fun i ↦ by
    unfold TowerData.N; split
    · exact hN0
    · exact Real.exp_pos _
  obtain ⟨Rm, _, -, Km, -, hGm, -⟩ := hS.2.kin m hm hmk
  have hA1 : 1 ≤ T'.Aflat4 m := by
    rw [← hAf (T'.t k) (htmono (m - 1) k (by omega) le_rfl)]; exact hGm.Aflat.1
  have hσpos : 0 < (T'.bg m ts).sigma κ := by rw [hσ]; exact Real.sqrt_pos.2 (by nlinarith)
  refine ⟨hNpos _, hσ, ?_⟩
  suffices hmain : κ * T'.Aflat4 m ≤ 4 * T'.N (m - 1) ^ 2 by
    have hσle : (T'.bg m ts).sigma κ ≤ 2 * T'.N (m - 1) := by
      rw [hσ]
      calc Real.sqrt (κ * T'.Aflat4 m) ≤ Real.sqrt (4 * T'.N (m - 1) ^ 2) := Real.sqrt_le_sqrt hmain
        _ = 2 * T'.N (m - 1) := by
            rw [show (4 : ℝ) * T'.N (m - 1) ^ 2 = (2 * T'.N (m - 1)) ^ 2 by ring,
              Real.sqrt_sq (by linarith [hNpos (m - 1)])]
    rw [inv_eq_one_div, div_le_div_iff₀ (hNpos _) hσpos]
    linarith
  set s := T'.tIn m
  have hstk : s ≤ T'.t k := htmono (m - 1) k (by omega) le_rfl
  have hj : ∀ i < m, SiteJetBounds T' (T'.epsJ Cε) i s := fun i hi ↦
    hjets i (by omega) s ⟨htmono i (m - 1) (by omega) (by omega), hstk⟩
  have heps : ∀ i < m, 0 ≤ T'.epsJ Cε i ∧ T'.epsJ Cε i ≤ 1e-8 := by
    intro i hi
    refine ⟨(habs.1 i (by omega)).1, (habs.2 i (by omega)).trans ?_⟩
    have : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      linarith)
    linarith [mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1e-8)]
  have hG := chain_pde_layer_burnin_aux_G T' (T'.epsJ Cε) m ts hts hj
  rw [hAf ts hts] at hG
  have hA0 : ∀ i, 0 ≤ T'.Agrad i s := fun i ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hG' : T'.Aflat4 m ≤ (1 + 1e-8) * ∑ i ∈ Finset.range m, T'.Agrad i s := by
    refine hG.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (by linarith [(heps i (Finset.mem_range.1 hi)).2]) (hA0 i)
  set n := m - 1
  have hsn : s = T'.t n := rfl
  obtain ⟨hAc, hσmono, hσsum⟩ := TowerEstimates.TowerData.aflat_chain T' k hR.toStateCore
  have hApos := hR.Aflat_pos
  have hold : ∑ i ∈ Finset.range n, T'.Agrad i s ≤
      Real.exp 0.123 * ((1 + 2e-5) * 1e-10 * T'.Aflat n) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · rw [hn0, Finset.sum_range_zero]
      have := hApos 0 (by omega); nlinarith [Real.exp_pos (0.123 : ℝ)]
    · have hterm : ∀ i ∈ Finset.range n, T'.Agrad i s ≤ Real.exp 0.123 * T'.Aflat i := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        obtain ⟨hW, -⟩ := stageCond_at_park_aux_core T' k Cg hS i (by omega)
        have hg :=
          (hW.grad s ⟨htmono (i - 1) n (by omega) (by omega), hstk⟩
              (htmono i n (by omega) (by omega))).2
        exact (div_le_iff₀ (hApos i (by omega))).1 hg
      have hσpos' : ∀ i, i ≤ k → 0 < T'.sigmaFlat i :=
        fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hApos i hi))
      have hsqi : ∀ i, i ≤ k → T'.sigmaFlat i ^ 2 = κ * T'.Aflat i := fun i hi ↦
        Real.sq_sqrt (mul_pos hκ (hApos i hi)).le
      have hAi : ∀ i ∈ Finset.range n, T'.Aflat i ≤ T'.sigmaFlat i * T'.sigmaFlat (n - 1) / κ := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        rw [le_div_iff₀ hκ, ← sub_nonneg]
        have h1 := hσmono i (n - 1) (by omega) (by omega)
        have h2 := hsqi i (by omega)
        nlinarith [hσpos' i (by omega)]
      have hsumA : ∑ i ∈ Finset.range n, T'.Aflat i ≤ (1 + 2e-5) * T'.Aflat (n - 1) := by
        calc ∑ i ∈ Finset.range n, T'.Aflat i ≤ ∑ i ∈ Finset.range n,
              T'.sigmaFlat i * T'.sigmaFlat (n - 1) / κ :=
              Finset.sum_le_sum hAi
          _ = (∑ i ∈ Finset.range n, T'.sigmaFlat i) * T'.sigmaFlat (n - 1) / κ := by
              rw [Finset.sum_mul, Finset.sum_div]
          _ ≤ ((1 + 2e-5) * T'.sigmaFlat (n - 1)) * T'.sigmaFlat (n - 1) / κ := by
              apply div_le_div_of_nonneg_right _ hκ.le
              exact mul_le_mul_of_nonneg_right (hσsum n hn1 (by omega)) (hσpos' _ (by omega)).le
          _ = (1 + 2e-5) * T'.Aflat (n - 1) := by
              rw [div_eq_iff hκ.ne']
              have h := hsqi (n - 1) (by omega)
              nlinarith [h]
      have hstep : T'.Aflat (n - 1) * 1e10 ≤ T'.Aflat n := by
        have := hAc (n - 1) n (by omega) (by omega)
        rwa [show n - (n - 1) = 1 by omega, pow_one] at this
      calc ∑ i ∈ Finset.range n, T'.Agrad i s ≤ ∑ i ∈ Finset.range n, Real.exp 0.123 * T'.Aflat i :=
            Finset.sum_le_sum hterm
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range n, T'.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-5) * T'.Aflat (n - 1)) :=
            mul_le_mul_of_nonneg_left hsumA (Real.exp_pos _).le
        _ ≤ Real.exp 0.123 * ((1 + 2e-5) * 1e-10 * T'.Aflat n) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            nlinarith
  have hown : T'.Agrad n s = T'.Aflat n := by rw [hsn]; rfl
  have hsum : ∑ i ∈ Finset.range m, T'.Agrad i s ≤ 1.0001 * T'.Aflat n := by
    rw [show m = n + 1 by omega, Finset.sum_range_succ, hown]
    have he : Real.exp 0.123 ≤ 1.141 := by cega
    have hA := (hApos n (by omega)).le
    nlinarith [hold, mul_le_mul_of_nonneg_right he
        (by positivity : (0 : ℝ) ≤ (1 + 2e-5) * 1e-10 * T'.Aflat n)]
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · have hm1 : m = 1 := by omega
    rw [hn0]
    have hNb : T'.N 0 = T'.base.N0 := by simp [TowerData.N]
    rw [hNb]
    have h1 := hB.N0_ge
    have hG1 : T'.Aflat4 m ≤ T'.base.A0 := by
      refine hG.trans (le_of_eq ?_)
      rw [hm1, Finset.sum_range_one]
      have he0 : T'.epsJ Cε 0 = 0 := by simp [TowerData.epsJ]
      have hA0 : ∀ u, T'.Agrad 0 u = T'.base.A0 :=
        fun u ↦ (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T' u).2.2.1
      rw [he0, add_zero, one_mul, hA0]
    have hsqA : Real.sqrt (κ * T'.base.A0) ^ 2 = κ * T'.base.A0 :=
      Real.sq_sqrt (by rw [hB.normalisation]; norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hG1 hκ.le, Real.sqrt_nonneg (κ * T'.base.A0)]
  · obtain ⟨Rn, hKn, hampn, Kn, -, hGn, -⟩ := hS.2.kin n hn1 (by omega)
    have htn : T'.t n ∈ Icc (T'.tIn n) (T'.t k) := ⟨htmono (n - 1) n (by omega) (by omega), hstk⟩
    obtain ⟨hg0, hgle⟩ := hampn (T'.t n) htn
    have hgr : Rn.growth (T'.t n) = T'.growth n (T'.t n) := by
      change Rn.Rhat (T'.t n) (T'.tIn n) (e 0) 0 = T'.Rhat n (T'.t n) (T'.tIn n) (e 0) 0
      rw [hKn.Rhat_eq (T'.tIn n) ⟨le_rfl, htn.1.trans htn.2⟩ (T'.t n) htn]
    rw [hgr] at hg0 hgle
    have hramp : T'.ramp n (T'.t n) = 1 := by
      unfold TowerData.ramp
      apply Pr.hw.one
      have hre := hR.ramp_end n hn1 (by omega)
      have hNp := hNpos (n - 1)
      have hdt : (T'.N (n - 1))⁻¹ ≤ T'.t n - T'.tIn n := by linarith
      calc (1 : ℝ) = T'.N (n - 1) * (T'.N (n - 1))⁻¹ := by field_simp
        _ ≤ T'.N (n - 1) * (T'.t n - T'.tIn n) := mul_le_mul_of_nonneg_left hdt hNp.le
    have hseed : 0 < (T'.P n).thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (by
      have := hNpos n; unfold TowerData.N at this; simp only [show n ≠
          0 by omega, ↓reduceIte] at this; exact this) _
    have hTheta : |T'.Theta n (T'.t n)| ≤ 2 * (T'.P n).thetaPark := by
      unfold TowerData.Theta
      rw [ite_eq_right (by omega), hramp, one_mul, abs_mul, show |TowerData.sgnAmp| =
          1 by norm_num [TowerData.sgnAmp],
        one_mul, abs_of_nonneg (mul_nonneg hseed.le hg0)]
      linarith
    have hW := hR.W3_stretch n hn1 (by omega)
    have hψpos : 0 < T'.psi0 n := by
      have := hGn.psi0_pos; exact this
    have hNn : T'.N n = (T'.P n).N := by simp [TowerData.N, show n ≠ 0 by omega]
    have hxi : ‖T'.xi n (T'.t n)‖ ≤ 5.7 * T'.N n / T'.psi0 n := by
      have : ‖T'.xi n (T'.t n)‖ = T'.N n * ‖T'.xiN n (T'.t n)‖ := by
        simp only [TowerData.xi, norm_smul, Real.norm_of_nonneg (hNpos n).le]
      rw [this, le_div_iff₀ hψpos]
      nlinarith [hW.2, hNpos n]
    have hAn : T'.Aflat n ≤ 2 * (T'.P n).thetaPark * (5.7 * T'.N n / T'.psi0 n) := by
      change |T'.Theta n (T'.t n)| * ‖T'.xi n (T'.t n)‖ ≤ _
      exact mul_le_mul hTheta hxi (norm_nonneg _) (by grind)
    set Pg := (T'.P n).gauge (Cg (T'.P n).β) with hPg
    have hκP : κ ≤ Pg := hGn.kappa.2.1
    have hγP : 10 / T'.psi0 n ≤ Pg := hGn.gammaStar
    have hβn : 0 < (T'.P n).β := (hR.beta_dyadic n n hn1 le_rfl (by omega)).1
    obtain ⟨-, habsE⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T'.P n).β (T'.N n) hβn
        (hCg n hn1 (by omega))
      (hN n hn1 (by omega))
    have h13 := habsE.abs13
    have hPg' : Tower.gaugeP (Cg (T'.P n).β) (T'.N n) = Pg := by
      rw [hPg]; unfold Tower.gaugeP LayerParams.gauge; rw [hNn]
    rw [hPg'] at h13
    have hNn0 : 0 < T'.N n := hNpos n
    have hNge1 : 1 ≤ T'.N n := by rw [hNn]; exact (Real.one_le_exp (by norm_num)).trans hGn.N_ge
    have hpark : (T'.P n).thetaPark * T'.N n = T'.N n ^ (T'.P n).β := by
      unfold LayerParams.thetaPark; rw [← hNn, ← Real.rpow_add_one hNn0.ne']; ring_nf
    have hκψ : κ * (10 / T'.psi0 n) ≤ Pg * Pg :=
      mul_le_mul hκP hγP (by positivity) (hκ.le.trans hκP)
    have hstep1 : κ * T'.Aflat4 m ≤ (1 + 1e-8) * 1.0001 * (κ * T'.Aflat n) := by
      have := hG'.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
      calc κ * T'.Aflat4 m ≤ κ *
            ((1 + 1e-8) * (1.0001 * T'.Aflat n)) := mul_le_mul_of_nonneg_left this hκ.le
        _ = (1 + 1e-8) * 1.0001 * (κ * T'.Aflat n) := by ring
    have hstep2 : κ * T'.Aflat n ≤ 1.14 * (Pg * Pg) * T'.N n ^ (T'.P n).β := by
      calc κ * T'.Aflat n ≤ κ * (2 * (T'.P n).thetaPark * (5.7 * T'.N n / T'.psi0 n)) :=
            mul_le_mul_of_nonneg_left hAn hκ.le
        _ = 1.14 * (κ * (10 / T'.psi0 n)) * ((T'.P n).thetaPark * T'.N n) := by ring
        _ ≤ 1.14 * (Pg * Pg) * T'.N n ^ (T'.P n).β := by
            rw [hpark]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκψ (by norm_num))
              (Real.rpow_nonneg hNn0.le _)
    have hP2 : Pg * Pg ≤ 2e-3 * T'.N n ^ ((T'.P n).β / 2) := by
      have hmul : T'.N n ^ (-((T'.P n).β / 2)) * T'.N n ^ ((T'.P n).β / 2) = 1 := by cas
      calc Pg * Pg = Pg ^ 2 * T'.N n ^ (-((T'.P n).β / 2)) * T'.N n ^ ((T'.P n).β / 2) := by grind
        _ ≤ 2e-3 * T'.N n ^ ((T'.P n).β / 2) :=
          mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hNn0.le _)
    have hβ80 : (T'.P n).β ≤ 1 / 80 := (hR.beta_dyadic n n hn1 le_rfl (by omega)).2.1
    have hpow : T'.N n ^ ((T'.P n).β / 2) * T'.N n ^ (T'.P n).β ≤ T'.N n ^ (2 : ℝ) := by
      rw [← Real.rpow_add hNn0]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    calc κ * T'.Aflat4 m ≤ (1 + 1e-8) * 1.0001 * (κ * T'.Aflat n) := hstep1
      _ ≤ (1 + 1e-8) * 1.0001 * (1.14 * (Pg * Pg) * T'.N n ^ (T'.P n).β) :=
          mul_le_mul_of_nonneg_left hstep2 (by norm_num)
      _ ≤ (1 + 1e-8) * 1.0001 *
          (1.14 * (2e-3 * T'.N n ^ ((T'.P n).β / 2)) * T'.N n ^ (T'.P n).β) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 (by norm_num))
              (Real.rpow_nonneg hNn0.le _)
      _ = ((1 + 1e-8) * 1.0001 * 1.14 * 2e-3) *
          (T'.N n ^ ((T'.P n).β / 2) * T'.N n ^ (T'.P n).β) := by ring
      _ ≤ 4 * (T'.N n ^ ((T'.P n).β / 2) * T'.N n ^ (T'.P n).β) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 4 * T'.N n ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 4 * T'.N n ^ 2 := by rw [Real.rpow_two]

/-- `320 y ≤ 3^y` for `y ≥ 640`. -/
private theorem chain_pde_layer_gammaStar_aux_pow (y : ℝ) (hy : 640 ≤ y) :
    320 * y ≤ (3 : ℝ) ^ y := by
  have hln : 1 ≤ Real.log 3 := by cega
  have h1 : Real.exp y ≤ (3 : ℝ) ^ y := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg (by linarith)
  nlinarith

/-- `1e5^(1/3) ≤ 46.42`. -/
theorem chain_pde_layer_gammaStar_aux_cbrt : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.42 := by cega

/-- The deformation bound `γ⋆` of a built layer is at most `log N^(8 / β + 4)`. -/
theorem chain_pde_layer_gammaStar {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T' : TowerData κ Pr) (k : ℕ)
    (hS : T'.State Cg k)
    (hB : T'.BaseOK) (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (hL : 3 ≤ Real.log (T'.N m)) :
    (T'.P m).gammaStar ≤ Real.log (T'.N m) ^ (8 / (T'.P m).β + 4) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hR := hS.1
  set L := Real.log (T'.N m) with hLdef
  set β := (T'.P m).β with hβdef
  obtain ⟨hβ0, hβ80, -⟩ := hR.beta_dyadic m m hm le_rfl hmk
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hβinv : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have hsz := TowerEstimates.TowerData.schedule_sizes T' k Cg hS
  obtain ⟨hψpos, -, hψlo, -⟩ := hsz.1 m hm hmk
  have hγ : (T'.P m).gammaStar = 10 / T'.psi0 m := rfl
  have he : Real.exp 0.042 ≤ 1.044 := by cega
  have hbig : 69120 * L / β ≤ L ^ (8 / β + 4) := by
    have hy : 640 ≤ 8 / β := by rw [le_div_iff₀ hβ0]; nlinarith
    have h3 : 320 * (8 / β) ≤ L ^ (8 / β) :=
      (chain_pde_layer_gammaStar_aux_pow _ hy).trans
        (Real.rpow_le_rpow (by norm_num) hL (by positivity))
    have h4 : 27 * L ≤ L ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ):ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL 3]
    rw [Real.rpow_add hL0]
    calc 69120 * L / β = (320 * (8 / β)) * (27 * L) := by field_simp; ring
      _ ≤ L ^ (8 / β) * L ^ (4 : ℝ) := mul_le_mul h3 h4 (by positivity) (Real.rpow_nonneg hL0.le _)
  rw [hγ]
  refine le_trans ?_ hbig
  have hkey : 10 / T'.psi0 m ≤ 400 * L / β := by
    have hgoal : ∀ c : ℝ, 0 < c → c ≤ T'.psi0 m → 10 / c ≤ 400 * L / β →
        10 / T'.psi0 m ≤ 400 * L / β :=
      fun c hc hcψ h ↦ (div_le_div_of_nonneg_left (by norm_num) hc hcψ).trans h
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · obtain rfl : m = 1 := by omega
      have hψ1 : T'.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
        change (T'.P 1).steer * (T'.P 1).aPrev ^ (-(1 / 3 : ℝ)) = _
        rw [hB.steer1, hB.units1, hB.normalisation]
      have hs2 : Real.sqrt 2 ≤ 1.4143 := by cega
      have hlow : (0.00685 : ℝ) ≤ T'.psi0 1 := by
        rw [hψ1, Real.rpow_neg (by norm_num)]
        have ha : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
        have hb : (1 / 46.42 : ℝ) ≤ ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) chain_pde_layer_gammaStar_aux_cbrt
        calc (0.00685 : ℝ) ≤ 0.318 * (1 / 46.42) := by norm_num
          _ ≤ 0.45 / Real.sqrt 2 * ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := mul_le_mul ha hb (by norm_num) (by
              positivity)
      refine hgoal 0.00685 (by norm_num) hlow ?_
      rw [div_le_div_iff₀ (by norm_num) hβ0]
      have : (80 : ℝ) * β ≤ 1 := by rwa [le_div_iff₀ hβ0] at hβinv
      nlinarith
    · obtain ⟨hgi, -, -, -⟩ := hR.S7_gauge (m - 1) (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega] at hgi
      set Q := L / (5.07 * β) with hQ
      have hρpos : 0 < T'.rho (m - 1) :=
        div_pos (hR.Aflat_pos _ (by omega)) (hR.Aflat_pos _ (by omega))
      have hρQ : T'.rho (m - 1) ^ (1 / 2 : ℝ) ≤ Q := by
        rw [hQ, le_div_iff₀ (by positivity)]; linarith
      have hQ1 : 1 ≤ Q := by
        rw [hQ, le_div_iff₀ (by positivity)]; nlinarith
      have hApos := hR.Aflat_pos
      have hfApos : ∀ i, i ≤ k → 0 < T'.frakA i := fun i hi ↦ mul_pos hκ (hApos i hi)
      have hc : Real.exp (-0.042) * T'.psi0Sched m ≤ T'.psi0 m := hψlo
      have hψS : 0 < T'.psi0Sched m := (hsz.2.1 m hm (by omega)).1
      refine hgoal _ (mul_pos (Real.exp_pos _) hψS) hc ?_
      rw [div_mul_eq_div_div]
      have heinv : 10 / Real.exp (-0.042) ≤ 10.44 := by cega
      rcases Nat.lt_or_ge m 3 with h2' | h3
      · obtain rfl : m = 2 := by omega
        have hfA1 : T'.frakA 1 = 1e5 * T'.rho 1 := by
          unfold TowerData.frakA TowerData.rho
          have h0 : κ * T'.Aflat 0 = 1e5 := by
            rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0, hB.normalisation]
          have hA0 := hApos 0 (by omega)
          rw [← h0]
          field_simp
        have hψS2 : T'.psi0Sched 2 = 0.45 / Real.sqrt 2 * (1e5 * T'.rho 1) ^ (-(1 / 3 : ℝ)) := by
          unfold TowerData.psi0Sched TowerData.steerSched Schedule.steerR
          simp only [show (2 : ℕ) ≤ 2 from le_rfl, ite_true, show (2 : ℕ) - 1 = 1 from rfl, hfA1]
        have hρ13 : T'.rho 1 ^ (1 / 3 : ℝ) ≤ Q := by
          have : T'.rho 1 ^ (1 / 3 : ℝ) = (T'.rho 1 ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_mul hρpos.le]; norm_num
          rw [this]
          calc (T'.rho 1 ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤ Q ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hρpos.le _) hρQ (by norm_num)
            _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
            _ = Q := Real.rpow_one Q
        have hprod : (1e5 * T'.rho 1) ^ (1 / 3 : ℝ) ≤ 46.42 * Q := by
          rw [Real.mul_rpow (by norm_num) hρpos.le]
          exact mul_le_mul chain_pde_layer_gammaStar_aux_cbrt hρ13
              (Real.rpow_nonneg hρpos.le _) (by norm_num)
        have hs2 : Real.sqrt 2 ≤ 1.4143 := by cega
        have hinv : (T'.psi0Sched 2)⁻¹ = Real.sqrt 2 / 0.45 * (1e5 * T'.rho 1) ^ (1 / 3 : ℝ) := by
          rw [hψS2, Real.rpow_neg (by positivity), mul_inv, inv_div, inv_inv]
        have hle : 400 * L / β = 400 * 5.07 * Q := by ring
        rw [hle]
        calc 10 / Real.exp (-0.042) / T'.psi0Sched 2 =
              10 / Real.exp (-0.042) * (T'.psi0Sched 2)⁻¹ := by
              rfl
          _ ≤ 10.44 * (Real.sqrt 2 / 0.45 * (46.42 * Q)) := by
              rw [hinv]
              apply mul_le_mul heinv _ (by positivity) (by norm_num)
              exact mul_le_mul_of_nonneg_left hprod (by positivity)
          _ ≤ 10.44 * (3.143 * (46.42 * Q)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [div_le_iff₀ (by norm_num)]; linarith
          _ ≤ 400 * 5.07 * Q := by linarith
      · have hψSm : T'.psi0Sched m = 55.2 * T'.rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
          have hst : T'.steerSched m = 55.2 * T'.frakA (m - 1) ^ (1 / 3 : ℝ) * T'.rho (m - 1) ^
              (-(1 / 2 : ℝ)) := by
            unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega)]
          have hf := hfApos (m - 1) (by omega)
          unfold TowerData.psi0Sched
          rw [hst, show (55.2 : ℝ) * T'.frakA (m - 1) ^ (1 / 3 : ℝ) * T'.rho (m - 1) ^
              (-(1 / 2 : ℝ)) *
              T'.frakA (m - 1) ^ (-(1 / 3 : ℝ)) = 55.2 * T'.rho (m - 1) ^ (-(1 / 2 : ℝ)) *
              (T'.frakA (m - 1) ^ (1 / 3 : ℝ) * T'.frakA (m - 1) ^ (-(1 / 3 : ℝ))) by ring,
                ← Real.rpow_add hf]
          norm_num
        have hinv : (T'.psi0Sched m)⁻¹ = T'.rho (m - 1) ^ (1 / 2 : ℝ) / 55.2 := by
          rw [hψSm, Real.rpow_neg hρpos.le, mul_inv, inv_inv, inv_mul_eq_div]
        have hle : 400 * L / β = 400 * 5.07 * Q := by ring
        rw [hle]
        calc 10 / Real.exp (-0.042) / T'.psi0Sched m =
              10 / Real.exp (-0.042) * (T'.psi0Sched m)⁻¹ := by
              rfl
          _ ≤ 10.44 * (Q / 55.2) := by
              rw [hinv]
              exact mul_le_mul heinv (div_le_div_of_nonneg_right hρQ (by norm_num))
                  (by positivity) (by norm_num)
          _ ≤ 400 * 5.07 * Q := by
              have h1 : 10.44 * (Q / 55.2) ≤ 1 * Q := by
                rw [mul_div_assoc', div_le_iff₀ (by norm_num : (0 : ℝ) < 55.2)]; nlinarith
              linarith
  calc 10 / T'.psi0 m ≤ 400 * L / β := hkey
    _ ≤ 69120 * L / β := by
        rw [div_le_div_iff_of_pos_right hβ0]; nlinarith

/-- `3^x ≤ L^x` for `L ≥ 3` and `x ≥ 0`. -/
theorem chain_pde_layer_gauge_aux_pow3 (L x : ℝ) (hL : 3 ≤ L) (hx : 0 ≤ x) : (3 : ℝ) ^ x ≤ L ^ x :=
  Real.rpow_le_rpow (by norm_num) hL hx

/-- `a = 3^(log_3 a)` with `log_3 a ≥ 0` for `a ≥ 1`. -/
theorem chain_pde_layer_gauge_aux_logb (a : ℝ) (ha : 1 ≤ a) : a = (3 : ℝ) ^ Real.logb 3 a ∧
    0 ≤ Real.logb 3 a := by
  refine ⟨(Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm, ?_⟩
  exact Real.logb_nonneg (by norm_num) ha

/-- The gauge hypothesis passes to another background with the same flat value, with the phase
constant `CX` built from `C43` and the Taylor gauge. -/
theorem chain_pde_layer_gauge {κ : ℝ} (Cg Ct : ℝ → ℝ) (p : LayerParams) (hβ : 0 < p.β)
    (B₀ B : Background) (K₀ : S4Const)
    (Nprev : ℝ) (hG₀ : GaugeHyp κ p B₀ K₀ Nprev (Cg p.β)) (hA : B.Aflat = B₀.Aflat)
    (hCt : 0 ≤ Ct p.β ∧ Tower.CgLower Ct p.β ≤ Cg p.β)
    (CR' : ℝ) (hCR'pos : 0 < CR') (hCR'le : CR' ≤ p.gauge (Cg p.β))
    (hL : 3 ≤ Real.log p.N) (hγ : p.gammaStar ≤ Real.log p.N ^ (8 / p.β + 4)) :
    ∃ K : S4Const, K.CR' = CR' ∧ K.P = Real.log p.N ^ Cg p.β ∧ K.Tera = 2 * Real.log p.N ∧
      K.CX = Tower.C43 p.β * (p.gammaStar * (1 + 2 * Real.log p.N) *
        (((p.M : ℝ) + 1) * (Real.log p.N ^ Ct p.β) ^ (p.M + 1))) ^ Tower.e43 p.β ∧
      GaugeHyp κ p B K Nprev (Cg p.β) := by
  set L := Real.log p.N
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨hC1, -⟩ := Tower.c43_spec p.β
  set M : ℕ := p.M with hMdef
  have hMceil : (M : ℝ) = (Nat.ceil (1 / p.β ^ 2) : ℝ) := by rw [hMdef]; rfl
  set e : ℕ := Tower.e43 p.β with hedef
  set c : ℝ := Ct p.β with hcdef
  set P43 : ℝ := ((M : ℝ) + 1) * (L ^ c) ^ (M + 1) with hP43
  set CX : ℝ := Tower.C43 p.β * (p.gammaStar * (1 + 2 * L) * P43) ^ e
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith
  have hLc : 1 ≤ L ^ c := Real.one_le_rpow hL1 hCt.1
  have hP43_1 : 1 ≤ P43 := by
    rw [hP43]; exact one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hLc)
  have hbase1 : 1 ≤ p.gammaStar * (1 + 2 * L) * P43 := by
    have h1 : 1 ≤ p.gammaStar := by
      unfold LayerParams.gammaStar
      rw [le_div_iff₀ hG₀.psi0_pos]; linarith [hG₀.psi0_le]
    have h2 : (1 : ℝ) ≤ 1 + 2 * L := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hP43_1
  have hCXpos : 0 < CX := by positivity
  have hCg2 : 2 ≤ Cg p.β := by
    have h := hCt.2
    unfold Tower.CgLower at h
    obtain ⟨-, hlb⟩ := chain_pde_layer_gauge_aux_logb _ hC1
    have h3 : 0 ≤ Real.logb 3 ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num)
        (by have : (0 : ℝ) ≤ (Nat.ceil (1 / p.β ^ 2) : ℝ) := Nat.cast_nonneg _; linarith)
    have h4 : 0 ≤ Ct p.β * ((Nat.ceil (1 / p.β ^ 2) : ℝ) + 1) :=
      mul_nonneg hCt.1
        (by have : (0 : ℝ) ≤ (Nat.ceil (1 / p.β ^ 2) : ℝ) := Nat.cast_nonneg _; linarith)
    have h5 : 0 ≤ 8 / p.β + 6 := by positivity
    have h6 : (0 : ℝ) ≤ (Tower.e43 p.β : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg h6 (add_nonneg (add_nonneg h3 h4) h5)]
  refine ⟨⟨CR', L ^ Cg p.β, 2 * L, CX, hCR'pos,
      Real.one_le_rpow hL1 (by linarith), by linarith, hCXpos⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  have hL2 : L ^ (2 : ℝ) ≤ L ^ Cg p.β := Real.rpow_le_rpow_of_exponent_le hL1 hCg2
  have hTera : 2 * L ≤ L ^ Cg p.β := by
    have : 2 * L ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    exact this.trans hL2
  have hCX : CX ≤ L ^ Cg p.β := by
    obtain ⟨hC3, hlb⟩ := chain_pde_layer_gauge_aux_logb _ hC1
    set a₁ := Real.logb 3 (Tower.C43 p.β) with ha₁
    set a₂ := Real.logb 3 ((M : ℝ) + 1) with ha₂
    have ha₂0 : 0 ≤ a₂ := Real.logb_nonneg (by norm_num) hM1
    have f1 : Tower.C43 p.β ≤ L ^ a₁ := by
      rw [hC3]; exact chain_pde_layer_gauge_aux_pow3 L a₁ hL hlb
    have f2 : (M : ℝ) + 1 ≤ L ^ a₂ := by
      obtain ⟨h, -⟩ := chain_pde_layer_gauge_aux_logb _ hM1
      rw [h]; exact chain_pde_layer_gauge_aux_pow3 L a₂ hL ha₂0
    have f3 : 1 + 2 * L ≤ L ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have f4 : (L ^ c) ^ (M + 1) = L ^ (c * ((M : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
    have hbase : p.gammaStar * (1 + 2 * L) * P43 ≤
        L ^ (8 / p.β + 4 + 2 + (a₂ + c * ((M : ℝ) + 1))) := by
      have hP : P43 ≤ L ^ (a₂ + c * ((M : ℝ) + 1)) := by
        rw [hP43, f4, Real.rpow_add hL0]
        exact mul_le_mul_of_nonneg_right f2 (Real.rpow_nonneg hL0.le _)
      rw [Real.rpow_add hL0, Real.rpow_add hL0]
      exact mul_le_mul (mul_le_mul hγ f3 (by linarith) (Real.rpow_nonneg hL0.le _)) hP
          (by linarith [hP43_1])
        (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
    have hpow : (p.gammaStar * (1 + 2 * L) * P43) ^ e ≤
        L ^ ((e : ℝ) * (8 / p.β + 6 + a₂ + c * ((M : ℝ) + 1))) := by
      have h0 : 0 ≤ p.gammaStar * (1 + 2 * L) * P43 := by linarith [hbase1]
      calc (p.gammaStar * (1 + 2 * L) * P43) ^ e ≤
            (L ^ (8 / p.β + 4 + 2 + (a₂ + c * ((M : ℝ) + 1)))) ^ e :=
            pow_le_pow_left₀ h0 hbase e
        _ = L ^ ((e : ℝ) * (8 / p.β + 6 + a₂ + c * ((M : ℝ) + 1))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
    have hexp : a₁ + (e : ℝ) * (8 / p.β + 6 + a₂ + c * ((M : ℝ) + 1)) ≤ Cg p.β := by
      have h := hCt.2
      unfold Tower.CgLower at h
      rw [← hMceil] at h
      rw [ha₁, ha₂, hcdef, hedef]
      linarith
    calc CX = Tower.C43 p.β * (p.gammaStar * (1 + 2 * L) * P43) ^ e := rfl
      _ ≤ L ^ a₁ * L ^ ((e : ℝ) * (8 / p.β + 6 + a₂ + c * ((M : ℝ) + 1))) :=
          mul_le_mul f1 hpow (pow_nonneg (by linarith [hbase1]) _) (Real.rpow_nonneg hL0.le _)
      _ = L ^ (a₁ + (e : ℝ) * (8 / p.β + 6 + a₂ + c * ((M : ℝ) + 1))) := by rw [← Real.rpow_add hL0]
      _ ≤ L ^ Cg p.β := Real.rpow_le_rpow_of_exponent_le hL1 hexp
  exact
    { N_ge := hG₀.N_ge
      psi0_le := hG₀.psi0_le
      CR' := hCR'le
      P := le_rfl
      Tera := hTera
      CX := hCX
      gammaStar := hG₀.gammaStar
      psi0_pos := hG₀.psi0_pos
      Aflat := by rw [hA]; exact hG₀.Aflat
      kappa := hG₀.kappa
      Nprev := hG₀.Nprev }

/-- A layer with a matching recipe, a well formed background and Taylor bounds on its background
jets satisfies the stage hypotheses `S4Hyp` of chapter 07. -/
theorem chain_pde_layer_s4hyp {κ : ℝ} {Pr : Profiles} (Cg Ct : ℝ → ℝ) (T' : TowerData κ Pr) (m : ℕ)
    (hm : 1 ≤ m) (ts : ℝ)
    (R : RecipeKin κ (T'.P m).M (T'.bg m ts)) (hK : T'.IsKinOn m ts R)
    (hwf : (T'.bg m ts).WellFormed) (K : S4Const)
    (hKP : K.P = Real.log (T'.N m) ^ Cg (T'.P m).β) (hKT : K.Tera = 2 * Real.log (T'.N m))
    (hKCX : K.CX = Tower.C43 (T'.P m).β * ((T'.P m).gammaStar * (1 + 2 * Real.log (T'.N m)) *
        ((((T'.P m).M : ℝ) + 1) * (Real.log (T'.N m) ^ Ct (T'.P m).β) ^ ((T'.P m).M + 1))) ^
          Tower.e43 (T'.P m).β)
    (hCt0 : 0 ≤ Ct (T'.P m).β) (hL : 3 ≤ Real.log (T'.N m))
    (hera : ts - T'.tIn m ≤ 2 * Real.log (T'.N m))
    (hγ1 : 1 ≤ (T'.P m).gammaStar) (hℓ : 0 < (T'.P m).gammaStar * (T'.P m).ell ∧
      (T'.P m).gammaStar * (T'.P m).ell ≤ 1)
    (hH1 : T'.H1m m K.CR' ts) (hH2 : T'.H2m m ts)
    (hTayCg : ∀ u ∈ Icc (T'.tIn m) ts,
      ∀ j ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦ (T'.bg m ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Cg (T'.P m).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T'.bg m ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Cg (T'.P m).β) ^ (j + 1)))
    (hTayCt : ∀ u ∈ Icc (T'.tIn m) ts,
      ∀ j ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦ (T'.bg m ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Ct (T'.P m).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T'.bg m ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Ct (T'.P m).β) ^ (j + 1))) :
    S4Hyp R (T'.P m) K := by
  set L := Real.log (T'.N m)
  have hL1 : 1 ≤ L := by linarith
  have hN : 0 < T'.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T' m
  have hψ : T'.psi0 m = (T'.P m).psi0 := rfl
  have hγdef : (T'.P m).gammaStar = 10 / T'.psi0 m := rfl
  have hψpos : 0 < T'.psi0 m := by
    have h := hγ1; rw [hγdef] at h
    by_contra hneg; push Not at hneg
    have : 10 / T'.psi0 m ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hneg
    linarith
  set P43 : ℝ := ((((T'.P m).M : ℕ) : ℝ) + 1) * (L ^ Ct (T'.P m).β) ^ ((T'.P m).M + 1) with hP43
  have hLc1 : 1 ≤ L ^ Ct (T'.P m).β := Real.one_le_rpow hL1 hCt0
  have hP43_1 : 1 ≤ P43 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hLc1)
  have hMk : (T'.P m).M ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2) := by nlinarith
  have hH1' : ∀ s ∈ Icc (T'.tIn m) ts, ∀ u ∈ Icc (T'.tIn m) ts, s ≤ u →
      ‖T'.Rhat m u s‖ * T'.growth m s ≤ K.CR' * T'.growth m u := fun s hs u hu hsu ↦
        hH1 s hs u ⟨hsu, hu.2⟩
  have hdeform : ∀ s ∈ Icc (T'.tIn m) ts, ∀ u ∈ Icc (T'.tIn m) ts, ‖R.Phi u s‖ ≤
      (T'.P m).gammaStar := by
    intro s hs u hu
    rw [hK.Phi_eq s hs u hu]
    exact hH2.1 s hs u hu
  have hstretch : ∀ u ∈ Icc (T'.tIn m) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
      ‖R.xiN u‖ ≤ 6.5 / (T'.P m).psi0 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hH2.2 u hu
    have heq : R.xiN u = T'.xiN m u :=
      (TowerEstimates.TowerData.xiN_eq_recipe T' m hm ts R hK u hu).symm
    have hxi : ‖T'.xi m u‖ = T'.N m * ‖T'.xiN m u‖ := by
      simp only [TowerData.xi, norm_smul, Real.norm_of_nonneg hN.le]
    rw [heq]
    rw [hxi] at h1 h2
    constructor
    · nlinarith
    · rw [le_div_iff₀ (hψ ▸ hψpos)]
      rw [le_div_iff₀ hψpos] at h2
      have : T'.N m * (‖T'.xiN m u‖ * T'.psi0 m) ≤ T'.N m * 6.5 := by nlinarith
      have := le_of_mul_le_mul_left this hN
      rw [← hψ]; linarith
  have hH2' : (∀ s ∈ Icc (T'.tIn m) ts, ∀ u ∈ Icc (T'.tIn m) ts, ‖R.Phi u s‖ ≤ (T'.P m).gammaStar) ∧
      ∀ u ∈ Icc (T'.tIn m) ts, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
      ‖R.xiN u‖ ≤ 6.5 / (T'.P m).psi0 :=
    ⟨hdeform, hstretch⟩
  have hL43 : Layer.KinBoundsHyp R (T'.P m).gammaStar P43 K.Tera :=
    { wf := hwf
      deform := hdeform
      one_le_γ := hγ1
      gauge := by
        intro t ht i _ hiM
        have hrow := (hTayCt t ht i (hiM.trans hMk)).1
        have hnn : 0 ≤ (L ^ Ct (T'.P m).β) ^ (i + 1) := by positivity
        have h := Layer.hnormV_le_of_cnormOn i ((T'.bg m ts).U t) _ hnn hrow
        refine h.trans ?_
        have hi1 : ((i : ℝ) + 1) ≤ ((((T'.P m).M : ℕ) : ℝ) + 1) := by
          exact_mod_cast Nat.succ_le_succ hiM
        have hpw : (L ^ Ct (T'.P m).β) ^ (i + 1) ≤ (L ^ Ct (T'.P m).β) ^ ((T'.P m).M + 1) :=
          pow_le_pow_right₀ hLc1 (by omega)
        rw [hP43]
        exact mul_le_mul hi1 hpw hnn (by linarith)
      gaugeJet := by
        intro t ht c a b _ hab
        have hrow := (hTayCt t ht (a + b) (hab.trans hMk)).1 c
        have hnn : 0 ≤ (L ^ Ct (T'.P m).β) ^ (a + b + 1) := by positivity
        have h := Layer.hnormV_le_of_cnormOn_aux1 (a + b) ((T'.bg m ts).U t) _ hnn c hrow a b le_rfl
        refine h.trans ?_
        have hpw : (L ^ Ct (T'.P m).β) ^ (a + b + 1) ≤ (L ^ Ct (T'.P m).β) ^ ((T'.P m).M + 1) :=
          pow_le_pow_right₀ hLc1 (by omega)
        rw [hP43]
        calc (L ^ Ct (T'.P m).β) ^ (a + b + 1) ≤
              1 * (L ^ Ct (T'.P m).β) ^ ((T'.P m).M + 1) := by rw [one_mul]; exact hpw
          _ ≤ ((((T'.P m).M : ℕ) : ℝ) + 1) * (L ^ Ct (T'.P m).β) ^ ((T'.P m).M + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      one_le_P := hP43_1
      era := by rw [hKT]; exact hera }
  obtain ⟨-, hHX⟩ := Tower.c43_spec (T'.P m).β
  have hstretch' : ∀ u ∈ Icc (T'.bg m ts).tIn (T'.bg m ts).τ,
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧ ‖R.xiN u‖ ≤ (T'.P m).gammaStar := by
    intro u hu
    obtain ⟨a, b⟩ := hstretch u hu
    refine ⟨a, b.trans ?_⟩
    rw [hγdef, hψ]
    exact div_le_div_of_nonneg_right (by norm_num) (hψ ▸ hψpos).le
  have hHX' : ∀ u ∈ Icc (T'.tIn m) ts,
      Layer.HX (R.X u) (T'.P m).M (T'.P m).gammaStar K.CX ((T'.P m).gammaStar * (T'.P m).ell) := by
    intro u hu
    have h := hHX κ (T'.bg m ts) R (T'.P m).gammaStar P43 K.Tera hL43
        (T'.P m).gammaStar hstretch' u hu
      ((T'.P m).gammaStar * (T'.P m).ell) hℓ.1 hℓ.2
    have hCX : Tower.C43 (T'.P m).β * ((T'.P m).gammaStar * (1 + K.Tera) * P43) ^
        Tower.e43 (T'.P m).β =
        K.CX := by
      grind
    rw [hCX] at h
    exact h
  have hKpow : ∀ j : ℕ, (Real.log (T'.N m) ^ Cg (T'.P m).β) ^ (j + 1) = K.P ^ (j + 1) :=
    fun j ↦ by rw [hKP]
  have hH4' : (∀ u ∈ Icc (T'.tIn m) ts, ∀ i : Fin 2,
        ∀ j ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2),
        Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦ (T'.bg m ts).U u x i) ≤
          ENNReal.ofReal (K.P ^ (j + 1))) ∧
      ∀ u ∈ Icc (T'.tIn m) ts, ∀ j ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2),
        Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T'.bg m ts).Th u) ≤
          ENNReal.ofReal (K.P ^ (j + 1)) := by
    refine ⟨fun u hu i j hj ↦ ?_, fun u hu j hj ↦ ?_⟩
    · rw [← hKpow j]; exact (hTayCg u hu j hj).1 i
    · rw [← hKpow j]; exact (hTayCg u hu j hj).2
  have hH6' : ts - T'.tIn m ≤ K.Tera := by rw [hKT]; exact hera
  have hgr : ∀ s ∈ Icc (T'.tIn m) ts, R.growth s = T'.growth m s := fun s hs ↦ by
    change R.Rhat s (T'.tIn m) (e 0) 0 = T'.Rhat m s (T'.tIn m) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn m) ⟨le_rfl, hs.1.trans hs.2⟩ s hs]
  exact
    { wf := hwf
      propagator := fun s hs u hu hsu ↦ by
        have hs' : s ∈ Icc (T'.tIn m) ts := hs
        have hu' : u ∈ Icc (T'.tIn m) ts := hu
        rw [hK.Rhat_eq s hs' u hu', hgr s hs', hgr u hu']
        exact hH1' s hs' u hu' hsu
      deform := hH2'.1
      stretch := hH2'.2
      phaseHX := hHX'
      taylorU := hH4'.1
      taylorTh := hH4'.2
      eraLength := hH6' }

end Tower
end BoussinesqBlowup
