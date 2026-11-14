/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit

public import EulerBlowup.SolutionConstruction.FanRing.ErrGBase
import CAS.CEGA

/-!
# Site rows and the stage windows

We define the site rows `SiteRowsRing` of the ring tower at a stage and order: time-derivative
bounds on the swirl and velocity gradient errors and the cross strains of the layers. On each
window inside a stage, under the hypotheses `ConjWindowHyps` on the base tower, the phase `N₀ * c`
and the site radius `u` satisfy their row bounds (`conjWindow_rows`), from weighted rows for a
solution of `u' = F + G / u`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- The site rows of the ring tower at stage `k` and order `n`: time-derivative bounds on the swirl
and velocity gradient errors, on the cross strain of each layer, and on the node offsets. -/
structure SiteRowsRing (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (C : ℝ) (k n : ℕ) : Prop where
  /-- Rows of the swirl gradient error `siteG - Theta ξ`, of size `C N^(-3β/2) A_grad Ufan`. -/
  siteG : ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
      ‖iteratedDerivWithin i (fun s ↦
        SolutionConstruction.Reg.siteG T.pl l s - T.pl.Theta l s • T.pl.xi l s) (Ici 0) t'‖ ≤
        C * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Agrad l t') * T.pl.Ufan l k i
  /-- Rows of the velocity gradient error `siteD - c Omega shear`, of size
  `C N^(-3β/2) ν |Theta| Ufan`. -/
  siteD : ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
      ‖iteratedDerivWithin i (fun s ↦ SolutionConstruction.Reg.siteD T.pl l s -
        (T.conjFactor l s * T.pl.Omega l s) •
        Layer.shearCLM (T.pl.xi l s)) (Ici 0) t'‖ ≤
        C * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
          T.pl.Ufan l k i
  /-- Rows of the cross strain `⟨ξ̂, siteD ξ̂^⊥⟩`, of size `C N^(-7β/2) ν |Theta| Ufan`. -/
  cross : ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
    ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
      |iteratedDerivWithin i
          (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
            ((SolutionConstruction.Reg.siteD T.pl l s) (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Ici
              0) t'| ≤
        C * (T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
          T.pl.Ufan l k i
  /-- Rows of the node offsets from the centre. -/
  nodeRel : ∀ l, l ≤ k + 1 → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar →
          T.pl.tIn l ≤ u →
    ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
          T.gaugeL Cg (max l 1)) ∧
    (l ≤ k → ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
      ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
        C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
          T.gaugeL Cg (max l 1)) *
          T.pl.Ufan l (max l k) (a - 1)) ∧
    (l = k + 1 → T.pl.manStart (k + 1) ≤ u → ∀ a, 1 ≤ a → a ≤ n + 1 →
      ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
        C * (T.pl.sigmaFlat (k + 1) * T.pl.N (k + 1) ^ (-(7 / 4 : ℝ)) * T.gaugeL Cg (k + 1)) *
          T.pl.Ufan (k + 1) (k + 1) (a - 1))

/-- Weighted bounds pass to lower orders. -/
private theorem fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddLower {F : ℝ} {W : ℕ → ℝ} {n n' : ℕ}
    {f : ℝ → ℝ} {s : Set ℝ}
    (h : Kit.Weight.Bdd F W n f s) (hn : n' ≤ n) : Kit.Weight.Bdd F W n' f s :=
  fun m hm x hx ↦ h m (hm.trans hn) x hx

/-- Weighted rows for a solution of `u' = F + G / u` from rows of `F` and `G`. -/
theorem fanBridge_conjFactor_rows_s_pot_12_aux_c1_rcRows (K Q δ₀ PF PG : ℝ)
    (hδ : 0 < δ₀) (hQ : 0 ≤ Q)
    (n : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ (W : ℕ → ℝ), Kit.Weight.SubMult K W → 1 ≤ W 0 →
    ∀ (a b : ℝ), a < b → ∀ (u F G : ℝ → ℝ), ContDiffOn ℝ ∞ u (Icc a b) →
    ContDiffOn ℝ ∞ F (Icc a b) →
      ContDiffOn ℝ ∞ G (Icc a b) → (∀ x ∈ Icc a b, δ₀ ≤ |u x|) → (∀ x ∈ Icc a b, |u x| ≤ Q) →
      (∀ x ∈ Icc a b, HasDerivWithinAt u (F x + G x * (u x)⁻¹) (Icc a b) x) →
      Kit.Weight.Bdd PF (fun m ↦ W (m + 1)) n F (Icc a b) →
      Kit.Weight.Bdd PG (fun m ↦ W (m + 1)) n G (Icc a b) →
      Kit.Weight.Bdd R W n u (Icc a b) := by
  induction n with
  | zero =>
    refine ⟨Q, hQ, ?_⟩
    intro W _ hW0 a b _ u F G _ _ _ _ hQu _ _ _ m hm x hx
    rw [Nat.le_zero.1 hm, iteratedDerivWithin_zero]
    exact (hQu x hx).trans (le_mul_of_one_le_right hQ hW0)
  | succ n ih =>
    obtain ⟨Rn, _, hRn⟩ := ih
    obtain ⟨Ri, _, hRi⟩ := fan_weight_inv K Rn δ₀ hδ n
    refine ⟨max Q (PF + 2 ^ n * |K| * PG * Ri), le_max_of_le_left hQ, ?_⟩
    intro W hW hW0 a b hab u F G huC hFC hGC hδu hQu hu' hF hG
    have hK := hW.K_pos
    have hKabs : |K| = K := abs_of_pos hK
    have hWpos : ∀ m, 0 < W m := hW.pos
    have top : ∀ {f : ℝ → ℝ} (k : ℕ), ContDiffOn ℝ ∞ f (Icc a b) →
        ContDiffOn ℝ (k : ℕ∞) f (Icc a b) :=
      fun k h ↦ h.of_le (by exact_mod_cast le_top)
    have hu0 : ∀ x ∈ Icc a b, u x ≠ 0 := fun x hx h ↦ by grind
    have hun : Kit.Weight.Bdd Rn W n u (Icc a b) :=
      hRn W hW hW0 a b hab u F G huC hFC hGC hδu hQu hu'
        (fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddLower hF (Nat.le_succ n))
        (fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddLower hG (Nat.le_succ n))
    have huinv : Kit.Weight.Bdd Ri W n (fun x ↦ (u x)⁻¹) (Icc a b) :=
      hRi W hW hW0 a b hab u huC hδu hun
    have huinvC : ContDiffOn ℝ ∞ (fun x ↦ (u x)⁻¹) (Icc a b) := huC.inv hu0
    have hGu : Kit.Weight.Bdd (2 ^ n * K * Ri * PG) (fun m ↦ W (m + 1)) n
        (fun x ↦ (u x)⁻¹ * G x) (Icc a b) :=
      Kit.Weight.Bdd.mul_shift hab hW (top n huinvC) (top n hGC) huinv
        (fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddLower hG (Nat.le_succ n))
    have hrate : Kit.Weight.Bdd (PF + 2 ^ n * K * Ri * PG) (fun m ↦ W (m + 1)) n
        (fun x ↦ F x + (u x)⁻¹ * G x) (Icc a b) :=
      Kit.Weight.Bdd.add hab (top n hFC) (top n (huinvC.mul hGC))
        (fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddLower hF (Nat.le_succ n)) hGu
    have hu'' : ∀ x ∈ Icc a b, HasDerivWithinAt u (F x + (u x)⁻¹ * G x) (Icc a b) x := fun x hx ↦ by
      grind
    have hmax : PF + 2 ^ n * K * Ri * PG ≤ max Q (PF + 2 ^ n * |K| * PG * Ri) := by grind
    have hrate' : Kit.Weight.Bdd (max Q (PF + 2 ^ n * |K| * PG * Ri)) (fun m ↦ W (m + 1)) n
        (fun x ↦ F x + (u x)⁻¹ * G x)
        (Icc a b) := fun m hm x hx ↦
          (hrate m hm x hx).trans (mul_le_mul_of_nonneg_right hmax (hWpos _).le)
    exact Kit.Weight.Bdd.of_deriv hab hu'' hrate'
      (fun x hx ↦
        (hQu x hx).trans ((le_max_left _ _).trans
          (le_mul_of_one_le_right (hQ.trans (le_max_left _ _)) hW0)))

/-- Near the middle of the core the base velocity at the centre is an explicit multiple of
`ξ₀^⊥`. -/
theorem fanBridge_conjFactor_rows_s_pot_12_aux_c1_baseVelAtSite {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr) (hB : T.BaseOKRing Cn b)
    (s : ℝ) (hs : 0 ≤ s) (hxc : ‖T.xc s‖ < b.ell0 / 2) :
    T.pl.uL 0 s 0 =
      ((g.rad (T.xc s))⁻¹ * (T.pl.Om0 s * g.r₀ / T.pl.base.N0 *
        Real.sin (T.pl.base.N0 * T.basePhaseOff s))) •
      perp (T.pl.xiN 0 s) := by
  have hu := (hB.layer0 s hs).2.1
  simp only at hu
  set ξ : R2 := T.pl.xiN 0 s
  set c : ℝ := T.basePhaseOff s
  set N₀ : ℝ := T.pl.base.N0 with hN₀
  set xc : R2 := T.xc s
  set A : ℝ := T.pl.Om0 s / N₀ ^ 2 * g.r₀ with hA
  have hℓ := b.ell0_pos
  have hN0 : N₀ ≠ 0 := by rw [hN₀]; exact T.pl.base.N0_pos.ne'
  have hδ : 0 < b.ell0 / 2 - ‖xc‖ := by linarith
  have hF1 : ∀ y ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖), Pr.f (b.ell0⁻¹ • y) = 1 := by
    intro y hy
    apply Pr.hf.eq_one
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ, inv_mul_le_iff₀ hℓ]
    have h1 : ‖y‖ ≤ ‖y - xc‖ + ‖xc‖ := by
      have := norm_add_le (y - xc) xc; rwa [sub_add_cancel] at this
    have h2 : ‖y - xc‖ < b.ell0 / 2 - ‖xc‖ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    linarith
  set model : R2 → ℝ := fun y ↦ A * Real.cos (N₀ * (inner ℝ ξ (y - xc) + c))
  have hΨeq : ∀ y ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖),
      (fun y : R2 ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 s) (y - T.xc s) + T.basePhaseOff s)) *
          Pr.f (b.ell0⁻¹ • y)) =ᶠ[𝓝 y] model := by
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    change A * Real.cos (N₀ * (inner ℝ ξ (z - xc) + c)) * Pr.f (b.ell0⁻¹ • z) =
        A * Real.cos (N₀ * (inner ℝ ξ (z - xc) + c))
    rw [hF1 z hz, mul_one]
  have hDmodel : ∀ y : R2, HasFDerivAt model
      ((-(A * N₀ * Real.sin (N₀ * (inner ℝ ξ (y - xc) + c)))) • innerSL ℝ ξ) y := by
    intro y
    have h1 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ (z - xc) + c) (innerSL ℝ ξ) y := by
      have : HasFDerivAt (fun z : R2 ↦ z - xc) (ContinuousLinearMap.id ℝ R2) y :=
        (hasFDerivAt_id y).sub_const xc
      have h := ((innerSL ℝ ξ).hasFDerivAt).comp y this
      simp only [ContinuousLinearMap.comp_id] at h
      exact h.add_const c
    have h2 : HasFDerivAt (fun z : R2 ↦ N₀ * (inner ℝ ξ (z - xc) + c)) (N₀ • innerSL ℝ ξ) y :=
      h1.const_mul N₀
    have h3 := (Real.hasDerivAt_cos (N₀ * (inner ℝ ξ (y - xc) + c))).comp_hasFDerivAt y h2
    have h4 := h3.const_mul A
    refine h4.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hpd : ∀ y ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖), ∀ j : Fin 2,
      pd j (fun y : R2 ↦ T.pl.Om0 s / T.pl.base.N0 ^ 2 * g.r₀ *
        Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 s) (y - T.xc s) + T.basePhaseOff s)) *
          Pr.f (b.ell0⁻¹ • y)) y =
        -(A * N₀ * Real.sin (N₀ * (inner ℝ ξ (y - xc) + c))) * ξ j := by
    intro y hy j
    change fderiv ℝ _ y (e j) = _
    rw [(hΨeq y hy).fderiv_eq, (hDmodel y).fderiv]
    simp only [smul_apply, smul_eq_mul]
    have : (innerSL ℝ ξ) (e j) = ξ j := by
      change inner ℝ ξ (e j) = ξ j
      fin_cases j <;> simp [e, EuclideanSpace.inner_single_right]
    rw [this]
  have h0 : (0 : R2) + xc ∈ Metric.ball xc (b.ell0 / 2 - ‖xc‖) := by
    rw [zero_add]; exact Metric.mem_ball_self hδ
  have h := hu ((0 : R2) + xc)
  rw [add_sub_cancel_right] at h
  rw [h]
  change Ring3D.streamVel g.r₀ _ ((0 : R2) + xc) = _
  unfold Ring3D.streamVel perpGrad
  rw [hpd ((0 : R2) + xc) h0 0, hpd ((0 : R2) + xc) h0 1]
  simp only [sub_self, inner_zero_right, zero_add, perp, smul_add, smul_smul, hA]
  congr 1
  · show _ = _
    congr 1
    simp only [Ring3D.rr]
    field_simp
  · congr 1
    simp only [Ring3D.rr]
    field_simp

/-- Inside a stage the centre velocity is the base velocity plus the weighted layer velocities. -/
theorem fanBridge_conjFactor_rows_s_pot_12_aux_c1_xcDot (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), T.xcDot s = T.pl.uL 0 s 0 + ∑ l ∈ Finset.Icc 1 (k + 1),
      T.cwt l s • T.pl.uL l s 0 := by
  intro s hs
  rw [fanBridge_errG_base_rows_s_cyl_8_aux_xcDot NStar Cr Cg K hK χ₀ hχ η T hT k hk s hs]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l - 1 ≤ k := by have := Finset.mem_Icc.1 hl; omega
  rw [ite_eq_left (show T.pl.tIn l ≤ s from
    (fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono NStar Cr Cg K hK χ₀ hχ η T hT hlk).trans hs.1.le)]

/-- The base phase offset is smooth with derivative `⟨ξ₀, ẋ_c⟩`, and the centre velocity is
smooth. -/
theorem fanBridge_conjFactor_rows_s_pot_12_aux_c1_csmooth (T : Tower.TowerData g κc Pr)
    {T₁ T₂ : ℝ} (h0 : 0 < T₁) (h12 : T₁ < T₂)
    (hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 T₁)) (hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 T₂)) :
    ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 T₁) ∧
    (∀ s ∈ Icc 0 T₁, derivWithin T.basePhaseOff (Icc 0 T₁) s = inner ℝ (T.pl.xiN 0 s) (T.xcDot s)) ∧
    ContDiffOn ℝ ∞ T.xcDot (Icc 0 T₁) := by
  have hU₂ : UniqueDiffOn ℝ (Icc 0 T₂) := uniqueDiffOn_Icc (h0.trans h12)
  have hdx : ContDiffOn ℝ ∞ (derivWithin T.xc (Icc 0 T₂)) (Icc 0 T₂) :=
    ((contDiffOn_infty_iff_derivWithin hU₂).1 hxc).2
  have hveq : ∀ s ∈ Icc 0 T₁, T.xcDot s = derivWithin T.xc (Icc 0 T₂) s := by
    intro s hs
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    show u ∈ Ici 0 ↔ u ∈ Icc 0 T₂
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hv : ContDiffOn ℝ ∞ T.xcDot (Icc 0 T₁) :=
    (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr hveq
  have hξeq : ∀ s, T.pl.xiN 0 s = frameE2 (T.pl.ψ s) := fun s ↦ by simp [Tower.TowerData.xiN]
  have hfr : ContDiffOn ℝ ∞ (fun s ↦ frameE2 (T.pl.ψ s)) (Icc 0 T₁) := by
    unfold frameE2
    exact ((Real.contDiff_sin.comp_contDiffOn hψ).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hψ).smul contDiffOn_const)
  have hξ : ContDiffOn ℝ ∞ (T.pl.xiN 0) (Icc 0 T₁) := hfr.congr fun s _ ↦ hξeq s
  have hg : ContDiffOn ℝ ∞ (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 T₁) := hξ.inner ℝ hv
  obtain ⟨hc, hc'⟩ := fanBridge_errG_base_rows_s_cyl_8_aux_primitive (fun u ↦
      inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) h0 hg
  have hcdef : T.basePhaseOff = fun s ↦ ∫ u in (0 : ℝ)..s, inner ℝ (T.pl.xiN 0 u) (T.xcDot u) := rfl
  exact ⟨hcdef ▸ hc, fun s hs ↦ by rw [hcdef]; exact hc' s hs, hv⟩

/-- Weighted bounds with increasing weights survive shifting the weights by one. -/
theorem fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddShift {F : ℝ} {W : ℕ → ℝ} {n : ℕ}
    {f : ℝ → ℝ} {s : Set ℝ}
    (h : Kit.Weight.Bdd F W n f s) (hF : 0 ≤ F) (hWmono : ∀ m, W m ≤ W (m + 1)) :
    Kit.Weight.Bdd F (fun m ↦ W (m + 1)) n f s :=
  fun m hm x hx ↦ (h m hm x hx).trans (mul_le_mul_of_nonneg_left (hWmono m) hF)

/-- Hypotheses on the base tower over the stage window `(t k, t (k + 1))` that control the site
radius and phase. -/
structure ConjWindowHyps (b : Tower.RingBaseParams g) (T : Tower.TowerData g κc Pr) (k a₁ : ℕ)
    (T₂ aS K Pτ Ccmp PΩ Ru Rq PF PG : ℝ) (Ls Lv : ℕ → ℝ) (w : ℕ → ℝ → R2) : Prop where
  /-- The stage time `t_k` is positive. -/
  h0k : 0 < T.pl.t k
  /-- The window ends before `T₂`. -/
  h12 : T.pl.t (k + 1) < T₂
  /-- The centre is smooth on `[0, T₂]`. -/
  hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 T₂)
  /-- The base phase offset is smooth up to `t_(k+1)`. -/
  hcC : ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 (T.pl.t (k + 1)))
  /-- The base phase offset has derivative `⟨ξ₀, ẋ_c⟩`. -/
  hcd : ∀ s ∈ Icc 0 (T.pl.t (k + 1)),
    derivWithin T.basePhaseOff (Icc 0 (T.pl.t (k + 1))) s = inner ℝ (T.pl.xiN 0 s) (T.xcDot s)
  /-- The centre stays within `ℓ₀ / 2` of the middle of the core. -/
  hcore : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ < b.ell0 / 2
  /-- The fan weights are submultiplicative with constant `K`. -/
  hW : Kit.Weight.SubMult K (fun i ↦ T.pl.Ufan 0 k i)
  /-- The zeroth fan weight is at least 1. -/
  hW0 : 1 ≤ T.pl.Ufan 0 k 0
  /-- The fan weights increase with the order. -/
  hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1)
  /-- The left end `aS` is nonnegative. -/
  haS0 : 0 ≤ aS
  /-- The left end `aS` is before `t_k`. -/
  haS : aS < T.pl.t k
  /-- The base tilt is smooth from `aS`. -/
  hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt 0) (Icc aS (T.pl.t (k + 1)))
  /-- The tilt row constant is nonnegative. -/
  hPτ : 0 ≤ Pτ
  /-- The time rows of the base tilt, with constant `Pτ`. -/
  hτrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
    |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) x| ≤ Pτ * T.pl.Ufan 0 k i
  /-- The site row bases `Ls` are nonnegative. -/
  hLs0 : ∀ l, 0 ≤ Ls l
  /-- The site row sizes `Lv` are nonnegative. -/
  hLv0 : ∀ l, 0 ≤ Lv l
  /-- The weighted layer velocities `w l` at the centre are smooth. -/
  hvC : ∀ l ∈ Finset.Icc 1 (k + 1), ContDiffOn ℝ ∞ (w l) (Icc 0 (T.pl.t (k + 1)))
  /-- Their time rows `Ls^j Lv`. -/
  hvrow : ∀ l ∈ Finset.Icc 1 (k + 1), ∀ j ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
    ‖iteratedDerivWithin j (w l) (Ici 0) x‖ ≤ Ls l ^ j * Lv l
  /-- The centre velocity is the base velocity plus the weighted layer velocities. -/
  hxcDot : ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), T.xcDot s =
        T.pl.uL 0 s 0 + ∑ l ∈ Finset.Icc 1 (k + 1), w l s
  /-- The comparison constant is nonnegative. -/
  hCcmp0 : 0 ≤ Ccmp
  /-- Comparison of the summed layer rows with the fan weights. -/
  hcmp : ∀ m ≤ a₁, T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 (k + 1), Ls l ^ m * Lv l ≤
        Ccmp * T.pl.Ufan 0 k m
  /-- `|N₀ c₀| ≤ 1` for the base phase offset. -/
  hc0 : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.base.N0 * T.basePhaseOff s| ≤ 1
  /-- The base frequency is positive. -/
  hN0 : 0 < T.pl.base.N0
  /-- The base rotation rate is smooth from `aS`. -/
  hOmC : ContDiffOn ℝ ∞ (T.pl.Omega 0) (Icc aS (T.pl.t (k + 1)))
  /-- The rotation row constant is nonnegative. -/
  hPΩ : 0 ≤ PΩ
  /-- The time rows of the base rotation rate, with constant `PΩ`. -/
  hOmrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
    |iteratedDerivWithin i (T.pl.Omega 0) (Ici 0) x| ≤ PΩ * T.pl.Ufan 0 k i
  /-- `PF` dominates the forcing rows of the radial coordinate equation. -/
  hPF : T.pl.base.N0⁻¹ * ((a₁ + 1) * Ccmp) ≤ PF
  /-- `PG` dominates the coefficient rows of the radial coordinate equation. -/
  hPG : 2 ^ a₁ * K * (2 ^ a₁ * K * (|g.r₀ / T.pl.base.N0| * PΩ) *
      ((1 + (2 ^ a₁ * K * (Pτ * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
        2 ^ a₁ * K * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) *
        (((1 + (2 ^ a₁ * K * (Pτ * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * K * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) *
            ((a₁ + 1) * Ccmp)) + 1) *
          (2 ^ a₁ * K *
            ((1 + (2 ^ a₁ * K * (Pτ * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
            2 ^ a₁ * K * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) ^
              2 + 1) + 1) ^ a₁))) *
      (Pτ * ((Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁)) ≤ PG
  /-- `Ru` is nonnegative. -/
  hRu0 : 0 ≤ Ru
  /-- Solutions of `u' = F + G / u` with the rows `PF`, `PG` have rows `Ru`. -/
  hRu : ∀ (a' b' : ℝ), a' < b' → ∀ (u F G : ℝ → ℝ), ContDiffOn ℝ ∞ u (Icc a' b') →
        ContDiffOn ℝ ∞ F (Icc a' b') →
    ContDiffOn ℝ ∞ G (Icc a' b') → (∀ x ∈ Icc a' b', g.r₀ / 2 ≤ |u x|) →
        (∀ x ∈ Icc a' b', |u x| ≤ 2 * g.r₀) →
    (∀ x ∈ Icc a' b', HasDerivWithinAt u (F x + G x * (u x)⁻¹) (Icc a' b') x) →
    Kit.Weight.Bdd PF (fun m ↦ T.pl.Ufan 0 k (m + 1)) a₁ F (Icc a' b') →
    Kit.Weight.Bdd PG (fun m ↦ T.pl.Ufan 0 k (m + 1)) a₁ G (Icc a' b') →
    Kit.Weight.Bdd Ru (fun i ↦ T.pl.Ufan 0 k i) a₁ u (Icc a' b')
  /-- `Rq` is nonnegative. -/
  hRq0 : 0 ≤ Rq
  /-- Reciprocals of functions with rows `Ru` bounded below by `r₀ / 2` have rows `Rq`. -/
  hRq : ∀ (a' b' : ℝ), a' < b' → ∀ (u : ℝ → ℝ), ContDiffOn ℝ ∞ u (Icc a' b') →
        (∀ x ∈ Icc a' b', g.r₀ / 2 ≤ |u x|) →
    Kit.Weight.Bdd Ru (fun i ↦ T.pl.Ufan 0 k i) a₁ u (Icc a' b') →
    Kit.Weight.Bdd Rq (fun i ↦ T.pl.Ufan 0 k i) a₁ (fun x ↦ (u x)⁻¹) (Icc a' b')

/-- On each window inside the stage, the phase `N₀ * c` and the site radius `u` satisfy their row
bounds. -/
theorem conjWindow_rows {Cn : ℝ → ℝ} (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b) {k a₁ : ℕ}
    {T₂ aS K Pτ Ccmp PΩ Ru Rq PF PG : ℝ} {Ls Lv : ℕ → ℝ} {w : ℕ → ℝ → R2}
    (H : ConjWindowHyps b T k a₁ T₂ aS K Pτ Ccmp PΩ Ru Rq PF PG Ls Lv w) :
    let cτ : ℝ := (Pτ + 1) * (2 ^ a₁ * K * (Pτ ^ 2 + 1) + 1) ^ a₁
    let P : ℝ := 1 + (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp)
    ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      (∃ rate : ℝ → ℝ, ContDiffOn ℝ ∞ rate (Icc a' b') ∧
        (∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ T.pl.base.N0 * T.basePhaseOff s)
          (rate s) (Icc a' b') s) ∧
        Kit.Weight.Bdd (P - 1) (fun m ↦ T.pl.Ufan 0 k (m + 1)) a₁ rate (Icc a' b')) ∧
      (∃ F Gf : ℝ → ℝ, ContDiffOn ℝ ∞ F (Icc a' b') ∧ ContDiffOn ℝ ∞ Gf (Icc a' b') ∧
        (∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ g.rad (T.xc s))
          (F s + Gf s * (g.rad (T.xc s))⁻¹) (Icc a' b') s) ∧
        Kit.Weight.Bdd PF (fun m ↦ T.pl.Ufan 0 k (m + 1)) a₁ F (Icc a' b') ∧
        Kit.Weight.Bdd PG (fun m ↦ T.pl.Ufan 0 k (m + 1)) a₁ Gf (Icc a' b')) ∧
      ContDiffOn ℝ ∞ (fun s ↦ (g.rad (T.xc s))⁻¹) (Icc a' b') ∧
      Kit.Weight.Bdd Rq (fun i ↦ T.pl.Ufan 0 k i) a₁ (fun s ↦ (g.rad (T.xc s))⁻¹) (Icc a' b') := by
  obtain ⟨h0k, h12, hxc, hcC, hcd, hcore, hW, hW0, hWmono, haS0, haS, hτC, hPτ, hτrow, hLs0,
      hLv0, hvC, hvrow,
    hxcDot, hCcmp0, hcmp, hc0, hN0, hOmC, hPΩ, hOmrow, hPF, hPG, -, hRu, -, hRq⟩ := H
  intro cτ P a' b' hka hab hbk
  set cP : ℝ := (P + 1) * (2 ^ a₁ * K * (P ^ 2 + 1) + 1) ^ a₁
  set W : ℕ → ℝ := fun i ↦ T.pl.Ufan 0 k i
  set N₀ : ℝ := T.pl.base.N0
  set c : ℝ → ℝ := T.basePhaseOff
  set τ : ℝ → ℝ := T.pl.tauTilt 0
  have hKpos := hW.K_pos
  have hWpos : ∀ m, 0 < W m := fun m ↦ hW.pos m
  have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hWpos m).le
  have hr0 := g.r₀_pos
  have hP1 : 1 ≤ P := by
    change 1 ≤ 1 + (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp)
    have : 0 ≤ (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp) := by positivity
    linarith
  have hPpos : 0 ≤ P := zero_le_one.trans hP1
  have hξn : ∀ s, ‖T.pl.xiN 0 s‖ = 1 := fun s ↦ by
    simp only [Tower.TowerData.xiN, ↓reduceIte];
        exact TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hξne : ∀ s, T.pl.xiN 0 s ≠ 0 := fun s h0 ↦ by
    have h1 := hξn s; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hframe : ∀ s, T.pl.xiN 0 s = (-Real.sin (τ s)) • (e 0 : R2) + Real.cos (τ s) • (e 1 : R2) :=
    fun s ↦ by
    have h := (fan_frame T.pl 0 0 s (hξne s) (hξne s) 0).1
    rw [unitVec, hξn s, div_one, one_smul] at h
    exact h
  set u : ℝ → ℝ := fun s ↦ g.rad (T.xc s)
  have hueq : u = fun s ↦ g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xc s) := by
    funext s; rfl
  have huC0 : ContDiffOn ℝ ∞ u (Icc 0 T₂) := by
    rw [hueq]; exact contDiffOn_const.add
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxc)
  have hubnd : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), g.r₀ / 2 ≤ |u s| ∧ |u s| ≤ 2 * g.r₀ := by
    intro s hs
    have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
      have := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖T.xc s‖ < g.r₀ / 2 := by
      have := hcore s hs; have := b.ell0_le; have := g.R₀_le; have := b.ell0_pos; linarith
    have h3 := abs_le.mp (h1.trans h2.le)
    have hu : u s = g.r₀ + T.xc s 1 := rfl
    rw [hu, abs_of_pos (by linarith)]
    constructor <;> linarith
  have hu0 : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), u s ≠ 0 := fun s hs h ↦ by grind
  have hOmeq : ∀ s, T.pl.Omega 0 s = T.pl.Om0 s := fun s ↦ by simp [Tower.TowerData.Omega]
  have hsubS : Icc aS (T.pl.t (k + 1)) ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc haS0 le_rfl
  have hsub2 : Icc 0 (T.pl.t (k + 1)) ⊆ Icc 0 T₂ := Icc_subset_Icc le_rfl h12.le
  have huCS : ContDiffOn ℝ ∞ u (Icc aS (T.pl.t (k + 1))) := huC0.mono (hsubS.trans hsub2)
  have hcCS : ContDiffOn ℝ ∞ c (Icc aS (T.pl.t (k + 1))) := hcC.mono hsubS
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (τ s)) (Icc aS (T.pl.t (k + 1))) :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (τ s)) (Icc aS (T.pl.t (k + 1))) :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hsinNC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (N₀ * c s)) (Icc aS (T.pl.t (k + 1))) :=
    Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hcCS)
  set G : ℕ → ℝ := fun l ↦ ∑ m ∈ Finset.range (a₁ + 1), Ls l ^ m * Lv l / W (m + 1) with hGdef
  have hG0 : ∀ l, 0 ≤ G l := fun l ↦ Finset.sum_nonneg fun m _ ↦
    div_nonneg (mul_nonneg (pow_nonneg (hLs0 l) _) (hLv0 l)) (hWpos _).le
  have hGsum : N₀ * ∑ l ∈ Finset.Icc 1 (k + 1), G l ≤ (a₁ + 1) * Ccmp := by
    rw [Finset.mul_sum]
    have hswap : ∑ l ∈ Finset.Icc 1 (k + 1), N₀ * G l =
        ∑ m ∈ Finset.range (a₁ + 1), (N₀ * ∑ l ∈ Finset.Icc 1 (k + 1), Ls l ^ m * Lv l) /
          W (m + 1) := by
      simp only [hGdef, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hswap]
    calc ∑ m ∈ Finset.range (a₁ + 1), (N₀ * ∑ l ∈ Finset.Icc 1 (k + 1), Ls l ^ m * Lv l) / W (m + 1)
        ≤ ∑ _ ∈ Finset.range (a₁ + 1), Ccmp := by
          apply Finset.sum_le_sum
          intro m hm
          have hm' : m ≤ a₁ := by have := Finset.mem_range.1 hm; omega
          rw [div_le_iff₀ (hWpos _)]
          exact (hcmp m hm').trans (mul_le_mul_of_nonneg_left (hWmono m) hCcmp0)
      _ = (a₁ + 1) * Ccmp := by simp
  have hGsum' : ∑ l ∈ Finset.Icc 1 (k + 1), G l ≤ PF := by
    have h1 : ∑ l ∈ Finset.Icc 1 (k + 1), G l ≤ N₀⁻¹ * ((a₁ + 1) * Ccmp) := by
      rw [le_inv_mul_iff₀' hN0]; linarith
    exact h1.trans hPF
  have hGsumN : |N₀| * ∑ l ∈ Finset.Icc 1 (k + 1), G l ≤ (a₁ + 1) * Ccmp := by
    rw [abs_of_pos hN0]; exact hGsum
  have hJsub : Icc a' b' ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc (h0k.le.trans hka.le) hbk.le
  have hJsubS : Icc a' b' ⊆ Icc aS (T.pl.t (k + 1)) := Icc_subset_Icc (haS.le.trans hka.le) hbk.le
  have hJo : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := fun s hs ↦
    ⟨lt_of_lt_of_le hka hs.1, lt_of_le_of_lt hs.2 hbk⟩
  have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (a₁ : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have hτJ : Kit.Weight.Bdd Pτ W a₁ τ (Icc a' b') :=
    fan_kit_aux_read hτC haS0 (haS.trans hka) hab hbk (fun i hi x hx ↦ hτrow i hi x (hJo x hx))
  have hOmJ : Kit.Weight.Bdd PΩ W a₁ (T.pl.Omega 0) (Icc a' b') :=
    fan_kit_aux_read hOmC haS0 (haS.trans hka) hab hbk (fun i hi x hx ↦ hOmrow i hi x (hJo x hx))
  obtain ⟨hsinτ, hcosτ⟩ := fan_kit_aux_sincos hab hW hW0 (hτC.mono hJsubS) hPτ a₁ hτJ
  set v : ℕ → ℝ → R2 := w
  have hvJ : ∀ l ∈ Finset.Icc 1 (k + 1),
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ v l s i) (Icc a' b')) ∧
      ∀ i : Fin 2, Kit.Weight.Bdd (G l) (fun m ↦ W (m + 1)) a₁ (fun s ↦ v l s i) (Icc a' b') :=
    fun l hl ↦ fanBridge_errG_base_rows_s_cyl_8_aux_vrows hWpos le_rfl (h0k.trans hka) hab hbk
      (hLs0 l) (hLv0 l)
      (v l) (hvC l hl) (fun j hj x hx ↦ hvrow l hl j hj x (hJo x hx))
  have hbase : ∀ s ∈ Icc a' b', T.pl.uL 0 s 0 =
      ((u s)⁻¹ * (T.pl.Om0 s * g.r₀ / N₀ * Real.sin (N₀ * c s))) • perp (T.pl.xiN 0 s) := fun s hs ↦
    fanBridge_conjFactor_rows_s_pot_12_aux_c1_baseVelAtSite T hB s (hJsub hs).1 (hcore s (hJsub hs))
  set rate : ℝ → ℝ := fun s ↦ N₀ * ∑ l ∈ Finset.Icc 1 (k + 1),
      (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1)
  have hc' : ∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ N₀ * c s) (rate s) (Icc a' b') s := by
    intro s hs
    have hsI : s ∈ Icc 0 (T.pl.t (k + 1)) := hJsub hs
    have hd : HasDerivWithinAt c (inner ℝ (T.pl.xiN 0 s) (T.xcDot s))
        (Icc 0 (T.pl.t (k + 1))) s := by
      have h := ((hcC.differentiableOn (by simp)) s hsI).hasDerivWithinAt
      rwa [hcd s hsI] at h
    have hperp0 : inner ℝ (T.pl.xiN 0 s) (T.pl.uL 0 s 0) = 0 := by
      rw [hbase s hs, inner_smul_right]
      have : inner ℝ (T.pl.xiN 0 s) (perp (T.pl.xiN 0 s)) = 0 := by
        rw [hframe s]; simp [perp, e, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right,
          EuclideanSpace.inner_single_right]; ring
      rw [this, mul_zero]
    have hval : inner ℝ (T.pl.xiN 0 s) (T.xcDot s) =
        ∑ l ∈ Finset.Icc 1 (k + 1), (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1) := by
      rw [hxcDot s (hJo s hs), inner_add_right, hperp0, zero_add, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hframe s, inner_add_left, inner_smul_left, inner_smul_left]
      simp [e, EuclideanSpace.inner_single_left]
    rw [hval] at hd
    exact (hd.mono hJsub).const_mul N₀
  have h0J : ∀ s ∈ Icc a' b', |N₀ * c s| ≤ 1 := fun s hs ↦ hc0 s (hJsub hs)
  have hterm : ∀ l ∈ Finset.Icc 1 (k + 1),
      ContDiffOn ℝ ∞ (fun s ↦ -Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1) (Icc a' b') ∧
      Kit.Weight.Bdd (2 ^ a₁ * K * (Pτ * cτ) * G l + 2 ^ a₁ * K * cτ * G l) (fun m ↦ W (m + 1)) a₁
        (fun s ↦ -Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1) (Icc a' b') := by
    intro l hl
    have hnsin : Kit.Weight.Bdd (Pτ * cτ) W a₁ (fun s ↦ -Real.sin (τ s)) (Icc a' b') := by
      have h := Kit.Weight.Bdd.const_mul hab (-1) (top (hsinC.mono hJsubS)) hsinτ
      simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
      exact h
    have h1 := Kit.Weight.Bdd.mul_shift hab hW (top (hsinC.mono hJsubS).neg) (top ((hvJ l hl).1 0))
        hnsin ((hvJ l hl).2 0)
    have h2 := Kit.Weight.Bdd.mul_shift hab hW (top (hcosC.mono hJsubS)) (top ((hvJ l hl).1 1))
        hcosτ ((hvJ l hl).2 1)
    exact ⟨((hsinC.mono hJsubS).neg.mul ((hvJ l hl).1 0)).add
        ((hcosC.mono hJsubS).mul ((hvJ l hl).1 1)),
      Kit.Weight.Bdd.add hab (top (((hsinC.mono hJsubS).neg.mul ((hvJ l hl).1 0))))
        (top ((hcosC.mono hJsubS).mul ((hvJ l hl).1 1))) h1 h2⟩
  have hsum := fan_kit_aux_sum hab (Finset.Icc 1 (k + 1)) (fun l s ↦
      -Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1)
    (fun l ↦ 2 ^ a₁ * K * (Pτ * cτ) * G l + 2 ^ a₁ * K * cτ * G l) (fun l hl ↦ (hterm l hl).1)
      (fun l hl ↦ (hterm l hl).2)
  have hsumC : ContDiffOn ℝ ∞ (fun s ↦ ∑ l ∈ Finset.Icc 1 (k + 1),
      (-Real.sin (τ s) * v l s 0 + Real.cos (τ s) * v l s 1))
      (Icc a' b') := ContDiffOn.sum fun l hl ↦ (hterm l hl).1
  have hrate0 := Kit.Weight.Bdd.const_mul hab N₀ (top hsumC) hsum
  have hsumEq : ∑ l ∈ Finset.Icc 1 (k + 1), (2 ^ a₁ * K * (Pτ * cτ) * G l + 2 ^ a₁ * K * cτ * G l) =
      (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ∑ l ∈ Finset.Icc 1 (k + 1), G l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hrateP : |N₀| * ∑ l ∈ Finset.Icc 1 (k + 1),
      (2 ^ a₁ * K * (Pτ * cτ) * G l + 2 ^ a₁ * K * cτ * G l) ≤ P - 1 := by
    rw [hsumEq]
    change _ ≤ 1 + (2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ) * ((a₁ + 1) * Ccmp) - 1
    have hcc : 0 ≤ 2 ^ a₁ * K * (Pτ * cτ) + 2 ^ a₁ * K * cτ := by positivity
    have := mul_le_mul_of_nonneg_left hGsumN hcc
    nlinarith [this, abs_nonneg N₀,
        Finset.sum_nonneg (fun l (_ : l ∈ Finset.Icc 1 (k + 1)) ↦ hG0 l)]
  have hrate : Kit.Weight.Bdd (P - 1) (fun m ↦ W (m + 1)) a₁ rate (Icc a' b') :=
    fun m hm x hx ↦ (hrate0 m hm x hx).trans (mul_le_mul_of_nonneg_right hrateP (hWnn _))
  set F : ℝ → ℝ := fun s ↦ ∑ l ∈ Finset.Icc 1 (k + 1), v l s 1
  set Gf : ℝ → ℝ := fun s ↦
      (T.pl.Omega 0 s * (g.r₀ / N₀) * Real.sin (N₀ * c s)) * -Real.sin (τ s) with hGfdef
  have hFC : ContDiffOn ℝ ∞ F (Icc a' b') := ContDiffOn.sum fun l hl ↦ (hvJ l hl).1 1
  have hGfC : ContDiffOn ℝ ∞ Gf (Icc a' b') :=
    (((hOmC.mono hJsubS).mul contDiffOn_const).mul (hsinNC.mono hJsubS)).mul (hsinC.mono hJsubS).neg
  have huJC : ContDiffOn ℝ ∞ u (Icc a' b') := huCS.mono hJsubS
  have hu' : ∀ s ∈ Icc a' b', HasDerivWithinAt u (F s + Gf s * (u s)⁻¹) (Icc a' b') s := by
    intro s hs
    have hsI : s ∈ Icc 0 (T.pl.t (k + 1)) := hJsub hs
    have hs2 : s ∈ Icc 0 T₂ := hsub2 hsI
    have hdx : HasDerivWithinAt T.xc (T.xcDot s) (Ici 0) s := by
      have hd := ((hxc.differentiableOn (by simp)) s hs2).hasDerivWithinAt
      have hev : Icc 0 T₂ =ᶠ[𝓝 s] Ici 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hsI.2 h12)] with w hw
        apply propext
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hw).le⟩⟩
      have hd' := hd.congr_set hev
      have : derivWithin T.xc (Icc 0 T₂) s = T.xcDot s := by
        change _ = derivWithin T.xc (Ici 0) s
        exact derivWithin_congr_set hev
      rwa [this] at hd'
    have hdu : HasDerivWithinAt u ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xcDot s))
        (Icc a' b') s := by
      have hJI : Icc a' b' ⊆ Ici (0 : ℝ) := fun w hw ↦ (h0k.le.trans hka.le).trans hw.1
      have h :=
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s
            (hdx.mono hJI))
      rw [hueq]
      exact h.const_add _
    have hval : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xcDot s) =
        F s + Gf s * (u s)⁻¹ := by
      change (T.xcDot s) 1 = _
      rw [hxcDot s (hJo s hs), PiLp.add_apply, hbase s hs, hframe s]
      have hS : (∑ l ∈ Finset.Icc 1 (k + 1), w l s) (1 : Fin 2) = F s := by cas
      rw [hS]
      simp only [hGfdef, hOmeq]
      simp [perp, e]; ring
    rw [hval] at hdu
    exact hdu
  have hFrows : Kit.Weight.Bdd PF (fun m ↦ W (m + 1)) a₁ F (Icc a' b') := by
    have h := fan_kit_aux_sum hab (Finset.Icc 1 (k + 1)) (fun l s ↦ v l s 1) G
        (fun l hl ↦ (hvJ l hl).1 1)
      (fun l hl ↦ (hvJ l hl).2 1)
    exact fun m hm x hx ↦ (h m hm x hx).trans (mul_le_mul_of_nonneg_right hGsum' (hWnn _))
  have hcN : Kit.Weight.Bdd P W (a₁ + 1) (fun s ↦ N₀ * c s) (Icc a' b') :=
    Kit.Weight.Bdd.of_deriv hab hc'
      (fun m hm x hx ↦ (hrate m hm x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (hWnn _)))
      (fun s hs ↦ (h0J s hs).trans ((le_mul_of_one_le_right zero_le_one hW0).trans
        (mul_le_mul_of_nonneg_right hP1 (hWnn 0))))
  have hcNa : Kit.Weight.Bdd P W a₁ (fun s ↦ N₀ * c s) (Icc a' b') :=
    hcN.mono (Nat.le_succ a₁) le_rfl hW
  have hcNC : ContDiffOn ℝ ∞ (fun s ↦ N₀ * c s) (Icc a' b') :=
    contDiffOn_const.mul (hcCS.mono hJsubS)
  obtain ⟨hsinN, -⟩ := fan_kit_aux_sincos hab hW hW0 hcNC hPpos a₁ hcNa
  have hGfrowsW :
      Kit.Weight.Bdd (2 ^ a₁ * K * (2 ^ a₁ * K * (|g.r₀ / N₀| * PΩ) * (P * cP)) * (Pτ * cτ)) W a₁ Gf
      (Icc a' b') := by
    have h1 := Kit.Weight.Bdd.const_mul hab (g.r₀ / N₀) (top (hOmC.mono hJsubS)) hOmJ
    have h1C : ContDiffOn ℝ ∞ (fun s ↦ g.r₀ / N₀ * T.pl.Omega 0 s) (Icc a' b') :=
      contDiffOn_const.mul (hOmC.mono hJsubS)
    have h2 := Kit.Weight.Bdd.mul hab hW (top h1C) (top (hsinNC.mono hJsubS)) h1 hsinN
    have hnsin : Kit.Weight.Bdd (Pτ * cτ) W a₁ (fun s ↦ -Real.sin (τ s)) (Icc a' b') := by
      have h := Kit.Weight.Bdd.const_mul hab (-1) (top (hsinC.mono hJsubS)) hsinτ
      simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
      exact h
    have h3 := Kit.Weight.Bdd.mul hab hW (top (h1C.mul (hsinNC.mono hJsubS)))
        (top (hsinC.mono hJsubS).neg) h2 hnsin
    have hfe : Gf = fun s ↦ g.r₀ / N₀ * T.pl.Omega 0 s * Real.sin (N₀ * c s) * -Real.sin (τ s) := by
      funext s; simp only [hGfdef]; ring
    rw [hfe]; exact h3
  have hGfrows : Kit.Weight.Bdd PG (fun m ↦ W (m + 1)) a₁ Gf (Icc a' b') :=
    fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddShift
      (fun m hm x hx ↦ (hGfrowsW m hm x hx).trans (mul_le_mul_of_nonneg_right hPG (hWnn _)))
      ((show (0 : ℝ) ≤ _ from by positivity).trans hPG) hWmono
  have huJ : Kit.Weight.Bdd Ru W a₁ u (Icc a' b') :=
    hRu a' b' hab u F Gf huJC hFC hGfC (fun s hs ↦ (hubnd s (hJsub hs)).1) (fun s hs ↦
      (hubnd s (hJsub hs)).2) hu'
      hFrows hGfrows
  have huinvJ : Kit.Weight.Bdd Rq W a₁ (fun s ↦ (u s)⁻¹) (Icc a' b') :=
    hRq a' b' hab u huJC (fun s hs ↦ (hubnd s (hJsub hs)).1) huJ
  have hrateC : ContDiffOn ℝ ∞ rate (Icc a' b') := contDiffOn_const.mul hsumC
  exact ⟨⟨rate, hrateC, hc', hrate⟩, ⟨F, Gf, hFC, hGfC, hu', hFrows, hGfrows⟩,
    huJC.inv fun s hs ↦ hu0 s (hJsub hs), huinvJ⟩

end SolutionConstruction
end Ring
end EulerBlowup
