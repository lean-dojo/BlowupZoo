/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.FanRing.ErrVBase
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.SolutionConstruction.LayerRows.FanRows.GeneratorRows

/-!
# The base site rows

The velocity, gradient and shear rows at the base site that `siteRows_of_nodeRows_ring` starts
from: weighted rows of the base velocity at the centre
(`siteRows_of_nodeRows_ring_s_cyl_1_aux_baseSiteVelRows`), of the entries of the base site velocity
gradient (`siteRows_of_nodeRows_ring_s_cyl_1_aux_baseSiteGradRows`) and of the entries of the shear
map of each layer (`siteRows_of_nodeRows_ring_s_cyl_1_aux_shearRows`). The generator rows from the
fan bounds, the Hadamard rows and the power comparisons are in
`EulerBlowup.SolutionConstruction.LayerRows.FanRows.GeneratorRows`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Bounds on derivatives within `[0, ∞)` transfer to derivatives within a subinterval. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_1_aux_readV {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {f : ℝ → F} {a₀ b₀ a b X : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ∞ f (Icc a₀ b₀)) (h₀ : 0 ≤ a₀) (ha : a₀ < a) (hab : a < b) (hb : b < b₀)
    (hrow : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a b, ‖iteratedDerivWithin i f (Ici 0) x‖ ≤ X) :
    ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a b, ‖iteratedDerivWithin i f (Icc a b) x‖ ≤ X := by
  intro i hi1 hi x hx
  have hev : Icc a₀ b₀ =ᶠ[nhds x] Ici 0 := by
    have h1 : Ioo a₀ b₀ ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (h₀.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  rw [iteratedDerivWithin_Icc_subset hab ha.le hb.le hf hx, iteratedDerivWithin_congr_set hev]
  exact hrow i hi1 hi x hx

/-- Weighted rows of the base site quantities on a stage window. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_1_aux_stage {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (k n : ℕ) {T₂ K Ψ X Q S ε Rq : ℝ}
    (h0k : 0 < T.pl.t k) (h12 : T.pl.t (k + 1) < T₂)
    (hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1)))) (hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 T₂))
    (hcC : ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 (T.pl.t (k + 1))))
    (hcore : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ < b.ell0 / 2)
    (hW : Kit.Weight.SubMult K (fun i ↦ T.pl.Ufan 0 k i)) (hW0 : 1 ≤ T.pl.Ufan 0 k 0)
    (hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1))
    (hΨ0 : 0 ≤ Ψ) (hψrow : ∀ i ≤ n, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i T.pl.ψ (Ici 0) x| ≤ Ψ)
    (hX0 : 0 ≤ X) (hxcrow : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin i T.xc (Ici 0) x‖ ≤ X)
    (hQ0 : 0 ≤ Q) (hOmle : ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), |T.pl.Om0 s| ≤ Q)
    (hS0 : 0 ≤ S) (hε0 : 0 ≤ ε)
    (hc0 : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.base.N0 * T.basePhaseOff s| ≤ S * ε)
    (hrate : ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) → ∃ rate : ℝ → ℝ,
      ContDiffOn ℝ ∞ rate (Icc a' b') ∧
      (∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ T.pl.base.N0 * T.basePhaseOff s)
        (rate s) (Icc a' b') s) ∧
      Kit.Weight.Bdd (S * ε) (fun m ↦ T.pl.Ufan 0 k (m + 1)) n rate (Icc a' b'))
    (hRq : ∀ (a' b' : ℝ), a' < b' → ∀ (u : ℝ → ℝ), ContDiffOn ℝ ∞ u (Icc a' b') →
      (∀ x ∈ Icc a' b', g.r₀ / 2 ≤ |u x|) →
      Kit.Weight.Bdd (2 * g.r₀ + X) (fun i ↦ T.pl.Ufan 0 k i) n u (Icc a' b') →
      Kit.Weight.Bdd Rq (fun i ↦ T.pl.Ufan 0 k i) n (fun x ↦ (u x)⁻¹) (Icc a' b')) :
    let cΨ : ℝ := (Ψ + 1) * (2 ^ n * K * (Ψ ^ 2 + 1) + 1) ^ n
    let PΩ : ℝ := max Q (|κc * T.pl.base.A0| * (Ψ * cΨ))
    let Sε : ℝ := S * ε
    let cS : ℝ := (Sε + 1) * (2 ^ n * K * (Sε ^ 2 + 1) + 1) ^ n
    let Φ : ℝ := |g.r₀ / T.pl.base.N0| * (2 ^ n * K * Rq * PΩ)
    let B : ℝ := 2 ^ n * K * (2 ^ n * K * Φ * (Sε * cS)) * ((Ψ + 1) * cΨ)
    ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s 0 c) (Icc a' b') ∧
      Kit.Weight.Bdd B (fun i ↦ T.pl.Ufan 0 k i) n (fun s ↦ T.pl.uL 0 s 0 c) (Icc a' b') := by
  intro cΨ PΩ Sε cS Φ B a' b' hka hab hbk c
  set W : ℕ → ℝ := fun i ↦ T.pl.Ufan 0 k i
  set N₀ : ℝ := T.pl.base.N0 with hN₀
  set cc : ℝ → ℝ := T.basePhaseOff with hccdef
  have hKpos := hW.K_pos
  have hWpos : ∀ m, 0 < W m := fun m ↦ hW.pos m
  have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hWpos m).le
  have hW1 : ∀ m, 1 ≤ W m := fun m ↦ by
    induction m with
    | zero => exact hW0
    | succ m ih => exact ih.trans (hWmono m)
  have hr0 := g.r₀_pos
  have hJsub : Icc a' b' ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc (h0k.le.trans hka.le) hbk.le
  have hJk : Icc a' b' ⊆ Icc (T.pl.t k) (T.pl.t (k + 1)) := Icc_subset_Icc hka.le hbk.le
  have hJo : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := fun s hs ↦
    ⟨lt_of_lt_of_le hka hs.1, lt_of_le_of_lt hs.2 hbk⟩
  have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (n : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have hψJC : ContDiffOn ℝ ∞ T.pl.ψ (Icc a' b') := hψ.mono hJsub
  have hψJ : Kit.Weight.Bdd Ψ W n T.pl.ψ (Icc a' b') :=
    fan_kit_aux_read hψ le_rfl (h0k.trans hka) hab hbk (fun i hi x hx ↦
      (hψrow i hi x (hJo x hx)).trans (le_mul_of_one_le_right hΨ0 (hW1 i)))
  obtain ⟨hsinψ, hcosψ⟩ := fan_kit_aux_sincos hab hW hW0 hψJC hΨ0 n hψJ
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.ψ s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hψJC
  have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.pl.ψ s)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hψJC
  have hOmDer : ∀ s ∈ Ioo (0 : ℝ) (T.pl.t (k + 1)),
      HasDerivAt T.pl.Om0 (κc * T.pl.base.A0 * Real.sin (T.pl.ψ s)) s := by
    intro s hs
    have hfun : T.pl.Om0 = fun u ↦ κc * T.pl.base.A0 * ∫ τ in (0 : ℝ)..u, Real.sin (T.pl.ψ τ) := by
      rfl
    rw [hfun]
    have hc : ContinuousOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (Icc 0 (T.pl.t (k + 1))) :=
      Real.continuous_sin.comp_continuousOn hψ.continuousOn
    have hint : IntervalIntegrable (fun τ ↦ Real.sin (T.pl.ψ τ)) volume 0 s :=
      (hc.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hca : ContinuousAt (fun τ ↦ Real.sin (T.pl.ψ τ)) s :=
      hc.continuousAt (Icc_mem_nhds hs.1 hs.2)
    exact (intervalIntegral.integral_hasDerivAt_right hint
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs) hca).const_mul _
  have hOmC : ContDiffOn ℝ ∞ T.pl.Om0 (Icc a' b') := by
    have hd : ∀ s ∈ Icc a' b', HasDerivWithinAt T.pl.Om0 (κc * T.pl.base.A0 * Real.sin (T.pl.ψ s))
        (Icc a' b') s :=
      fun s hs ↦ (hOmDer s ⟨h0k.trans (hJo s hs).1, (hJo s hs).2⟩).hasDerivWithinAt
    have hderiv : ContDiffOn ℝ ∞ (fun s ↦ κc * T.pl.base.A0 * Real.sin (T.pl.ψ s)) (Icc a' b') :=
      contDiffOn_const.mul hsinC
    refine (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).2 ⟨fun s hs ↦
        (hd s hs).differentiableWithinAt, ?_⟩
    exact hderiv.congr fun s hs ↦ (hd s hs).derivWithin (uniqueDiffOn_Icc hab s hs)
  have hOmJ : Kit.Weight.Bdd PΩ W (n + 1) T.pl.Om0 (Icc a' b') := by
    have hr := Kit.Weight.Bdd.const_mul hab (κc * T.pl.base.A0) (top hsinC) hsinψ
    have hr' : Kit.Weight.Bdd PΩ (fun i ↦ W (i + 1)) n (fun s ↦
        κc * T.pl.base.A0 * Real.sin (T.pl.ψ s)) (Icc a' b') :=
      fanBridge_conjFactor_rows_s_pot_12_aux_c1_bddShift (fun m hm x hx ↦ (hr m hm x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hWnn m))) (hQ0.trans
          (le_max_left _ _)) hWmono
    exact Kit.Weight.Bdd.of_deriv hab (fun s hs ↦
        (hOmDer s ⟨h0k.trans (hJo s hs).1, (hJo s hs).2⟩).hasDerivWithinAt) hr'
      (fun s hs ↦ (hOmle s (hJk hs)).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right (hQ0.trans (le_max_left _ _)) hW0)))
  have hOmJn : Kit.Weight.Bdd PΩ W n T.pl.Om0 (Icc a' b') := hOmJ.mono (Nat.le_succ n) le_rfl hW
  set u : ℝ → ℝ := fun s ↦ g.rad (T.xc s) with hudef
  have hueq : u = fun s ↦ g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xc s) := by
    funext s; rfl
  have hxcJ0 : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) :=
    hxc.mono (Icc_subset_Icc le_rfl h12.le)
  have huC : ContDiffOn ℝ ∞ u (Icc a' b') := by
    rw [hueq]
    exact contDiffOn_const.add
     ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hxcJ0.mono hJsub))
  have hubnd : ∀ s ∈ Icc a' b', g.r₀ / 2 ≤ |u s| ∧ |u s| ≤ 2 * g.r₀ := by
    intro s hs
    have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
      have := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖T.xc s‖ < g.r₀ / 2 := by
      have := hcore s (hJsub hs); have := b.ell0_le; have := g.R₀_le; have := b.ell0_pos; linarith
    have h3 := abs_le.mp (h1.trans h2.le)
    have hu : u s = g.r₀ + T.xc s 1 := rfl
    rw [hu, abs_of_pos (by linarith)]
    constructor <;> linarith
  have hu0 : ∀ s ∈ Icc a' b', u s ≠ 0 := fun s hs h ↦ by grind
  have huJ : Kit.Weight.Bdd (2 * g.r₀ + X) W n u (Icc a' b') := by
    intro m hm x hx
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero]
      exact ((hubnd x hx).2.trans (by linarith)).trans
          (le_mul_of_one_le_right (by linarith) (hW1 0))
    · have hxrow := siteRows_of_nodeRows_ring_s_cyl_1_aux_readV hxcJ0 le_rfl (h0k.trans hka) hab hbk
        (fun i hi1 hi x hx ↦ hxcrow i hi1 hi x (hJo x hx)) m hpos hm x hx
      have hU := uniqueDiffOn_Icc hab
      have hxcJ : ContDiffOn ℝ ∞ T.xc (Icc a' b') := hxcJ0.mono hJsub
      have hderu : iteratedDerivWithin m u (Icc a' b') x =
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)
            (iteratedDerivWithin m T.xc (Icc a' b') x) := by
        have hsplit : u = fun s ↦
            g.r₀ + ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) ∘ T.xc) s := by
          rfl
        rw [hsplit, iteratedDerivWithin_const_add hpos, iteratedDerivWithin_eq_iteratedFDerivWithin,
          ContinuousLinearMap.iteratedFDerivWithin_comp_left _
            ((hxcJ x hx).of_le
              (by exact_mod_cast le_top : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))) hU hx
            (i := m) le_rfl,
          iteratedDerivWithin_eq_iteratedFDerivWithin]
        rfl
      rw [hderu]
      have hle : |(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)
          (iteratedDerivWithin m T.xc (Icc a' b') x)| ≤
          ‖iteratedDerivWithin m T.xc (Icc a' b') x‖ := by
        have := PiLp.norm_apply_le (iteratedDerivWithin m T.xc (Icc a' b') x) 1
        rwa [Real.norm_eq_abs] at this
      exact (hle.trans hxrow).trans
          ((le_add_of_nonneg_left (by linarith)).trans
            (le_mul_of_one_le_right (by linarith) (hW1 m)))
  have huinvJ : Kit.Weight.Bdd Rq W n (fun s ↦ (u s)⁻¹) (Icc a' b') :=
    hRq a' b' hab u huC (fun s hs ↦ (hubnd s hs).1) huJ
  obtain ⟨rate, _, hcd, hrateB⟩ := hrate a' b' hka hab hbk
  have hcN : Kit.Weight.Bdd Sε W (n + 1) (fun s ↦ N₀ * cc s) (Icc a' b') :=
    Kit.Weight.Bdd.of_deriv hab hcd hrateB (fun s hs ↦
      (hc0 s (hJsub hs)).trans (le_mul_of_one_le_right (by positivity) hW0))
  have hcNn : Kit.Weight.Bdd Sε W n (fun s ↦ N₀ * cc s) (Icc a' b') :=
    hcN.mono (Nat.le_succ n) le_rfl hW
  have hcNC : ContDiffOn ℝ ∞ (fun s ↦ N₀ * cc s) (Icc a' b') :=
    contDiffOn_const.mul (hcC.mono hJsub)
  obtain ⟨hsinN, -⟩ := fan_kit_aux_sincos hab hW hW0 hcNC (by positivity) n hcNn
  have hsinNC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (N₀ * cc s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hcNC
  have hφ1 := Kit.Weight.Bdd.mul hab hW (top (huC.inv hu0)) (top hOmC) huinvJ hOmJn
  have hφ1C : ContDiffOn ℝ ∞ (fun s ↦ (u s)⁻¹ * T.pl.Om0 s) (Icc a' b') := (huC.inv hu0).mul hOmC
  have hφ2 := Kit.Weight.Bdd.const_mul hab (g.r₀ / N₀) (top hφ1C) hφ1
  have hφ2C : ContDiffOn ℝ ∞ (fun s ↦ g.r₀ / N₀ * ((u s)⁻¹ * T.pl.Om0 s)) (Icc a' b') :=
    contDiffOn_const.mul hφ1C
  have hφ := Kit.Weight.Bdd.mul hab hW (top hφ2C) (top hsinNC) hφ2 hsinN
  have hφC : ContDiffOn ℝ ∞ (fun s ↦ g.r₀ / N₀ * ((u s)⁻¹ * T.pl.Om0 s) * Real.sin (N₀ * cc s))
      (Icc a' b') := hφ2C.mul hsinNC
  have hcΨ0 : 0 ≤ cΨ := by positivity
  have hfr : ∀ c : Fin 2, ∃ fc : ℝ → ℝ, ContDiffOn ℝ ∞ fc (Icc a' b') ∧
      Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n fc (Icc a' b') ∧
      ∀ s, (perp (T.pl.xiN 0 s)) c = fc s := by
    intro c
    have hξ : ∀ s, T.pl.xiN 0 s = frameE2 (T.pl.ψ s) := fun s ↦ by simp [Tower.TowerData.xiN]
    fin_cases c
    · refine ⟨fun s ↦ -Real.cos (T.pl.ψ s), hcosC.neg, ?_, fun s ↦ ?_⟩
      · have h := Kit.Weight.Bdd.const_mul hab (-1) (top hcosC) hcosψ
        simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
        refine fun m hm x hx ↦ (h m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (hWnn m))
        change (Ψ + 1) * (2 ^ n * K * (Ψ ^ 2 + 1) + 1) ^ n ≤ (Ψ + 1) * cΨ
        nlinarith [hcΨ0, hΨ0]
      · rw [hξ s]; simp [frameE2, perp, e]
    · refine ⟨fun s ↦ -Real.sin (T.pl.ψ s), hsinC.neg, ?_, fun s ↦ ?_⟩
      · have h := Kit.Weight.Bdd.const_mul hab (-1) (top hsinC) hsinψ
        simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
        refine fun m hm x hx ↦ (h m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (hWnn m))
        change Ψ * ((Ψ + 1) * (2 ^ n * K * (Ψ ^ 2 + 1) + 1) ^ n) ≤ (Ψ + 1) * cΨ
        nlinarith [hcΨ0, hΨ0]
      · rw [hξ s]; simp [frameE2, perp, e]
  obtain ⟨fc, hfcC, hfcB, hfceq⟩ := hfr c
  have hform : ∀ s ∈ Icc a' b', T.pl.uL 0 s 0 c =
      (g.r₀ / N₀ * ((u s)⁻¹ * T.pl.Om0 s) * Real.sin (N₀ * cc s)) * fc s := by
    intro s hs
    rw [fanBridge_conjFactor_rows_s_pot_12_aux_c1_baseVelAtSite T hB s (hJsub hs).1
        (hcore s (hJsub hs)), PiLp.smul_apply, smul_eq_mul, hfceq s]
    simp only [hudef, hN₀, hccdef]
    ring
  have hprod := Kit.Weight.Bdd.mul hab hW (top hφC) (top hfcC) hφ hfcB
  have hprodC : ContDiffOn ℝ ∞ (fun s ↦
      (g.r₀ / N₀ * ((u s)⁻¹ * T.pl.Om0 s) * Real.sin (N₀ * cc s)) * fc s) (Icc a' b') :=
    hφC.mul hfcC
  refine ⟨hprodC.congr fun s hs ↦ hform s hs, fun m hm x hx ↦ ?_⟩
  have hcongr : iteratedDerivWithin m (fun s ↦ T.pl.uL 0 s 0 c) (Icc a' b') x =
      iteratedDerivWithin m (fun s ↦
        (g.r₀ / N₀ * ((u s)⁻¹ * T.pl.Om0 s) * Real.sin (N₀ * cc s)) * fc s) (Icc a' b') x :=
    iteratedDerivWithin_congr (fun s hs ↦ hform s hs) hx
  rw [hcongr]
  refine (hprod m hm x hx).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (hWnn m))
  change 2 ^ n * K * (2 ^ n * K * (|g.r₀ / N₀| * (2 ^ n * K * Rq * PΩ)) * (Sε * cS)) *
      ((Ψ + 1) * cΨ) = B
  rfl

/-- The base slow rate is at least 1. -/
theorem siteRows_of_nodeRows_ring_s_cyl_1_aux_varpi0 {Cn : ℝ → ℝ} (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b) :
    1 ≤ T.pl.varpiS 0 := by
  have hA : T.pl.Agrad 0 (T.pl.manStart 1) = T.pl.base.A0 :=
    (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl _).2.2.1
  have hψ : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0
    rw [hB.steer1, hB.units1, hB.normalisation]
  unfold Tower.TowerData.varpiS
  rw [hA, hB.normalisation, hψ]
  have hs2 : Real.sqrt 2 ≤ 1.415 := by cega
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have h3 : (1 / 46.42 : ℝ) ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by cega
  have h5 := fanBridge_errG_base_rows_s_for_2_aux_num2
  have hq : 0.45 / (1.415 : ℝ) ≤ 0.45 / Real.sqrt 2 :=
    div_le_div_of_nonneg_left (by norm_num) hs2pos hs2
  calc (1 : ℝ) ≤ (0.45 / 1.415) * (1 / 46.42) * 316 := by norm_num
    _ ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 :=
        mul_le_mul (mul_le_mul hq h3 (by norm_num) (by positivity)) h5 (by norm_num) (by positivity)

set_option maxHeartbeats 1000000 in
-- 369336 heartbeats: 27 `omega`, 23 `simp`, 12 `positivity`; 492-line proof, 32-line statement
/-- Weighted rows of the base velocity at the centre, of size `B₀ σ_flat N₁^(-2+17β/8) P`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_1_aux_baseSiteVelRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hctrl : ∀ j' ≤ n + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X)
    (hOm0 : ∀ k, 1 ≤ k → ∀ u ∈ T.pl.I k, |T.pl.Om0 u| ≤ 2.7 * T.pl.sigmaFlat 1 ∧
      T.pl.sigmaFlat 0 ≤ T.pl.sigmaFlat 1)
    (hvsum : ∀ (Kc : ℝ), 1 ≤ Kc → ∀ (Ls Lv Ls' Lv' : ℕ → ℝ),
      (∀ m, 1 ≤ m → 0 ≤ Ls m ∧ Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) →
      (∀ m, 1 ≤ m → 0 ≤ Lv m ∧ Lv m ≤
        Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) →
      (∀ m, 1 ≤ m → 0 ≤ Ls' m ∧
        Ls' m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
          (3 / 4 * (T.pl.P m).β))) →
      (∀ m, 1 ≤ m → 0 ≤ Lv' m ∧
        Lv' m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) →
      ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ k, 1 ≤ k → ∀ a ≤ n + 1, ∑ i ∈ Finset.Icc 1 k,
        Ls i ^ a * Lv i + Ls' (k + 1) ^ (a + 1) * Lv' (k + 1) ≤
        (Cb * (T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * (T.pl.P 1).β) * T.gaugeL Cg 1)) *
          T.pl.Ufan 0 k a) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s 0 c) (Icc a' b') ∧
        Kit.Weight.Bdd
          (B₀ * (T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * T.betaL 1) * T.gaugeL Cg 1))
          (fun a ↦ T.pl.Ufan 0 k a) n (fun s ↦ T.pl.uL 0 s 0 c) (Icc a' b') := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hψ1 : 0 < T.pl.psi0 1 := (hpos 0).1
  have hσ1 : 0 < T.pl.sigmaFlat 1 := (hpos 1).2.2
  have hCU := (hU 0 1 (Nat.zero_le 1)).K_pos
  have hN0 : 0 < T.pl.base.N0 := by
    have h1 := hB.N0_ge; rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hr0 := g.r₀_pos
  obtain ⟨hNe1, hg1⟩ : Real.exp 1 ≤ T.pl.N 1 ∧ 1 ≤ T.gaugeL Cg 1 := by
    obtain ⟨-, -, hst, -, -⟩ :=
      hT.older 1 le_rfl (T.pl.t 1) ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
          1 le_rfl le_rfl
    obtain ⟨R, -, -, Kc', hH, -, -⟩ := hst
    have hNm : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
    have hNe : Real.exp 1 ≤ T.pl.N 1 := by rw [hNm]; exact hH.gauge.N_ge
    have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
    refine ⟨hNe, ?_⟩
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; rw [← hNm]
    exact Real.one_le_rpow hlog1 (hΘ.cg _ (T.pl.P 1).β_pos).le
  have hN1pos : 0 < T.pl.N 1 := lt_of_lt_of_le (Real.exp_pos 1) hNe1
  set ε : ℝ := T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * T.betaL 1) * T.gaugeL Cg 1 with hεdef
  have hεpos : 0 < ε := by positivity
  have hctrl' : ∀ j', ∃ ψbar : ℝ, j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar := fun j' ↦ by
    by_cases h : j' ≤ n + 1
    · obtain ⟨ψbar, hψ⟩ := hctrl j' h; exact ⟨ψbar, fun _ ↦ hψ⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose ψb hψb using hctrl'
  have hxc' : ∀ j', ∃ X : ℝ, j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X := fun j' ↦ by
    by_cases h : j' ≤ n + 1
    · obtain ⟨X, hX⟩ := hxcRows j' h; exact ⟨X, fun _ ↦ hX⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose Xb hXb using hxc'
  set Ψ : ℝ := ∑ j' ∈ Finset.range (n + 2), |ψb j'|
  set X : ℝ := ∑ j' ∈ Finset.range (n + 2), |Xb j'|
  have hΨ0 : 0 ≤ Ψ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hψle : ∀ j' ≤ n + 1, ψb j' ≤ Ψ := fun j' hj ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |ψb j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hXle : ∀ j' ≤ n + 1, Xb j' ≤ X := fun j' hj ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |Xb j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  obtain ⟨Kc, hKc, hlay⟩ := hsites
  have hlay' : ∀ m, ∃ L Ls Ls' Lv Lv' : ℝ, 1 ≤ m →
      (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧ 0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
      L ≤ Kc * envU Cg T n m ∧
      Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L Ls Ls' Lv Lv') := fun m ↦ by
    by_cases hm : 1 ≤ m
    · obtain ⟨L, Ls, Ls', Lv, Lv', h⟩ := hlay m hm; exact ⟨L, Ls, Ls', Lv, Lv', fun _ ↦ h⟩
    · exact ⟨0, 0, 0, 0, 0, fun h ↦ absurd h hm⟩
  choose L Ls Ls' Lv Lv' hLLL using hlay'
  obtain ⟨Cb, hCb0, hvs⟩ :=
    hvsum Kc hKc (fun m ↦ if 1 ≤ m then Ls m else 0) (fun m ↦ if 1 ≤ m then Lv m else 0)
    (fun m ↦ if 1 ≤ m then Ls' m else 0) (fun m ↦ if 1 ≤ m then Lv' m else 0)
    (fun m hm ↦ by simp only [ite_eq_left hm]; exact ⟨(hLLL m hm).2.1, (hLLL m hm).2.2.2.2.2.2.1⟩)
    (fun m hm ↦ by
      simp only [ite_eq_left hm]
      have h := (hLLL m hm).2.2.2.2.2.2.2.2.1
      exact ⟨(hLLL m hm).2.2.2.1, by simpa only [LvPin] using h⟩)
    (fun m hm ↦ by
      simp only [ite_eq_left hm]
      have h := (hLLL m hm).2.2.2.2.2.2.2.1
      exact ⟨(hLLL m hm).2.2.1, by simpa only [RndGrow, Rnd] using h⟩)
    (fun m hm ↦ by
      simp only [ite_eq_left hm]
      have h := (hLLL m hm).2.2.2.2.2.2.2.2.2.1
      exact ⟨(hLLL m hm).2.2.2.2.1, by simpa only [LvGrow] using h⟩)
  have hFSx := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨l₀, hl₀⟩ := hFSx.exceptional n
  have hcr' : ∀ l j' : ℕ, ∃ C : ℝ, 1 ≤ l → j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      ‖iteratedDerivWithin j' (fun s ↦ T.cwt l s • T.pl.uL l s 0) (Ici 0) t‖ ≤ C := by
    intro l j'
    by_cases h : 1 ≤ l ∧ j' ≤ n + 1
    · obtain ⟨C, hC⟩ := (hLLL l h.1).2.2.2.2.2.2.2.2.2.2.nodeVelCrude j' h.2
      exact ⟨C, fun _ _ ↦ hC⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Ccr hCcr using hcr'
  obtain ⟨Ccrude, hCcrude⟩ : ∃ f : ℕ → ℝ, f = fun l ↦ ∑ j' ∈ Finset.range (n + 2),
      |Ccr l j'| := ⟨_, rfl⟩
  have hCcrude0 : ∀ l, 0 ≤ Ccrude l := fun l ↦ by
    rw [hCcrude]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCcr_le : ∀ l, ∀ j' ≤ n + 1, Ccr l j' ≤ Ccrude l := fun l j' hj' ↦ by
    rw [hCcrude]
    have hmem : j' ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
    have h1 : |Ccr l j'| ≤ ∑ i ∈ Finset.range (n + 2), |Ccr l i| :=
      Finset.single_le_sum (f := fun i ↦ |Ccr l i|) (fun _ _ ↦ abs_nonneg _) hmem
    exact (le_abs_self _).trans h1
  obtain ⟨Dh, hDh⟩ : ∃ D : ℝ, D = ∑ l ∈ Finset.range l₀, Ccrude l := ⟨_, rfl⟩
  have hDh0 : 0 ≤ Dh := by rw [hDh]; exact Finset.sum_nonneg fun l _ ↦ hCcrude0 l
  obtain ⟨Cχ, -, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT 0
  set cΨ : ℝ := (Ψ + 1) * (2 ^ n * CU * (Ψ ^ 2 + 1) + 1) ^ n
  set D : ℝ := T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1
  have hD0 : 0 ≤ D := by positivity
  set S : ℝ :=
    (T.pl.base.N0 * D + |T.pl.base.N0| * (2 * (2 ^ n * CU * ((Ψ + 1) * cΨ))) *
        ((n + 1) * (Cb * ε + Dh))) / ε + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have hSε : T.pl.base.N0 * D ≤ S * ε ∧
      |T.pl.base.N0| * (2 * (2 ^ n * CU * ((Ψ + 1) * cΨ))) * ((n + 1) * (Cb * ε + Dh)) ≤ S * ε := by
    have h : S * ε = T.pl.base.N0 * D + |T.pl.base.N0| * (2 * (2 ^ n * CU * ((Ψ + 1) * cΨ))) *
        ((n + 1) * (Cb * ε + Dh)) + ε := by
      rw [hS]; field_simp
    rw [h]; constructor <;> nlinarith [hεpos, hD0, hN0, abs_nonneg T.pl.base.N0, hCb0, hΨ0, hDh0,
      (by positivity : 0 ≤ |T.pl.base.N0| * (2 * (2 ^ n * CU * ((Ψ + 1) * cΨ))) *
           ((n + 1) * (Cb * ε + Dh))),
      (by positivity : 0 ≤ T.pl.base.N0 * D)]
  obtain ⟨Rq, hRq0, hRq⟩ := fan_weight_inv CU (2 * g.r₀ + X) (g.r₀ / 2) (by positivity) n
  set Q : ℝ := 2.7 * T.pl.sigmaFlat 1
  have hQ0 : 0 ≤ Q := by positivity
  set PΩ : ℝ := max Q (|κc * T.pl.base.A0| * (Ψ * cΨ))
  set cS : ℝ := (S * ε + 1) * (2 ^ n * CU * ((S * ε) ^ 2 + 1) + 1) ^ n
  set Φ : ℝ := |g.r₀ / T.pl.base.N0| * (2 ^ n * CU * Rq * PΩ)
  set B : ℝ := 2 ^ n * CU * (2 ^ n * CU * Φ * (S * ε * cS)) * ((Ψ + 1) * cΨ)
  refine ⟨B / ε, by positivity, ?_⟩
  intro k hk a' b' hka hab hbk c
  have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hW : Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan 0 k i) := hU 0 k (Nat.zero_le k)
  have hW0 : 1 ≤ T.pl.Ufan 0 k 0 := by
    have h := hcur_eq 0 k 0 (Nat.zero_le k)
    have hs : T.pl.psi0 (0 + 1) * T.pl.varpiS 0 ^ 0 ≤ ∑ m ∈ Finset.Icc 0 k,
        T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
      Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
        (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le k⟩)
    rw [← h, pow_zero, mul_one] at hs
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) hψ1
  have hϖ0 : 1 ≤ T.pl.varpiS 0 := siteRows_of_nodeRows_ring_s_cyl_1_aux_varpi0 T hB
  have hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1) := fun m ↦
    (le_mul_of_one_le_left (hW.pos m).le hϖ0).trans (hshift 0 0 k m le_rfl (Nat.zero_le k))
  have hψC : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := by
    obtain ⟨hD', hrun⟩ := hT.run k hk; exact hrun.smooth
  have hvel : ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t (k + 1))) := by
    have hU₂ : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 2))) :=
      uniqueDiffOn_Icc ((htpos (k + 1) (by omega)).trans h12)
    have hdx := ((contDiffOn_infty_iff_derivWithin hU₂).1 (hxc (k + 1))).2
    refine (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr fun s hs ↦ ?_
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hdTot : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), T.dTot 0 s ≤ D := by
    intro s hs
    have hk1' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    refine le_trans ?_ (hT.dtot (k + 1) _ hk1')
    change (∫ u in (0 : ℝ)..s, ‖T.xcDot u‖) ≤ ∫ u in (0 : ℝ)..T.pl.t (k + 1), ‖T.xcDot u‖
    have hc := hvel.continuousOn.norm
    have h1 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume 0 s :=
      (hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume s (T.pl.t (k + 1)) :=
      (hc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have : 0 ≤ ∫ u in s..T.pl.t (k + 1), ‖T.xcDot u‖ :=
      intervalIntegral.integral_nonneg hs.2 fun u _ ↦ norm_nonneg _
    linarith
  have hcore : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ < b.ell0 / 2 := by
    intro s hs
    have h1 :=
      (Tower.site_within_dTot T s hs.1 hB.xc_zero
          (((hxc k).mono (Icc_subset_Icc le_rfl hs.2)).of_le (by norm_num))).1
    have hℓ := b.ell0_pos
    have hc0' := hΘ.core0
    linarith [hdTot s hs]
  obtain ⟨hcC, hcd, -⟩ := fanBridge_conjFactor_rows_s_pot_12_aux_c1_csmooth T
      (htpos (k + 1) (by omega)) h12 hψC (hxc (k + 1))
  have hψrow : ∀ i ≤ n, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i T.pl.ψ (Ici 0) x| ≤ Ψ :=
    fun i hi x hx ↦ (hψb i (by omega) x ⟨(htpos k hk).le.trans hx.1.le, hx.2.trans hT1T⟩).trans
      (hψle i (by omega))
  have hxcrow : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin i T.xc (Ici 0) x‖ ≤ X :=
    fun i _ hi x hx ↦ (hXb i (by omega) x ⟨(htpos k hk).le.trans hx.1.le, hx.2.trans hT1T⟩).trans
      (hXle i (by omega))
  have hOmle : ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), |T.pl.Om0 s| ≤ Q :=
    fun s hs ↦ (hOm0 k hk s hs).1
  have hc0 : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.base.N0 * T.basePhaseOff s| ≤ S * ε := by
    intro s hs
    have hξC : ContinuousOn (fun u ↦ T.pl.xiN 0 u) (Icc 0 (T.pl.t (k + 1))) := by
      have : (fun u ↦ T.pl.xiN 0 u) = fun u ↦ frameE2 (T.pl.ψ u) := by
        funext u; simp [Tower.TowerData.xiN]
      rw [this]; unfold frameE2
      have hψc := hψC.continuousOn
      exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
        ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
    have hg : ContinuousOn (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 (T.pl.t (k + 1))) :=
      hξC.inner hvel.continuousOn
    have hcb := fanBridge_errG_base_rows_s_cyl_8_aux_cbound T hg hvel.continuousOn s hs
    rw [abs_mul, abs_of_pos hN0]
    exact (mul_le_mul_of_nonneg_left (hcb.trans (hdTot s hs)) hN0.le).trans hSε.1
  have hcut : ∀ l ∈ Finset.Icc 1 (k + 1), T.pl.tIn l ≤ T.pl.t k := fun l hl ↦ by
    have hl' := Finset.mem_Icc.1 hl
    change T.pl.t (l - 1) ≤ T.pl.t k; exact hmono (by omega)
  obtain ⟨thr4, Kth, hKth, hNring⟩ := hΘ.nring
  have hH0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    simp; linarith [g.r₀_pos]
  have hvC0 : ∀ l ∈ Finset.Icc 1 (k + 1),
      ContDiffOn ℝ ∞ (fun s ↦ if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2))
        (Icc 0 (T.pl.t (k + 1))) := by
    intro l hl
    have hl' := Finset.mem_Icc.1 hl
    have hu := (fanBridge_layer_cut NStar Cr Cg thr4 Kth hKth hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
      T hT hΘ l hl'.1 (k + 2) (by omega) (by omega)).2.2
    rw [contDiffOn_euclidean]
    intro c'
    have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc 0 (T.pl.t (k + 1))) :=
      contDiffOn_id.prodMk contDiffOn_const
    have hmaps : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc 0 (T.pl.t (k + 1)))
        (Iic (T.pl.t (k + 2)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
          fun s hs ↦ ⟨hs.2.trans h12.le, hH0⟩
    refine ((hu c').comp hline hmaps).congr fun s _ ↦ ?_
    change (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)) c' =
        (if T.pl.tIn l ≤ s then T.pl.uL l s 0 c' else 0)
    by_cases h : T.pl.tIn l ≤ s <;> simp [h]
  have hχC : ∀ l ∈ Finset.Icc 1 (k + 1), ContDiffOn ℝ ∞ (T.cwt l) (Icc 0 (T.pl.t (k + 1))) :=
    fun l hl ↦
    (hcwt l (Finset.mem_Icc.1 hl).1).1.mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hT1T⟩
  have hvC : ∀ l ∈ Finset.Icc 1 (k + 1),
      ContDiffOn ℝ ∞ (fun s ↦ T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)))
        (Icc 0 (T.pl.t (k + 1))) :=
    fun l hl ↦ (hχC l hl).smul (hvC0 l hl)
  set LsS : ℕ → ℝ := fun l ↦
      if l < l₀ then 1 else (if 1 ≤ l then (if l ≤ k then Ls l else Ls' l) else 0) with hLsS
  set LvS : ℕ → ℝ := fun l ↦
      if l < l₀ then Ccrude l else (if l ≤ k then Lv l else Ls' l * Lv' l) with hLvS
  have hLsS0 : ∀ l, 0 ≤ LsS l := fun l ↦ by
    simp only [hLsS]; split_ifs with h h1 h2
    · norm_num
    · exact (hLLL l h1).2.1
    · exact (hLLL l h1).2.2.1
    · exact le_rfl
  have hLvS0 : ∀ l, 1 ≤ l → 0 ≤ LvS l := fun l hl1 ↦ by
    simp only [hLvS]; split_ifs
    · exact hCcrude0 l
    · exact (hLLL l hl1).2.2.2.1
    · exact mul_nonneg (hLLL l hl1).2.2.1 (hLLL l hl1).2.2.2.2.1
  have hvrow : ∀ l ∈ Finset.Icc 1 (k + 1), ∀ j ≤ n, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin j (fun s ↦
        T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2))) (Ici 0) x‖ ≤
        LsS l ^ j * LvS l := by
    intro l hl j hj x hx
    have hl' := Finset.mem_Icc.1 hl
    have hlt : T.pl.tIn l < x := lt_of_le_of_lt (hcut l hl) hx.1
    have hxI : x ∈ Ico (0 : ℝ) T.pl.Tstar := ⟨(htpos k hk).le.trans hx.1.le, hx.2.trans hT1T⟩
    have h1 :
        (fun s ↦ T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2))) =ᶠ[𝓝[Ici 0] x]
        (fun s ↦ T.cwt l s • T.pl.uL l s 0) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with s hs
      show T.cwt l s • _ = _
      rw [ite_eq_left (le_of_lt hs)]
    rw [h1.iteratedDerivWithin_eq (by show T.cwt l x • _ = _; rw [ite_eq_left hlt.le])]
    by_cases hhead : l < l₀
    · simp only [hLsS, hLvS, ite_eq_left hhead, one_pow, one_mul]
      exact (hCcr l j hl'.1 (by omega) x hxI hlt).trans (hCcr_le l j (by omega))
    · simp only [hLsS, hLvS, ite_eq_right hhead, ite_eq_left hl'.1]
      have hcap : n ≤ (T.pl.P l).m0 := hl₀ l (not_lt.mp hhead)
      have hnv := (hLLL l hl'.1).2.2.2.2.2.2.2.2.2.2.nodeVel hcap j (by omega) x hxI hlt
      rcases Nat.lt_or_ge l (k + 1) with hlk | hlk
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact hnv.1 ((hmono (show l ≤ k by omega)).trans hx.1.le)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hleq : l = k + 1 := le_antisymm hl'.2 hlk
        refine (hnv.2 (by rw [hleq]; exact hx.2)).trans (le_of_eq ?_)
        ring
  have hcmps : ∀ m ≤ n + 1, ∑ l ∈ Finset.Icc 1 (k + 1), LsS l ^ m * LvS l ≤
      Dh + (Cb * ε) * T.pl.Ufan 0 k m := by
    intro m hm
    have hsplit : ∑ l ∈ Finset.Icc 1 (k + 1), LsS l ^ m * LvS l =
        ∑ l ∈ (Finset.Icc 1 (k + 1)).filter (fun l ↦ l < l₀), LsS l ^ m * LvS l +
        ∑ l ∈ (Finset.Icc 1 (k + 1)).filter (fun l ↦ ¬ l < l₀), LsS l ^ m * LvS l :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hhead : ∑ l ∈ (Finset.Icc 1 (k + 1)).filter (fun l ↦ l < l₀), LsS l ^ m * LvS l ≤
        ∑ l ∈ Finset.range l₀, Ccrude l := by
      have e : ∀ l ∈ (Finset.Icc 1 (k + 1)).filter (fun l ↦ l < l₀),
          LsS l ^ m * LvS l = Ccrude l := by
        intro l hl
        have hlt : l < l₀ := (Finset.mem_filter.1 hl).2
        simp only [hLsS, hLvS, ite_eq_left hlt, one_pow, one_mul]
      rw [Finset.sum_congr rfl e]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun l _ _ ↦ hCcrude0 l)
      exact Finset.mem_range.2 (Finset.mem_filter.1 hl).2
    have htail : ∑ l ∈ (Finset.Icc 1 (k + 1)).filter (fun l ↦ ¬ l < l₀), LsS l ^ m * LvS l ≤
        ∑ l ∈ Finset.Icc 1 k, (if 1 ≤ l then Ls l else 0) ^ m * (if 1 ≤ l then Lv l else 0) +
          (if 1 ≤ k + 1 then Ls' (k + 1) else 0) ^ (m + 1) *
            (if 1 ≤ k + 1 then Lv' (k + 1) else 0) := by
      have hterm0 : ∀ l ∈ Finset.Icc 1 (k + 1), 0 ≤
          (if l ≤ k then (Ls l) ^ m * Lv l else (Ls' l) ^ (m + 1) * Lv' l) := by
        intro l hl
        have hl' := Finset.mem_Icc.1 hl
        split_ifs
        · exact mul_nonneg (pow_nonneg (hLLL l hl'.1).2.1 _) (hLLL l hl'.1).2.2.2.1
        · exact mul_nonneg (pow_nonneg (hLLL l hl'.1).2.2.1 _) (hLLL l hl'.1).2.2.2.2.1
      have e : ∀ l ∈ (Finset.Icc 1 (k + 1)).filter (fun l ↦ ¬ l < l₀), LsS l ^ m * LvS l =
          (if l ≤ k then (Ls l) ^ m * Lv l else (Ls' l) ^ (m + 1) * Lv' l) := by
        intro l hl
        have hge : ¬ l < l₀ := (Finset.mem_filter.1 hl).2
        have hl1 : 1 ≤ l := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1
        simp only [hLsS, hLvS, ite_eq_right hge, ite_eq_left hl1]
        split_ifs
        · rfl
        · ring
      rw [Finset.sum_congr rfl e]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun l hl _ ↦ hterm0 l hl)).trans (le_of_eq ?_)
      rw [Finset.sum_Icc_succ_top (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_left (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_Icc.1 hl
      rw [ite_eq_left hl'.2, ite_eq_left hl'.1, ite_eq_left hl'.1]
    have hnum := hvs k hk m hm
    rw [hsplit]
    have hB := htail.trans hnum
    have hε' : T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * (T.pl.P 1).β) * T.gaugeL Cg 1 = ε := rfl
    rw [hε'] at hB
    linarith
  have hxcDot := fanBridge_conjFactor_rows_s_pot_12_aux_c1_xcDot NStar Cr Cg K hK χ₀ hχ η T hT k hk
  have hrate : ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) → ∃ rate : ℝ → ℝ,
      ContDiffOn ℝ ∞ rate (Icc a' b') ∧
      (∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ T.pl.base.N0 * T.basePhaseOff s)
        (rate s) (Icc a' b') s) ∧
      Kit.Weight.Bdd (S * ε) (fun m ↦ T.pl.Ufan 0 k (m + 1)) n rate (Icc a' b') := by
    intro a' b' hka hab hbk
    set W : ℕ → ℝ := fun i ↦ T.pl.Ufan 0 k i
    have hWpos : ∀ m, 0 < W m := fun m ↦ hW.pos m
    have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hWpos m).le
    have hJsub : Icc a' b' ⊆ Icc 0 (T.pl.t (k + 1)) :=
      Icc_subset_Icc ((htpos k hk).le.trans hka.le) hbk.le
    have hJo : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := fun s hs ↦
      ⟨lt_of_lt_of_le hka hs.1, lt_of_le_of_lt hs.2 hbk⟩
    have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (n : ℕ∞) f (Icc a' b') :=
      fun h ↦ h.of_le (by exact_mod_cast le_top)
    have hψJC : ContDiffOn ℝ ∞ T.pl.ψ (Icc a' b') := hψC.mono hJsub
    have hW1 : ∀ m, 1 ≤ W m := fun m ↦ by
      induction m with
      | zero => exact hW0
      | succ m ih => exact ih.trans (hWmono m)
    have hψJ : Kit.Weight.Bdd Ψ W n T.pl.ψ (Icc a' b') :=
      fan_kit_aux_read hψC le_rfl ((htpos k hk).trans hka) hab hbk (fun i hi x hx ↦
        (hψrow i hi x (hJo x hx)).trans (le_mul_of_one_le_right hΨ0 (hW1 i)))
    obtain ⟨hsinψ, hcosψ⟩ := fan_kit_aux_sincos hab hW hW0 hψJC hΨ0 n hψJ
    have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.ψ s)) (Icc a' b') :=
      Real.contDiff_sin.comp_contDiffOn hψJC
    have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.pl.ψ s)) (Icc a' b') :=
      Real.contDiff_cos.comp_contDiffOn hψJC
    set G : ℕ → ℝ := fun l ↦ ∑ m ∈ Finset.range (n + 1), LsS l ^ m * (if 1 ≤ l then LvS l else 0) /
        W (m + 1) with hGdef
    set v : ℕ → ℝ → R2 := fun l s ↦
        T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else 0) with hvdef
    have hLs0 : ∀ l, 0 ≤ LsS l := hLsS0
    have hLv0 : ∀ l, 0 ≤ (if 1 ≤ l then LvS l else 0) := fun l ↦ by
      split_ifs with h; exacts [hLvS0 l h, le_rfl]
    have hvJ : ∀ l ∈ Finset.Icc 1 (k + 1),
        (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ v l s i) (Icc a' b')) ∧
        ∀ i : Fin 2, Kit.Weight.Bdd (G l) (fun m ↦ W (m + 1)) n (fun s ↦ v l s i) (Icc a' b') :=
      fun l hl ↦ fanBridge_errG_base_rows_s_cyl_8_aux_vrows hWpos le_rfl ((htpos k hk).trans hka)
        hab hbk (hLs0 l) (hLv0 l)
        (v l) (hvC l hl) (fun j hj x hx ↦ by
          rw [ite_eq_left (Finset.mem_Icc.1 hl).1]; exact hvrow l hl j hj x (hJo x hx))
    have hveq : ∀ l ∈ Finset.Icc 1 (k + 1), ∀ s ∈ Icc a' b', v l s = T.cwt l s • T.pl.uL l s 0 :=
      fun l hl s hs ↦ by
      simp only [hvdef, ite_eq_left ((hcut l hl).trans (hJo s hs).1.le)]
    have hG0 : ∀ l, 0 ≤ G l := fun l ↦ Finset.sum_nonneg fun m _ ↦
      div_nonneg (mul_nonneg (pow_nonneg (hLs0 l) _) (hLv0 l)) (hWpos _).le
    have hGsum : ∑ l ∈ Finset.Icc 1 (k + 1), G l ≤ (n + 1) * (Cb * ε + Dh) := by
      have hswap : ∑ l ∈ Finset.Icc 1 (k + 1), G l =
          ∑ m ∈ Finset.range (n + 1),
            (∑ l ∈ Finset.Icc 1 (k + 1), LsS l ^ m * (if 1 ≤ l then LvS l else 0)) / W (m + 1) := by
        simp only [hGdef, Finset.sum_div]
        rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ m ∈ Finset.range (n + 1),
            (∑ l ∈ Finset.Icc 1 (k + 1), LsS l ^ m * (if 1 ≤ l then LvS l else 0)) / W (m + 1)
          ≤ ∑ _ ∈ Finset.range (n + 1), (Cb * ε + Dh) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm' : m ≤ n + 1 := by have := Finset.mem_range.1 hm; omega
            rw [div_le_iff₀ (hWpos _)]
            have e : ∑ l ∈ Finset.Icc 1 (k + 1), LsS l ^ m * (if 1 ≤ l then LvS l else 0) =
                ∑ l ∈ Finset.Icc 1 (k + 1), LsS l ^ m * LvS l :=
              Finset.sum_congr rfl fun l hl ↦ by rw [ite_eq_left (Finset.mem_Icc.1 hl).1]
            rw [e]
            refine (hcmps m hm').trans ?_
            have h1 : Cb * ε * T.pl.Ufan 0 k m ≤ Cb * ε * W (m + 1) :=
              mul_le_mul_of_nonneg_left (hWmono m) (by positivity)
            have h2 : Dh ≤ Dh * W (m + 1) := le_mul_of_one_le_right hDh0 (hW1 _)
            linarith
        _ = (n + 1) * (Cb * ε + Dh) := by rw [Finset.sum_const, Finset.card_range]; ring
    have hframe : ∀ s, T.pl.xiN 0 s = (-Real.sin (T.pl.ψ s)) • (e 0 : R2) + Real.cos (T.pl.ψ s) •
        (e 1 : R2) := fun s ↦ by
      rfl
    set rate : ℝ → ℝ := fun s ↦ T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 (k + 1),
        (-Real.sin (T.pl.ψ s) * v l s 0 + Real.cos (T.pl.ψ s) * v l s 1)
    have hcd' : ∀ s ∈ Icc a' b', HasDerivWithinAt (fun s ↦ T.pl.base.N0 * T.basePhaseOff s) (rate s)
        (Icc a' b') s := by
      intro s hs
      have hsI : s ∈ Icc 0 (T.pl.t (k + 1)) := hJsub hs
      have hd : HasDerivWithinAt T.basePhaseOff (inner ℝ (T.pl.xiN 0 s) (T.xcDot s))
          (Icc 0 (T.pl.t (k + 1))) s := by
        have h := ((hcC.differentiableOn (by simp)) s hsI).hasDerivWithinAt
        rwa [hcd s hsI] at h
      have hperp0 : inner ℝ (T.pl.xiN 0 s) (T.pl.uL 0 s 0) = 0 := by
        rw [fanBridge_conjFactor_rows_s_pot_12_aux_c1_baseVelAtSite T hB s hsI.1
            (hcore s hsI), inner_smul_right]
        have : inner ℝ (T.pl.xiN 0 s) (perp (T.pl.xiN 0 s)) = 0 := by
          rw [hframe s]
          simp [perp, e, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            EuclideanSpace.inner_single_right]; ring
        rw [this, mul_zero]
      have hval : inner ℝ (T.pl.xiN 0 s) (T.xcDot s) =
          ∑ l ∈ Finset.Icc 1 (k + 1),
            (-Real.sin (T.pl.ψ s) * v l s 0 + Real.cos (T.pl.ψ s) * v l s 1) := by
        rw [hxcDot s (hJo s hs), inner_add_right, hperp0, zero_add, inner_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [hveq l hl s hs, hframe s, inner_add_left, inner_smul_left, inner_smul_left]
        simp [e, EuclideanSpace.inner_single_left, inner_smul_right]
      rw [hval] at hd
      exact (hd.mono hJsub).const_mul T.pl.base.N0
    have hterm : ∀ l ∈ Finset.Icc 1 (k + 1),
        ContDiffOn ℝ ∞ (fun s ↦ -Real.sin (T.pl.ψ s) * v l s 0 +
          Real.cos (T.pl.ψ s) * v l s 1) (Icc a' b') ∧
        Kit.Weight.Bdd (2 ^ n * CU * (Ψ * cΨ) * G l + 2 ^ n * CU * cΨ * G l) (fun m ↦ W (m + 1)) n
          (fun s ↦ -Real.sin (T.pl.ψ s) * v l s 0 + Real.cos (T.pl.ψ s) * v l s 1) (Icc a' b') := by
      intro l hl
      have hnsin : Kit.Weight.Bdd (Ψ * cΨ) W n (fun s ↦ -Real.sin (T.pl.ψ s)) (Icc a' b') := by
        have h := Kit.Weight.Bdd.const_mul hab (-1) (top hsinC) hsinψ
        simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
        exact h
      have h1 := Kit.Weight.Bdd.mul_shift hab hW (top hsinC.neg) (top ((hvJ l hl).1 0)) hnsin
          ((hvJ l hl).2 0)
      have h2 := Kit.Weight.Bdd.mul_shift hab hW (top hcosC) (top ((hvJ l hl).1 1)) hcosψ
          ((hvJ l hl).2 1)
      exact ⟨(hsinC.neg.mul ((hvJ l hl).1 0)).add (hcosC.mul ((hvJ l hl).1 1)),
        Kit.Weight.Bdd.add hab (top ((hsinC.neg.mul ((hvJ l hl).1 0))))
          (top (hcosC.mul ((hvJ l hl).1 1))) h1 h2⟩
    have hsum := fan_kit_aux_sum hab (Finset.Icc 1 (k + 1)) (fun l s ↦
        -Real.sin (T.pl.ψ s) * v l s 0 + Real.cos (T.pl.ψ s) * v l s 1)
      (fun l ↦ 2 ^ n * CU * (Ψ * cΨ) * G l + 2 ^ n * CU * cΨ * G l) (fun l hl ↦ (hterm l hl).1)
        (fun l hl ↦ (hterm l hl).2)
    have hsumC : ContDiffOn ℝ ∞ (fun s ↦ ∑ l ∈ Finset.Icc 1 (k + 1),
        (-Real.sin (T.pl.ψ s) * v l s 0 + Real.cos (T.pl.ψ s) * v l s 1))
        (Icc a' b') := ContDiffOn.sum fun l hl ↦ (hterm l hl).1
    have hrateC : ContDiffOn ℝ ∞ rate (Icc a' b') := contDiffOn_const.mul hsumC
    have hrate0 := Kit.Weight.Bdd.const_mul hab T.pl.base.N0 (top hsumC) hsum
    have hsumEq : ∑ l ∈ Finset.Icc 1 (k + 1),
        (2 ^ n * CU * (Ψ * cΨ) * G l + 2 ^ n * CU * cΨ * G l) =
        (2 ^ n * CU * (Ψ * cΨ) + 2 ^ n * CU * cΨ) * ∑ l ∈ Finset.Icc 1 (k + 1), G l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hrateP : |T.pl.base.N0| * ∑ l ∈ Finset.Icc 1 (k + 1),
        (2 ^ n * CU * (Ψ * cΨ) * G l + 2 ^ n * CU * cΨ * G l) ≤ S * ε := by
      rw [hsumEq]
      refine le_trans ?_ hSε.2
      have hcc : 2 ^ n * CU * (Ψ * cΨ) + 2 ^ n * CU * cΨ = 2 ^ n * CU * ((Ψ + 1) * cΨ) := by ring
      rw [hcc]
      have h0 : 0 ≤ 2 * (2 ^ n * CU * ((Ψ + 1) * cΨ)) := by positivity
      have h1 : 2 ^ n * CU * ((Ψ + 1) * cΨ) * ∑ l ∈ Finset.Icc 1 (k + 1), G l ≤
          2 * (2 ^ n * CU * ((Ψ + 1) * cΨ)) * ((n + 1) * (Cb * ε + Dh)) := by
        have hG := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Icc 1 (k + 1)) ↦ hG0 l)
        have hc0 : 0 ≤ 2 ^ n * CU * ((Ψ + 1) * cΨ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hGsum hc0, hG]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (le_of_eq (by ring))
    exact ⟨rate, hrateC, hcd', fun m hm x hx ↦
        (hrate0 m hm x hx).trans (mul_le_mul_of_nonneg_right hrateP (hWnn _))⟩
  have hstage := siteRows_of_nodeRows_ring_s_cyl_1_aux_stage T hB k n (htpos k hk) h12 hψC
      (hxc (k + 1)) hcC hcore hW hW0 hWmono
    hΨ0 hψrow hX0 hxcrow hQ0 hOmle hS0 hεpos.le hc0 hrate
    (fun a' b' hab u huC hδ hu ↦ hRq _ hW hW0 a' b' hab u huC hδ hu) a' b' hka hab hbk c
  refine ⟨hstage.1, fun m hm x hx ↦ (hstage.2 m hm x hx).trans (le_of_eq ?_)⟩
  have hε1 : B / ε * ε = B := div_mul_cancel₀ B hεpos.ne'
  change 2 ^ n * CU * (2 ^ n * CU *
      (|g.r₀ / T.pl.base.N0| * (2 ^ n * CU * Rq * max Q (|κc * T.pl.base.A0| * (Ψ * cΨ)))) *
      (S * ε * ((S * ε + 1) * (2 ^ n * CU * ((S * ε) ^ 2 + 1) + 1) ^ n))) * ((Ψ + 1) * cΨ) *
        T.pl.Ufan 0 k m =
    B / ε * (T.pl.sigmaFlat 1 * T.pl.N 1 ^ (-2 + 17 / 8 * T.betaL 1) * T.gaugeL Cg 1) *
      T.pl.Ufan 0 k m
  rw [← hεdef, hε1]

/-- The entries of the shear map of `ξ`. -/
private theorem siteRows_of_nodeRows_ring_s_cyl_1_aux_shearEntry (T : Tower.TowerData g κc Pr)
    (hN0 : T.pl.base.N0 ≠ 0) (s : ℝ) (c c' : Fin 2) :
    (Layer.shearCLM (T.pl.xi 0 s)) (e c') c = (T.pl.xiN 0 s) c' * (perp (T.pl.xiN 0 s)) c := by
  have hξ : T.pl.xiN 0 s = frameE2 (T.pl.ψ s) := by simp [Tower.TowerData.xiN]
  have hunit : ‖T.pl.xiN 0 s‖ = 1 := by
    rw [hξ, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [frameE2, e, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  have hxi : T.pl.xi 0 s = T.pl.base.N0 • T.pl.xiN 0 s := by
    simp [Tower.TowerData.xi, Tower.TowerData.N]
  have hnorm : ‖T.pl.xi 0 s‖ ^ 2 = T.pl.base.N0 ^ 2 := by
    rw [hxi, norm_smul, hunit, mul_one, Real.norm_eq_abs, sq_abs]
  unfold Layer.shearCLM
  rw [hnorm, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hxi, inner_smul_left]
  have hperp : perp (T.pl.base.N0 • T.pl.xiN 0 s) = T.pl.base.N0 • perp (T.pl.xiN 0 s) := by
    ext i; fin_cases i <;> simp [perp, e]
  rw [hperp]
  have hin : inner ℝ (T.pl.xiN 0 s) (e c' : R2) = (T.pl.xiN 0 s) c' := by
    simp [e, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, PiLp.smul_apply, smul_eq_mul, hin]
  field_simp

/-- Weighted rows of the entries of the base site velocity gradient, of size `CG0 σ_flat(1)`. -/
theorem siteRows_of_nodeRows_ring_s_cyl_1_aux_baseSiteGradRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T n)
    (hconjOm : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun m ↦ T.pl.Ufan lam k m) n (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hctrl : ∀ j' ≤ n + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1)))) :
    ∃ CG0 : ℝ, 0 ≤ CG0 ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
    ∀ c c' : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ (Reg.siteD T.pl 0 s) (e c') c) (Icc a' b') ∧
      Kit.Weight.Bdd (CG0 * T.pl.sigmaFlat 1) (fun m ↦ T.pl.Ufan 0 k m) n (fun s ↦
        (Reg.siteD T.pl 0 s) (e c') c) (Icc a' b') := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hψ1 : 0 < T.pl.psi0 1 := (hpos 0).1
  have hσ1 : 0 < T.pl.sigmaFlat 1 := (hpos 1).2.2
  have hσ0 : 0 < T.pl.sigmaFlat 0 := (hpos 0).2.2
  have hCU := (hU 0 1 (Nat.zero_le 1)).K_pos
  have hN0 : 0 < T.pl.base.N0 := by
    have h1 := hB.N0_ge; rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hϖ0 : 1 ≤ T.pl.varpiS 0 := siteRows_of_nodeRows_ring_s_cyl_1_aux_varpi0 T hB
  obtain ⟨thr4, Kth, hKth, hNring⟩ := hΘ.nring
  have hctrl' : ∀ j', ∃ ψbar : ℝ, j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar := fun j' ↦ by
    by_cases h : j' ≤ n + 1
    · obtain ⟨ψbar, hψ⟩ := hctrl j' h; exact ⟨ψbar, fun _ ↦ hψ⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose ψb hψb using hctrl'
  set Ψ : ℝ := ∑ j' ∈ Finset.range (n + 2), |ψb j'|
  have hΨ0 : 0 ≤ Ψ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hψle : ∀ j' ≤ n + 1, ψb j' ≤ Ψ := fun j' hj ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |ψb j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  set cΨ : ℝ := (Ψ + 1) * (2 ^ n * CU * (Ψ ^ 2 + 1) + 1) ^ n with hcΨ
  have hcΨ0 : 0 ≤ cΨ := by positivity
  obtain ⟨Mc, hMc0, hconj⟩ := hconjOm
  have hconj0 : ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (T.conjFactor 0) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') ∧
      Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan 0 k i) n (T.conjFactor 0) (Icc a' b') ∧
      Kit.Weight.Bdd (Mc * T.pl.sigmaFlat 0) (fun i ↦ T.pl.Ufan 0 k i) n (fun s ↦
        T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') :=
    fun k hk a' b' h1 h2 h3 ↦ hconj k hk 0 (Nat.zero_le k) a' b' h1 h2 h3 0 le_rfl
  have htilt0' : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
    obtain ⟨C, hC⟩ := hfan.tilt
    exact ⟨C, fun i hi k hk t' ht' hT' ↦ hC i hi k hk 0 (Nat.zero_le k) t' ht' hT'⟩
  have hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦ (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  obtain ⟨hFsm, C, hFrows⟩ :=
    fanBridge_errV_base_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.crle thr4 Kth hKth hNring hΘ.cg
    hΘ.cutR hΘ.nreg n n le_rfl hsites hfan hxc hnode n (by omega) htilt0' ⟨Mc, hMc0, hconj0⟩
  set AF : ℝ := |C| * T.pl.psi0 1 * T.pl.varpiS 0 with hAF
  set AG : ℝ :=
    2 ^ n * CU * (2 ^ n * CU * (Mc * T.pl.sigmaFlat 0) * ((Ψ + 1) * cΨ)) * ((Ψ + 1) * cΨ)
  refine ⟨(AF + AG) / T.pl.sigmaFlat 1, by positivity, ?_⟩
  intro k hk a' b' hka hab hbk c c'
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  set W : ℕ → ℝ := fun i ↦ T.pl.Ufan 0 k i
  have hW : Kit.Weight.SubMult CU W := hU 0 k (Nat.zero_le k)
  have hWpos : ∀ m, 0 < W m := fun m ↦ hW.pos m
  have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hWpos m).le
  have hW0 : 1 ≤ W 0 := by
    have h := hcur_eq 0 k 0 (Nat.zero_le k)
    have hs : T.pl.psi0 (0 + 1) * T.pl.varpiS 0 ^ 0 ≤ ∑ m ∈ Finset.Icc 0 k,
        T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
      Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
        (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le k⟩)
    rw [← h, pow_zero, mul_one] at hs
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) hψ1
  have hWmono : ∀ m, W m ≤ W (m + 1) := fun m ↦
    (le_mul_of_one_le_left (hW.pos m).le hϖ0).trans (hshift 0 0 k m le_rfl (Nat.zero_le k))
  have hW1 : ∀ m, 1 ≤ W m := fun m ↦ by
    induction m with
    | zero => exact hW0
    | succ m ih => exact ih.trans (hWmono m)
  have hJsub : Icc a' b' ⊆ Icc 0 (T.pl.t (k + 1)) :=
    Icc_subset_Icc ((htpos k hk).le.trans hka.le) hbk.le
  have hJo : ∀ s ∈ Icc a' b', s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) :=
    fun s hs ↦ ⟨lt_of_lt_of_le hka hs.1, lt_of_le_of_lt hs.2 hbk⟩
  have hUJ := uniqueDiffOn_Icc hab
  have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (n : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  set F : ℝ → (R2 →L[ℝ] R2) :=
    fun s ↦ Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
        Layer.shearCLM (T.pl.xi 0 s) with hFdef
  have hFJ : ContDiffOn ℝ ∞ F (Icc a' b') := (hFsm k hk).mono hJsub
  have hFrow : ∀ i ≤ n, ∀ x ∈ Icc a' b', ‖iteratedDerivWithin i F (Icc a' b') x‖ ≤ AF * W i := by
    refine fan_kit_aux_readE (B := fun i ↦ AF * W i) (hFsm k hk) le_rfl
        ((htpos k hk).trans hka) hab hbk ?_
    intro i hi x hx
    refine (hFrows i hi k hk x ⟨(hJo x hx).1.le, (hJo x hx).2⟩).trans ?_
    rw [hAF]
    have := (hpos 0).2.1
    have h0 : 0 ≤ T.pl.psi0 1 * T.pl.varpiS 0 * T.pl.Ufan 0 k i := by have := hWnn i; positivity
    nlinarith [le_abs_self C, hWnn i, hψ1, (hpos 0).2.1]
  have hFentC : ContDiffOn ℝ ∞ (fun s ↦ (F s) (e c') c) (Icc a' b') := by fun_prop
  have hFent : Kit.Weight.Bdd AF W n (fun s ↦ (F s) (e c') c) (Icc a' b') := by
    intro m hm x hx
    rw [← fanBridge_errV_base_rows_s_cyl_1_aux_entry hUJ hFJ m hx c c']
    have h1 : |(iteratedDerivWithin m F (Icc a' b') x) (e c') c| ≤
        ‖(iteratedDerivWithin m F (Icc a' b') x) (e c')‖ := by
      have := PiLp.norm_apply_le ((iteratedDerivWithin m F (Icc a' b') x) (e c')) c
      rwa [Real.norm_eq_abs] at this
    have h2 : ‖(iteratedDerivWithin m F (Icc a' b') x) (e c')‖ ≤
        ‖iteratedDerivWithin m F (Icc a' b') x‖ := by
      have := (iteratedDerivWithin m F (Icc a' b') x).le_opNorm (e c')
      have he : ‖(e c' : R2)‖ = 1 := by simp [e]
      rwa [he, mul_one] at this
    exact (h1.trans h2).trans (hFrow m hm x hx)
  obtain ⟨_, hcfΩC, -, hcfΩ⟩ := hconj0 k hk a' b' hka hab hbk
  have hψC : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := by
    obtain ⟨_, hrun⟩ := hT.run k hk; exact hrun.smooth
  have hψJC : ContDiffOn ℝ ∞ T.pl.ψ (Icc a' b') := hψC.mono hJsub
  have hψrow : ∀ i ≤ n, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i T.pl.ψ (Ici 0) x| ≤ Ψ :=
    fun i hi x hx ↦ (hψb i (by omega) x ⟨(htpos k hk).le.trans hx.1.le, hx.2.trans hT1T⟩).trans
      (hψle i (by omega))
  have hψJ : Kit.Weight.Bdd Ψ W n T.pl.ψ (Icc a' b') :=
    fan_kit_aux_read hψC le_rfl ((htpos k hk).trans hka) hab hbk (fun i hi x hx ↦
      (hψrow i hi x (hJo x hx)).trans (le_mul_of_one_le_right hΨ0 (hW1 i)))
  obtain ⟨hsinψ, hcosψ⟩ := fan_kit_aux_sincos hab hW hW0 hψJC hΨ0 n hψJ
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.ψ s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hψJC
  have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.pl.ψ s)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hψJC
  have htrig : ∀ f : ℝ → ℝ, (f = fun s ↦ Real.sin (T.pl.ψ s)) ∨ (f = fun s ↦ Real.cos (T.pl.ψ s)) ∨
      (f = fun s ↦ -Real.sin (T.pl.ψ s)) ∨ (f = fun s ↦ -Real.cos (T.pl.ψ s)) →
      ContDiffOn ℝ ∞ f (Icc a' b') ∧ Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n f (Icc a' b') := by
    have hs' : Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n (fun s ↦ Real.sin (T.pl.ψ s)) (Icc a' b') :=
      fun m hm x hx ↦ (hsinψ m hm x hx).trans
        (mul_le_mul_of_nonneg_right (by rw [hcΨ]; nlinarith [hcΨ0, hΨ0]) (hWnn m))
    have hc' : Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n (fun s ↦ Real.cos (T.pl.ψ s)) (Icc a' b') :=
      fun m hm x hx ↦ (hcosψ m hm x hx).trans
        (mul_le_mul_of_nonneg_right (by rw [hcΨ]; nlinarith [hcΨ0, hΨ0]) (hWnn m))
    have hneg : ∀ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc a' b') →
        Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n g (Icc a' b') →
        Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n (fun s ↦ -g s) (Icc a' b') := by
      intro g hgC hg
      have h := Kit.Weight.Bdd.const_mul hab (-1) (top hgC) hg
      simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
      exact h
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨hsinC, hs'⟩
    · exact ⟨hcosC, hc'⟩
    · exact ⟨hsinC.neg, hneg _ hsinC hs'⟩
    · exact ⟨hcosC.neg, hneg _ hcosC hc'⟩
  have hξ : ∀ s, T.pl.xiN 0 s = frameE2 (T.pl.ψ s) := fun s ↦ by simp [Tower.TowerData.xiN]
  have hnc : ∃ f : ℝ → ℝ, (ContDiffOn ℝ ∞ f (Icc a' b') ∧
      Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n f (Icc a' b')) ∧
      ∀ s, (T.pl.xiN 0 s) c' = f s := by
    fin_cases c'
    · exact ⟨_, htrig _ (Or.inr (Or.inr (Or.inl rfl))), fun s ↦ by rw [hξ s]; simp [frameE2, e]⟩
    · exact ⟨_, htrig _ (Or.inr (Or.inl rfl)), fun s ↦ by rw [hξ s]; simp [frameE2, e]⟩
  have hpc : ∃ f : ℝ → ℝ, (ContDiffOn ℝ ∞ f (Icc a' b') ∧
      Kit.Weight.Bdd ((Ψ + 1) * cΨ) W n f (Icc a' b')) ∧
      ∀ s, (perp (T.pl.xiN 0 s)) c = f s := by
    fin_cases c
    · exact ⟨_, htrig _ (Or.inr (Or.inr (Or.inr rfl))), fun s ↦ by
      rw [hξ s]; simp [frameE2, perp, e]⟩
    · exact ⟨_, htrig _ (Or.inr (Or.inr (Or.inl rfl))), fun s ↦ by
      rw [hξ s]; simp [frameE2, perp, e]⟩
  obtain ⟨fn, ⟨hfnC, hfnB⟩, hfneq⟩ := hnc
  obtain ⟨fp, ⟨hfpC, hfpB⟩, hfpeq⟩ := hpc
  have hG1 := Kit.Weight.Bdd.mul hab hW (top hcfΩC) (top hfnC) hcfΩ hfnB
  have hG1C : ContDiffOn ℝ ∞ (fun s ↦ (T.conjFactor 0 s * T.pl.Omega 0 s) * fn s) (Icc a' b') :=
    hcfΩC.mul hfnC
  have hG := Kit.Weight.Bdd.mul hab hW (top hG1C) (top hfpC) hG1 hfpB
  have hGC : ContDiffOn ℝ ∞ (fun s ↦ (T.conjFactor 0 s * T.pl.Omega 0 s) * fn s * fp s)
      (Icc a' b') := hG1C.mul hfpC
  have hent : ∀ s, (Reg.siteD T.pl 0 s) (e c') c =
      (F s) (e c') c + (T.conjFactor 0 s * T.pl.Omega 0 s) * fn s * fp s := by
    intro s
    have h1 : Reg.siteD T.pl 0 s = F s + (T.conjFactor 0 s * T.pl.Omega 0 s) •
        Layer.shearCLM (T.pl.xi 0 s) := by
      cas
    rw [h1, add_apply, PiLp.add_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      siteRows_of_nodeRows_ring_s_cyl_1_aux_shearEntry T hN0.ne' s c c', hfneq s, hfpeq s]
    ring
  have hsum := Kit.Weight.Bdd.add hab (top hFentC) (top hGC) hFent hG
  refine ⟨(hFentC.add hGC).congr fun s _ ↦ hent s, fun m hm x hx ↦ ?_⟩
  rw [iteratedDerivWithin_congr (fun s (_ : s ∈ Icc a' b') ↦ hent s) hx]
  refine (hsum m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (hWnn m))
  have hcancel : (AF + AG) / T.pl.sigmaFlat 1 * T.pl.sigmaFlat 1 = AF + AG := by field_simp
  rw [hcancel]

/-- Weighted rows of the entries of the shear map of each layer. -/
theorem siteRows_of_nodeRows_ring_s_cyl_1_aux_shearRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ) (hfan : FanBoundsR T n) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ i, 1 ≤ i → i ≤ lam → ∀ {a b' : ℝ},
      T.pl.t k ≤ a → a < b' → b' < T.pl.t (k + 1) → b' < T.pl.Tstar → ∀ c c' : Fin 2,
        ContDiffOn ℝ ∞ (fun s ↦ (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b') ∧
        Kit.Weight.Bdd CS (fun m ↦ T.pl.Ufan lam k m) n (fun s ↦
          (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b') := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := fanBridge_bg_coeff_smooth_s_cyl_8_aux_mono NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, _, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨CM, hCM⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
  obtain ⟨Ct, hCt⟩ := hfan.tilt
  have hψle1 : ∀ m, T.pl.psi0 (m + 1) ≤ 1 :=
    fun m ↦ (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hCU := (hU 0 1 (Nat.zero_le 1)).K_pos
  obtain ⟨thr4, Kth, hKth, hNring⟩ := hΘ.nring
  set Θ : ℝ := |Ct| * |CM| with hΘ'
  have hΘ0 : 0 ≤ Θ := by positivity
  set cΘ : ℝ := (Θ + 1) * (2 ^ n * CU * (Θ ^ 2 + 1) + 1) ^ n with hcΘ
  have hcΘ0 : 0 ≤ cΘ := by positivity
  refine ⟨2 ^ n * CU * ((Θ + 1) * cΘ) * ((Θ + 1) * cΘ), by positivity, ?_⟩
  intro k hk lam hlam i hi1 hilam a b' hka hab hbk hbT c c'
  have hik : i ≤ k := hilam.trans hlam
  set W : ℕ → ℝ := fun m ↦ T.pl.Ufan lam k m
  have hW : Kit.Weight.SubMult CU W := hU lam k hlam
  have hWpos : ∀ m, 0 < W m := fun m ↦ hW.pos m
  have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hWpos m).le
  have hψl : 0 < T.pl.psi0 (lam + 1) := (hpos lam).1
  have hW0 : 1 ≤ W 0 := by
    have h := hcur_eq lam k 0 hlam
    have hs : T.pl.psi0 (lam + 1) * T.pl.varpiS lam ^ 0 ≤ ∑ m ∈ Finset.Icc lam k,
        T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
      Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
        (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, hlam⟩)
    rw [← h, pow_zero, mul_one] at hs
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) hψl
  have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a b') → ContDiffOn ℝ (n : ℕ∞) f (Icc a b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  obtain ⟨hτC0, -, -, -⟩ := hsm i hik
  set a₁ : ℝ := max a₀ 0
  have ha₁k : a₁ < T.pl.t k := max_lt ha₀ (htpos k hk)
  have hτC1 : ContDiffOn ℝ ∞ (T.pl.tauTilt i) (Icc a₁ (T.pl.t (k + 1))) :=
    hτC0.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt i) (Icc a b') :=
    hτC1.mono (Icc_subset_Icc (ha₁k.le.trans hka) hbk.le)
  have hτrow : ∀ j ≤ n, ∀ x ∈ Icc a b',
      |iteratedDerivWithin j (T.pl.tauTilt i) (Icc a b') x| ≤ Θ * W j := by
    intro j hj x hx
    have hxI : x ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := ⟨hka.trans hx.1, lt_of_le_of_lt hx.2 hbk⟩
    have hxT : x < T.pl.Tstar := lt_of_le_of_lt hx.2 hbT
    have hev : Icc a₁ (T.pl.t (k + 1)) =ᶠ[nhds x] Ici 0 := by
      have h1 : Ioo a₁ (T.pl.t (k + 1)) ∈ nhds x := Ioo_mem_nhds (lt_of_lt_of_le ha₁k hxI.1) hxI.2
      filter_upwards [h1] with z hz
      simp only [eq_iff_iff]
      exact ⟨fun _ ↦ ((le_max_right _ _ : (0 : ℝ) ≤ a₁).trans hz.1.le : (0 : ℝ) ≤ z),
          fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
    rw [iteratedDerivWithin_Icc_subset hab (ha₁k.le.trans hka) hbk.le hτC1 hx,
      iteratedDerivWithin_congr_set hev]
    refine (hCt j hj k hk i hik x hxI hxT).trans ?_
    rw [← hcur_eq i k j hik]
    have hU0 : 0 ≤ T.pl.Ufan i k j := (hU i k hik |>.pos j).le
    have h1 : Ct * (T.pl.psi0 (i + 1) * T.pl.Ufan i k j) ≤ |Ct| * T.pl.Ufan i k j := by
      have h2 : T.pl.psi0 (i + 1) * T.pl.Ufan i k j ≤ T.pl.Ufan i k j := by
        have := hψle1 i; have := (hpos i).1; nlinarith
      have h3 : 0 ≤ T.pl.psi0 (i + 1) * T.pl.Ufan i k j := by have := (hpos i).1; positivity
      nlinarith [le_abs_self Ct, abs_nonneg Ct]
    have h4 : T.pl.Ufan i k j ≤ |CM| * W j :=
      (hCM i lam k j hilam hlam).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hWnn j))
    calc Ct * (T.pl.psi0 (i + 1) * T.pl.Ufan i k j) ≤ |Ct| * T.pl.Ufan i k j := h1
      _ ≤ |Ct| * (|CM| * W j) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      _ = Θ * W j := by rw [hΘ']; ring
  have hτB : Kit.Weight.Bdd Θ W n (T.pl.tauTilt i) (Icc a b') := fun j hj x hx ↦ hτrow j hj x hx
  obtain ⟨hsinτ, hcosτ⟩ := fan_kit_aux_sincos hab hW hW0 hτC hΘ0 n hτB
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.tauTilt i s)) (Icc a b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcosC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.pl.tauTilt i s)) (Icc a b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have htrig : ∀ f : ℝ → ℝ, (f = fun s ↦ Real.sin (T.pl.tauTilt i s)) ∨
      (f = fun s ↦ Real.cos (T.pl.tauTilt i s)) ∨
      (f = fun s ↦ -Real.sin (T.pl.tauTilt i s)) ∨ (f = fun s ↦ -Real.cos (T.pl.tauTilt i s)) →
      ContDiffOn ℝ ∞ f (Icc a b') ∧ Kit.Weight.Bdd ((Θ + 1) * cΘ) W n f (Icc a b') := by
    have hs' : Kit.Weight.Bdd ((Θ + 1) * cΘ) W n (fun s ↦ Real.sin (T.pl.tauTilt i s)) (Icc a b') :=
      fun m hm x hx ↦ (hsinτ m hm x hx).trans
        (mul_le_mul_of_nonneg_right (by rw [hcΘ]; nlinarith [hcΘ0, hΘ0]) (hWnn m))
    have hc' : Kit.Weight.Bdd ((Θ + 1) * cΘ) W n (fun s ↦ Real.cos (T.pl.tauTilt i s)) (Icc a b') :=
      fun m hm x hx ↦ (hcosτ m hm x hx).trans
        (mul_le_mul_of_nonneg_right (by rw [hcΘ]; nlinarith [hcΘ0, hΘ0]) (hWnn m))
    have hneg : ∀ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc a b') →
        Kit.Weight.Bdd ((Θ + 1) * cΘ) W n g (Icc a b') →
        Kit.Weight.Bdd ((Θ + 1) * cΘ) W n (fun s ↦ -g s) (Icc a b') := by
      intro g hgC hg
      have h := Kit.Weight.Bdd.const_mul hab (-1) (top hgC) hg
      simp only [abs_neg, abs_one, one_mul, neg_mul, one_mul] at h
      exact h
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨hsinC, hs'⟩
    · exact ⟨hcosC, hc'⟩
    · exact ⟨hsinC.neg, hneg _ hsinC hs'⟩
    · exact ⟨hcosC.neg, hneg _ hcosC hc'⟩
  obtain ⟨-, -, -, -, hxi0, -, -, -, -, -, hNi⟩ :=
    fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kth hKth hNring
    hΘ.cg hΘ.cutR k hk i hi1 hik
  have htIni : T.pl.tIn i ≤ T.pl.t k := by change T.pl.t (i - 1) ≤ T.pl.t k; exact hmono (by omega)
  have hunit : ∀ s ∈ Icc a b', unitVec (T.pl.xiN i s) = (-Real.sin (T.pl.tauTilt i s)) • e 0 +
      Real.cos (T.pl.tauTilt i s) • e 1 := by
    intro s hs
    have hsI : s ∈ Icc (T.pl.tIn i) (T.pl.t (k + 1)) :=
      ⟨htIni.trans (hka.trans hs.1), (hs.2.trans hbk.le)⟩
    exact (SolutionConstruction.fan_frame T.pl i i s (hxi0 s hsI).2 (hxi0 s hsI).2 0).1
  have hent : ∀ s ∈ Icc a b', (Layer.shearCLM (T.pl.xi i s)) (e c') c =
      (unitVec (T.pl.xiN i s)) c' * (perp (unitVec (T.pl.xiN i s))) c := by
    intro s hs
    have hsI : s ∈ Icc (T.pl.tIn i) (T.pl.t (k + 1)) :=
      ⟨htIni.trans (hka.trans hs.1), (hs.2.trans hbk.le)⟩
    have hxiN0 := (hxi0 s hsI).2
    have hxi : T.pl.xi i s = T.pl.N i • T.pl.xiN i s := rfl
    rw [hxi, SolutionConstruction.fan_frame_aux_shear_smul _ hNi.ne' _,
        SolutionConstruction.fan_frame_aux_shear_apply _ _ hxiN0,
        PiLp.smul_apply, smul_eq_mul]
    congr 1
    simp [e, EuclideanSpace.inner_single_right]
  have hnc : ∃ f : ℝ → ℝ, (ContDiffOn ℝ ∞ f (Icc a b') ∧
      Kit.Weight.Bdd ((Θ + 1) * cΘ) W n f (Icc a b')) ∧
      ∀ s ∈ Icc a b', (unitVec (T.pl.xiN i s)) c' = f s := by
    fin_cases c'
    · exact ⟨_, htrig _ (Or.inr (Or.inr (Or.inl rfl))), fun s hs ↦ by rw [hunit s hs]; simp [e]⟩
    · exact ⟨_, htrig _ (Or.inr (Or.inl rfl)), fun s hs ↦ by rw [hunit s hs]; simp [e]⟩
  have hpc : ∃ f : ℝ → ℝ, (ContDiffOn ℝ ∞ f (Icc a b') ∧
      Kit.Weight.Bdd ((Θ + 1) * cΘ) W n f (Icc a b')) ∧
      ∀ s ∈ Icc a b', (perp (unitVec (T.pl.xiN i s))) c = f s := by
    fin_cases c
    · exact ⟨_, htrig _ (Or.inr (Or.inr (Or.inr rfl))), fun s hs ↦ by
      rw [hunit s hs]; simp [perp, e]⟩
    · exact ⟨_, htrig _ (Or.inr (Or.inr (Or.inl rfl))), fun s hs ↦ by
      rw [hunit s hs]; simp [perp, e]⟩
  obtain ⟨fn, ⟨hfnC, hfnB⟩, hfneq⟩ := hnc
  obtain ⟨fp, ⟨hfpC, hfpB⟩, hfpeq⟩ := hpc
  have hprod := Kit.Weight.Bdd.mul hab hW (top hfnC) (top hfpC) hfnB hfpB
  have hprodC : ContDiffOn ℝ ∞ (fun s ↦ fn s * fp s) (Icc a b') := hfnC.mul hfpC
  have heq : ∀ s ∈ Icc a b', (Layer.shearCLM (T.pl.xi i s)) (e c') c = fn s * fp s := fun s hs ↦ by
    rw [hent s hs, hfneq s hs, hfpeq s hs]
  refine ⟨hprodC.congr heq, fun m hm x hx ↦ ?_⟩
  rw [iteratedDerivWithin_congr (fun s (hs : s ∈ Icc a b') ↦ heq s hs) hx]
  exact hprod m hm x hx

end SolutionConstruction
end Ring
end EulerBlowup
