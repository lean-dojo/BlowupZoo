/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.SolutionConstruction.FanRing.Identity.ClosedForm

/-!
# Tilt, lever and shear rows of a fan step

The tilt angle of a layer has derivative `ψ' + StrueR` (`fan_step_ring_s_pot_8_aux_rateR`), and on
the manoeuvre the lever tilt is `ψ - ψref` (`fan_step_ring_s_pot_8_aux_leverR`), with the time
derivatives of the lever tilt bounded when `ψ₀ ≤ 1/100` (`fan_step_ring_s_pot_8_aux_levertilt`).
We bound the higher time derivatives of the rotation rate `Omega_l` and of `log |ξ_l|` by the fan
weights (`fan_step_ring_s_for_3_aux_shear`, `fan_step_ring_s_rc_2_aux_xinorm`), using a Young-type
shift of the weights.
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

/-- A vector with `v₁ + |v| > 0` is nonzero and does not point straight down, so its argument is
smooth. -/
private theorem fan_step_ring_s_pot_8_aux_notdown (v : R2) (h : 0 < v 1 + ‖v‖) :
    v ≠ 0 ∧ (⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane := by
  obtain ⟨hre, him, -⟩ := Tower.lever_tilt_eq_excursion_aux_geom v
  have hv : v ≠ 0 := by
    intro hv; rw [hv] at h; simp at h
  refine ⟨hv, ?_⟩
  rw [Complex.mem_slitPlane_iff, hre, him]
  by_cases h0 : v 0 = 0
  · left
    have hn : ‖v‖ = |v 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_zero]
      simp [sq_abs, Real.sqrt_sq_eq_abs]
    rw [hn] at h
    rcases le_or_gt (v 1) 0 with h1 | h1
    · rw [abs_of_nonpos h1] at h; linarith
    · exact h1
  · right; exact neg_ne_zero.2 h0

/-- The strain of the unit wave vector by the flow gradient at the node is `ψ' + StrueR`. -/
private theorem fan_step_ring_s_pot_8_aux_StrueR (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (hk : 1 ≤ k) (u : ℝ)
    (h0 : T'.pl.xiN k u ≠ 0) :
    -inner ℝ (unitVec (T'.pl.xiN k u))
      ((fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u)) (perp (unitVec (T'.pl.xiN k u)))) =
      deriv T'.pl.ψ u + T'.StrueR k u := by
  have h1 :=
    (TowerEstimates.argRate_unit (fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u)) (T'.pl.xiN k u) h0).1
  have hk0 : k ≠ 0 := by omega
  unfold Tower.TowerData.StrueR
  rw [ite_eq_right hk0, ← h1, Layer.perp_perp, smul_neg, sub_neg_eq_add,
      inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The tilt angle of layer `k` has derivative `ψ' + StrueR` when the wave vector follows
`ξ' = -Dᵀ ξ`. -/
private theorem fan_step_ring_s_pot_8_aux_rateR (T' : Tower.TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    {S : Set ℝ} {u : ℝ}
    (h : HasDerivWithinAt (T'.pl.xiN k)
      (-(ContinuousLinearMap.adjoint ((T'.nbg k u).D u) (T'.pl.xiN k u))) S u)
    (hu : T'.pl.tIn k ≤ u) (hnd : 0 < T'.pl.xiN k u 1 + ‖T'.pl.xiN k u‖) :
    HasDerivWithinAt (T'.pl.tauTilt k) (deriv T'.pl.ψ u + T'.StrueR k u) S u := by
  obtain ⟨h0u, hslit⟩ := fan_step_ring_s_pot_8_aux_notdown (T'.pl.xiN k u) hnd
  have hr := Tower.lever_tilt_eq_excursion_aux_rate T'.pl k h
      (by unfold Tower.TowerData.zc; exact hslit)
  rw [row11_Lnode_ring_s_unq_2_aux_D T' k u hu,
      fan_step_ring_s_pot_8_aux_StrueR T' k hk u h0u] at hr
  exact hr

/-- On the manoeuvre, if `ψref' = -StrueR`, the tilt is `ψ - ψref`. -/
private theorem fan_step_ring_s_pot_8_aux_leverR (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T T' : Tower.TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (hA : T.AgreesUpTo T' k) (hkms : T.pl.t k < T'.pl.manStart (k + 1))
    (hmst₁ : T'.pl.manStart (k + 1) < T'.pl.t (k + 1))
    (hsmooth : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 (T'.pl.t (k + 1))))
    (hdiffk : DifferentiableAt ℝ T'.pl.ψ (T.pl.t k))
    (hdifft₁ : DifferentiableAt ℝ T'.pl.ψ (T'.pl.t (k + 1)))
    (hwinS : ∀ t' ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
      HasDerivWithinAt T'.pl.ψ (-(T'.StrueR k t')) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))) t')
    (hreal : (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ η b).realised T' k (T'.pl.t (k + 1)))
    (Cg : ℝ → ℝ) (hS : T.State (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ η b) Cg k)
    (hwfk : (T'.nbg k (T'.pl.t (k + 1))).WellFormed)
    (ψref₀ : ℝ → ℝ) (hψ₀init : ψref₀ (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)))
    (hψ₀der : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)),
      HasDerivWithinAt ψref₀ (-(T'.StrueR k t'))
        (Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1))) t')
    (hψ₀bd : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)),
      |T'.pl.ψ u - ψref₀ u| < Real.pi / 2)
    :
    ContinuousOn (T'.pl.tauTilt k) (Icc (T.pl.t k) (T'.pl.t (k + 1))) ∧
    (∀ u ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), 0 < T'.pl.xiN k u 1 + ‖T'.pl.xiN k u‖) ∧
    (∀ u ∈ Ioo (T.pl.t k) (T'.pl.t (k + 1)),
      HasDerivAt (T'.pl.tauTilt k) (deriv T'.pl.ψ u + T'.StrueR k u) u) ∧
    (∀ u ∈ Icc (T.pl.t k) (min (T'.pl.t (k + 1)) (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0) ∧
    (T'.pl.manStart (k + 1) ≤ (T'.pl.t (k + 1)) → ∀ ψref : ℝ → ℝ, ψref (T'.pl.manStart (k + 1)) =
      T'.pl.ψ (T'.pl.manStart (k + 1)) →
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)),
        HasDerivWithinAt ψref (-(T'.StrueR k t'))
          (Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1))) t') →
      ∀ u ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)), T'.pl.tauTilt k u =
        T'.pl.ψ u - ψref u) := by
  set δ : ℝ := 0 with hδdef
  have hsmall : δ * (T'.pl.t (k + 1) - T.pl.t k) < Real.pi / 2 := by
    rw [hδdef, zero_mul]; positivity
  set t₁ : ℝ := T'.pl.t (k + 1)
  have hkt₁ : T.pl.t k ≤ t₁ := (hkms.trans hmst₁).le
  have hwin : ∀ t' ∈ Icc (T.pl.t k) (min t₁ (T'.pl.manStart (k + 1))),
      HasDerivWithinAt T'.pl.ψ (-(T'.StrueR k t'))
        (Icc (T.pl.t k) (min t₁ (T'.pl.manStart (k + 1)))) t' := by
    grind
  obtain ⟨hSR, -⟩ := hS
  set a : ℝ := T.pl.t k with ha_def
  set ms : ℝ := T'.pl.manStart (k + 1)
  set B : ℝ → (R2 →L[ℝ] R2) := fun u ↦ (T'.nbg k u).D u
  set e : ℝ → ℝ := fun _ ↦ (0 : ℝ) with he
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have ha0 : 0 ≤ a := by have h := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at h
  have hk0 : k ≠ 0 := by omega
  have htIn' : T'.pl.tIn k = T.pl.tIn k := by
    unfold Tower.TowerData.tIn; exact (hA.pl.times (k - 1) (by omega)).1
  have htIn_lt : T'.pl.tIn k < a := by
    rw [htIn']; unfold Tower.TowerData.tIn
    exact hSR.t_mono (by simp) (by simp) (by omega)
  have hxik : T'.pl.xiN k a = T.pl.xiN k a := by
    have hX : T'.pl.X k a = T.pl.X k a := (hA.pl.fields k le_rfl a le_rfl).2.2.2
    simp [Tower.TowerData.xiN, hk0, hX]
  have hv0 : T.pl.xiN k a ≠ 0 := by
    intro h0
    have h := (hSR.W3_stretch k hk le_rfl).1
    rw [← ha_def, h0, norm_zero, mul_zero] at h
    linarith
  obtain ⟨_, hsin0, htilt0⟩ := TowerEstimates.tilt_geometry (T.pl.xiN k a) hv0
  have hφ : Complex.arg (⟨T.pl.xiN k a 0, T.pl.xiN k a 1⟩ : ℂ) = Real.pi / 2 := by
    have h := hSR.S1_vertical
    unfold Tower.TowerData.phiAng Tower.TowerData.zc at h
    rw [← ha_def] at h
    exact h
  have hτa : T'.pl.tauTilt k a = 0 := by
    unfold Tower.TowerData.tauTilt Tower.TowerData.zc
    rw [hxik, htilt0 (by rw [hφ]; linarith [Real.pi_pos]), hφ]; ring
  have hup_a : 0 < T'.pl.xiN k a 1 + ‖T'.pl.xiN k a‖ := by
    rw [hxik, hsin0, hφ, Real.sin_pi_div_two, mul_one]; have := norm_pos_iff.2 hv0; linarith
  rcases hkt₁.lt_or_eq with hab | hab
  swap
  · have hmin : min t₁ ms = a := by rw [← hab]; exact min_eq_left hkms.le
    refine ⟨?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun hms ↦
        absurd (hms.trans_lt (hab ▸ hkms)) (lt_irrefl _)⟩
    · rw [← hab, Icc_self]; exact continuousOn_singleton _ _
    · rw [← hab] at hu; rw [le_antisymm hu.2 hu.1]; exact hup_a
    · rw [← hab] at hu; exact absurd hu.1 (not_lt.2 hu.2.le)
    · rw [hmin] at hu; rw [le_antisymm hu.2 hu.1, hτa]
  obtain ⟨R, hR, -⟩ := hreal
  obtain ⟨htr, -, hnv0⟩ := Tower.K1_xiN_transport_ring T' k t₁ R hR hwfk
  have hsubI : Icc a t₁ ⊆ Icc (T'.pl.tIn k) t₁ := Icc_subset_Icc htIn_lt.le le_rfl
  have hnv : ∀ u ∈ Icc a t₁, T'.pl.xiN k u ≠ 0 := fun u hu ↦ hnv0 u (hsubI hu)
  have hξc : ContinuousOn (T'.pl.xiN k) (Icc (T'.pl.tIn k) t₁) :=
    fun t ht ↦ (htr t ht).continuousWithinAt
  have heδ : ∀ u ∈ Icc a t₁, |e u| ≤ δ := fun u _ ↦ by simp [he, hδdef]
  have hψdiff : ∀ u ∈ Icc a t₁, DifferentiableAt ℝ T'.pl.ψ u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1]; exact hdiffk
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2]; exact hdifft₁
    exact ((hsmooth.differentiableOn (by simp)) u ⟨ha0.trans hu.1, hu.2⟩).differentiableAt
      (Icc_mem_nhds (ha0.trans_lt h1) h2)
  have hmlt : a < min t₁ ms := lt_min hab hkms
  have hψ' : ∀ u ∈ Icc a (min t₁ ms), deriv T'.pl.ψ u = -(T'.StrueR k u) := by
    intro u hu
    have h1 : HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc a (min t₁ ms)) u :=
      (hψdiff u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩).hasDerivAt.hasDerivWithinAt
    exact (uniqueDiffOn_Icc hmlt u hu).eq_deriv _ h1 (hwin u hu)
  have hcore : ∀ b' ∈ Icc a t₁, (∀ u ∈ Icc a b', 0 < T'.pl.xiN k u 1 + ‖T'.pl.xiN k u‖) →
      (∀ u ∈ Icc a b', HasDerivWithinAt (T'.pl.tauTilt k)
        (deriv T'.pl.ψ u + T'.StrueR k u + e u) (Icc a b') u) ∧
      (∀ u ∈ Icc a (min b' ms), |T'.pl.tauTilt k u| ≤ δ * (u - a)) ∧
      (∀ ψref : ℝ → ℝ, ψref ms = T'.pl.ψ ms →
        (∀ t' ∈ Icc ms t₁, HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc ms t₁) t') →
        ms ≤ b' → ∀ u ∈ Icc ms b', |T'.pl.tauTilt k u - (T'.pl.ψ u - ψref u)| ≤ δ * (u - a)) := by
    intro b' hb' hpos
    have hsub' : Icc a b' ⊆ Icc (T'.pl.tIn k) t₁ := Icc_subset_Icc htIn_lt.le hb'.2
    have hE1 : ∀ u ∈ Icc a b',
        HasDerivWithinAt (T'.pl.tauTilt k) (deriv T'.pl.ψ u + T'.StrueR k u + e u)
        (Icc a b') u := by
      intro u hu
      have h := fan_step_ring_s_pot_8_aux_rateR T' k hk ((htr u (hsub' hu)).mono hsub')
          (hsub' hu).1 (hpos u hu)
      simpa only [he, add_zero] using h
    have hwin0 : ∀ u ∈ Icc a (min b' ms), |T'.pl.tauTilt k u| ≤ δ * (u - a) := by
      have hsubw : Icc a (min b' ms) ⊆ Icc a b' := Icc_subset_Icc le_rfl (min_le_left _ _)
      have hder : ∀ u ∈ Icc a (min b' ms),
          HasDerivWithinAt (T'.pl.tauTilt k) (e u) (Icc a (min b' ms)) u := by
        intro u hu
        have hu' : u ∈ Icc a (min t₁ ms) := ⟨hu.1, hu.2.trans (min_le_min hb'.2 le_rfl)⟩
        have h := (hE1 u (hsubw hu)).mono hsubw
        rw [hψ' u hu', neg_add_cancel, zero_add] at h
        exact h
      intro u hu
      have hmv := (convex_Icc a (min b' ms)).norm_image_sub_le_of_norm_hasDerivWithin_le hder
        (fun x hx ↦
          show ‖e x‖ ≤
          δ by rw [Real.norm_eq_abs]; exact heδ x ⟨hx.1,
                hx.2.trans ((min_le_left _ _).trans hb'.2)⟩)
        (left_mem_Icc.2 (hu.1.trans hu.2)) hu
      rw [hτa, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ u - a by linarith [hu.1])] at hmv
      exact hmv
    refine ⟨hE1, hwin0, fun ψref hinit hder hmsb u hu ↦ ?_⟩
    have hams : a < ms := hkms
    have hsubm : Icc ms b' ⊆ Icc a b' := Icc_subset_Icc hams.le le_rfl
    set h : ℝ → ℝ := fun s ↦ T'.pl.tauTilt k s - (T'.pl.ψ s - ψref s) with hh
    have hhd : ∀ s ∈ Icc ms b', HasDerivWithinAt h (e s) (Icc ms b') s := by
      intro s hs
      have h1 := (hE1 s (hsubm hs)).mono hsubm
      have h2 : HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ s) (Icc ms b') s :=
        (hψdiff s ⟨hams.le.trans hs.1, hs.2.trans hb'.2⟩).hasDerivAt.hasDerivWithinAt
      have h3 := (hder s ⟨hs.1, hs.2.trans hb'.2⟩).mono (Icc_subset_Icc le_rfl hb'.2)
      have h4 := h1.sub (h2.sub h3)
      rw [show deriv T'.pl.ψ s + T'.StrueR k s + e s -
          (deriv T'.pl.ψ s - -T'.StrueR k s) = e s by ring] at h4
      exact h4
    have hms0 : |h ms| ≤ δ * (ms - a) := by
      simp only [hh]
      rw [hinit, sub_self, sub_zero]
      exact hwin0 ms ⟨hams.le, le_min hmsb le_rfl⟩
    have hmv := (convex_Icc ms b').norm_image_sub_le_of_norm_hasDerivWithin_le hhd
      (fun x hx ↦
        show ‖e x‖ ≤ δ by rw [Real.norm_eq_abs]; exact heδ x ⟨hams.le.trans hx.1, hx.2.trans hb'.2⟩)
      (left_mem_Icc.2 hmsb) hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ u - ms by linarith [hu.1])] at hmv
    have htri : |h u| ≤ |h u - h ms| + |h ms| := by
      have := abs_add_le (h u - h ms) (h ms); rwa [sub_add_cancel] at this
    have : |h u| ≤ δ * (u - a) := by nlinarith [htri, hmv, hms0]
    simpa only [hh] using this
  have hξ1c : ContinuousOn (fun u ↦ T'.pl.xiN k u 1) (Icc a t₁) :=
    ((continuous_apply 1).comp_continuousOn
      ((PiLp.continuous_ofLp 2 _).comp_continuousOn (hξc.mono hsubI)))
  have hnc : ContinuousOn (fun u ↦ ‖T'.pl.xiN k u‖) (Icc a t₁) := (hξc.mono hsubI).norm
  have hfin : ∀ ustar ∈ Icc a t₁, ∀ c M : ℝ, a ≤ c → c < ustar → 0 ≤ M → M < Real.pi →
      (∀ s ∈ Ioo c ustar, |T'.pl.tauTilt k s| ≤ M) →
      0 < T'.pl.xiN k ustar 1 + ‖T'.pl.xiN k ustar‖ := by
    intro ustar hustar c M hac hcu hM0 hMlt hbound
    have hcosM : -1 < Real.cos M := by
      rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hM0 le_rfl hMlt
    set F : ℝ → ℝ := fun s ↦ ‖T'.pl.xiN k s‖ * Real.cos M - T'.pl.xiN k s 1 with hF
    have hFc : ContinuousWithinAt F (Icc a t₁) ustar :=
      ((hnc.mul continuousOn_const).sub hξ1c) ustar hustar
    have hsubc : Ioo c ustar ⊆ Icc a t₁ := fun s hs ↦ ⟨hac.trans hs.1.le, hs.2.le.trans hustar.2⟩
    have hFle : ∀ s ∈ Ioo c ustar, F s ≤ 0 := by
      intro s hs
      have hs0 := hnv s (hsubc hs)
      have hcs := Tower.lever_tilt_eq_excursion_aux_cos (T'.pl.xiN k s) hs0
      have hτs : |T'.pl.tauTilt k s| ≤ M := hbound s hs
      have hcosle : Real.cos M ≤ Real.cos (T'.pl.tauTilt k s) := by
        rw [← Real.cos_abs (T'.pl.tauTilt k s)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hMlt.le hτs
      simp only [hF]
      unfold Tower.TowerData.tauTilt Tower.TowerData.zc at hcosle
      rw [hcs]
      nlinarith [norm_nonneg (T'.pl.xiN k s)]
    have hlim : Filter.Tendsto F (𝓝[Ioo c ustar] ustar) (𝓝 (F ustar)) :=
      hFc.mono_left (nhdsWithin_mono _ hsubc)
    have : (𝓝[Ioo c ustar] ustar).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hcu.ne]; exact ⟨hcu.le, le_rfl⟩
    have hF0 : F ustar ≤ 0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hFle)
    have hn0 : 0 < ‖T'.pl.xiN k ustar‖ := norm_pos_iff.2 (hnv ustar hustar)
    simp only [hF] at hF0
    nlinarith
  have hndc : ContinuousOn (fun u ↦ T'.pl.xiN k u 1 + ‖T'.pl.xiN k u‖) (Icc a t₁) := hξ1c.add hnc
  have hup : ∀ u ∈ Icc a t₁, 0 < T'.pl.xiN k u 1 + ‖T'.pl.xiN k u‖ := by
    by_contra hcon
    push Not at hcon
    set Bad : Set ℝ := {u ∈ Icc a t₁ | T'.pl.xiN k u 1 + ‖T'.pl.xiN k u‖ ≤ 0}
    have hBne : Bad.Nonempty := by obtain ⟨u, hu, hle⟩ := hcon; exact ⟨u, hu, hle⟩
    have hBclosed : IsClosed Bad := hndc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hBbdd : BddBelow Bad := ⟨a, fun u hu ↦ hu.1.1⟩
    set ustar := sInf Bad
    have hmem : ustar ∈ Bad := hBclosed.csInf_mem hBne hBbdd
    have hustar : ustar ∈ Icc a t₁ := hmem.1
    have hle0 : T'.pl.xiN k ustar 1 + ‖T'.pl.xiN k ustar‖ ≤ 0 := hmem.2
    have haus : a < ustar := by grind
    have hgood : ∀ s ∈ Ico a ustar, 0 < T'.pl.xiN k s 1 + ‖T'.pl.xiN k s‖ := by
      intro s hs
      by_contra hneg
      push Not at hneg
      have hsB : s ∈ Bad := ⟨⟨hs.1, hs.2.le.trans hustar.2⟩, hneg⟩
      exact absurd (csInf_le hBbdd hsB) (not_le.2 hs.2)
    have hbd : ∀ s ∈ Ico a ustar, |T'.pl.tauTilt k s| ≤ Real.pi / 2 + δ * (t₁ - a) := by
      intro s hs
      have hsI : s ∈ Icc a t₁ := ⟨hs.1, hs.2.le.trans hustar.2⟩
      obtain ⟨-, hw, hm⟩ := hcore s hsI (fun u hu ↦ hgood u ⟨hu.1, hu.2.trans_lt hs.2⟩)
      rcases le_or_gt s ms with hsm | hsm
      · have := hw s ⟨hs.1, le_min le_rfl hsm⟩
        linarith [Real.pi_pos]
      · have h1 := hm ψref₀ hψ₀init hψ₀der hsm.le s ⟨hsm.le, le_rfl⟩
        have h2 := hψ₀bd s ⟨hsm.le, hsI.2⟩
        have h3 : |T'.pl.tauTilt k s| ≤ |T'.pl.tauTilt k s - (T'.pl.ψ s - ψref₀ s)| +
            |T'.pl.ψ s - ψref₀ s| := by
          have := abs_add_le (T'.pl.tauTilt k s - (T'.pl.ψ s - ψref₀ s)) (T'.pl.ψ s - ψref₀ s)
          rwa [sub_add_cancel] at this
        linarith
    exact absurd (hfin ustar hustar a (Real.pi / 2 + δ * (t₁ - a)) le_rfl haus
        (by positivity) (by linarith)
      fun s hs ↦ hbd s ⟨hs.1.le, hs.2⟩) (not_lt.2 hle0)
  obtain ⟨hE1, hw, hm⟩ := hcore t₁ ⟨hab.le, le_rfl⟩ hup
  refine ⟨fun u hu ↦ (hE1 u hu).continuousWithinAt, hup, fun u hu ↦ ?_, fun u hu ↦
      ?_, fun hmsb ψref hinit hder u hu ↦ ?_⟩
  · have h := (hE1 u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    simpa only [he, add_zero] using h
  · have h := hw u hu
    rw [hδdef, zero_mul] at h
    exact abs_nonpos_iff.1 h
  · have h := hm ψref hinit hder hmsb u hu
    rw [hδdef, zero_mul] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- `ofSlow` inverts `slow` when `varpiS > 0`. -/
private theorem fan_step_ring_s_pot_8_aux_ofSlow_slow (T : Tower.TowerData g κc Pr) (k : ℕ)
    (hϖ : 0 < T.pl.varpiS k) (u : ℝ) :
    T.pl.ofSlow k (T.pl.slow k u) = u := by
  unfold Tower.TowerData.ofSlow Tower.TowerData.slow
  have h : T.pl.varpiS k = T.pl.psi0 (k + 1) *
      Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) := rfl
  rw [← h]
  field_simp
  ring

/-- The velocity gradient of a well-formed node background is smooth in time. -/
theorem fan_step_ring_s_pot_8_aux_Dsmooth {B : Layer.NodeBackground g} (hB : B.WellFormed) :
    ContDiffOn ℝ ∞ (fun t ↦ B.D t) (Icc B.tIn B.τ) := by
  have h :=
    (EulerBlowup.Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hB.tIn_lt _
        (Layer.NodeBackground.WellFormed.isOpen_slab34 g)
    (Layer.NodeBackground.WellFormed.smoothU_slab hB)).2
  have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : R2))) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    fun t ht ↦ ⟨ht, Layer.NodeBackground.WellFormed.zero_mem_slab34 g⟩
  exact h.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps

/-- The velocity gradient of the node background is the gradient of `Vlt` at the node. -/
theorem fan_step_ring_s_pot_8_aux_DnodeAt (T' : Tower.TowerData g κc Pr) (k : ℕ) (τ t : ℝ)
    (htIn : T'.pl.tIn k ≤ t) (ht : t ≤ τ) :
    (T'.nbg k τ).D t = fderiv ℝ (T'.Vlt k t) (T'.nodeRel k t) := by
  have h1 : (T'.nbg k τ).D t =
      fderiv ℝ (fun x ↦ T'.Vlt k t (T'.nodeRel k t + x) -
        derivWithin (T'.node k) (Icc (T'.pl.tIn k) τ) t) 0 := by
    simp only [Tower.TowerData.nbg, Layer.Background.D, min_eq_left ht, max_eq_left htIn]
  rw [h1, fderiv_sub_const, fderiv_comp_add_left, add_zero]

/-- `StrueR` is smooth when the node gradient and ψ' are and the wave vector stays nonzero. -/
theorem fan_step_ring_s_pot_8_aux_strueR_smooth (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (hk : 1 ≤ k) (a b : ℝ)
    (hxi : ContDiffOn ℝ ∞ (T'.pl.xiN k) (Icc a b))
    (hDl : ContDiffOn ℝ ∞ (fun u ↦ fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u)) (Icc a b))
    (hne : ∀ u ∈ Icc a b, T'.pl.xiN k u ≠ 0) (hψ : ContDiffOn ℝ ∞ (deriv T'.pl.ψ) (Icc a b)) :
    ContDiffOn ℝ ∞ (T'.StrueR k) (Icc a b) := by
  have hp : ContDiffOn ℝ ∞ (fun u ↦ perp (T'.pl.xiN k u)) (Icc a b) :=
    SolutionConstruction.fan_order0_aux_perp_smooth.comp_contDiffOn hxi
  have hpp : ContDiffOn ℝ ∞ (fun u ↦ perp (perp (T'.pl.xiN k u))) (Icc a b) :=
    SolutionConstruction.fan_order0_aux_perp_smooth.comp_contDiffOn hp
  have h1 : ContDiffOn ℝ ∞ (fun u ↦ (fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u)) (perp (T'.pl.xiN k u)))
      (Icc a b) := hDl.clm_apply hp
  have h2 : ContDiffOn ℝ ∞ (fun u ↦
      (fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u)) (perp (T'.pl.xiN k u)) -
      deriv T'.pl.ψ u • perp (perp (T'.pl.xiN k u))) (Icc a b) := h1.sub (hψ.smul hpp)
  have h3 : ContDiffOn ℝ ∞ (fun u ↦ ‖T'.pl.xiN k u‖ ^ 2) (Icc a b) := hxi.norm_sq ℝ
  have h4 := ((hxi.inner ℝ h2).neg).div h3 (fun u hu ↦ by cas)
  have hk0 : k ≠ 0 := by omega
  exact h4.congr fun u _ ↦ by unfold Tower.TowerData.StrueR; rw [ite_eq_right hk0]; rfl

/-- With `ψ₀ ≤ 1/100`, the time derivatives of the tilt of stage `k` are at most `C ψ₀ varpiS^i`. -/
theorem fan_step_ring_s_pot_8_aux_levertilt (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hcur : ((∀ l l', l ≤ l' → T.pl.psi0 (l' + 1) ≤ T.pl.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.pl.varpiS l ≤ T.pl.varpiS l') ∧
    (∀ l, 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ C * T.pl.varpiS l ∧
      T.pl.varpiS l ≤ C * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.pl.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.pl.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
      T.pl.psi0 (l + 1) * T.pl.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.pl.varpiS l' * T.pl.Ufan l k i ≤ T.pl.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.pl.varpiS l' ^ (i + 1) ≤
      C * T.pl.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.pl.Ufan l k a ≤ C * T.pl.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤ C)))
    (hpsi100 : ∀ k, 1 ≤ k → T.pl.psi0 (k + 1) ≤ 1 / 100) :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt k) (Ici 0) t'| ≤
          C * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ i := by
  obtain ⟨-, -, hpos, -, -, -, -, -, -, -, -, -⟩ := hcur
  obtain ⟨C7, h7⟩ := hfan.leverSlow
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨CC, hCC⟩ : ∃ CC : ℝ, CC = max 1 C7 := ⟨_, rfl⟩
  have hCC1 : 1 ≤ CC := by rw [hCC]; exact le_max_left _ _
  obtain ⟨CP, hCP0, hP⟩ := ReducedSystem.flatRealizedControl_derivs_bounded (a + 1)
    (-(2 * CC + 28 * (Real.exp (-4) / flatZ))) (2 * CC + 28 * (Real.exp (-4) / flatZ)) (1 / 5)
      (8 / 5) (99 / 100) 7
    (by norm_num) (by norm_num)
  refine ⟨CP * (1 + CC) ^ (a + 1), ?_⟩
  intro i hi k hk t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hψ := (hpos k).1
  have hϖ := (hpos k).2.1
  have hψle : T.pl.psi0 (k + 1) ≤ 1 / 100 := hpsi100 k hk
  obtain ⟨hc, hrunK⟩ := hT.run k hk
  obtain ⟨htD1, htD2⟩ := hrunK.tD_gt
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have ht0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rwa [hSF.t_zero] at this
  have htk0 : 0 < T.pl.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
    ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) hIk1 k hk (by omega)
  have hst' : T.StagePDEAtRing Cr k (T.pl.t (k + 1)) := hst
  obtain ⟨R, hKin, -, Kc, hH, -⟩ := hst'
  have htIn : T.pl.tIn k ≤ T.pl.t k := by
    unfold Tower.TowerData.tIn; exact hSF.t_strictMono.monotone (Nat.sub_le k 1)
  have hstrueR : ContDiffOn ℝ ∞ (T.StrueR k) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    obtain ⟨-, -, hxi, -, -⟩ :=
      fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hcore k (k + 1) hk (by omega) _ hIk1
    have hne := (Tower.K1_xiN_transport_ring T k (T.pl.t (k + 1)) R hKin hH.wf).2.2
    have hsubE : Icc (T.pl.t k) (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn k) (T.pl.t (k + 1)) :=
      Icc_subset_Icc htIn le_rfl
    have hD := (fan_step_ring_s_pot_8_aux_Dsmooth hH.wf).mono hsubE
    have hD' : ContDiffOn ℝ ∞ (fun u ↦ fderiv ℝ (T.Vlt k u) (T.nodeRel k u))
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      hD.congr fun u hu ↦ (fan_step_ring_s_pot_8_aux_DnodeAt T k _ u (htIn.trans hu.1) hu.2).symm
    have hU := uniqueDiffOn_Icc (htk0.trans htkk : (0 : ℝ) < T.pl.t (k + 1))
    have hdW : ContDiffOn ℝ ∞ (derivWithin T.pl.ψ (Icc 0 (T.pl.t (k + 1))))
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (hrunK.smooth.derivWithin hU (by norm_cast)).mono (Icc_subset_Icc ht0 le_rfl)
    have hψd : ContDiffOn ℝ ∞ (deriv T.pl.ψ) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
      refine hdW.congr fun u hu ↦ ?_
      rcases lt_or_eq_of_le hu.2 with hlt | heq
      · exact (derivWithin_of_mem_nhds (Icc_mem_nhds (htk0.trans_le hu.1) hlt)).symm
      · rw [heq]; exact (hrunK.smooth_ends.2.1.derivWithin
            (hU _ ⟨(htk0.trans htkk).le, le_rfl⟩)).symm
    exact fan_step_ring_s_pot_8_aux_strueR_smooth T k hk _ _ (hxi.mono hsubE) hD'
        (fun u hu ↦ hne u (hsubE hu)) hψd
  obtain ⟨ψref, href0, hrefl, hexc⟩ := hrunK.manoeuvre
  have hlev := lever_excursion_rows T.pl k _ (T.StrueR k) ψref htD1 htD2 ht0 hrunK.smooth hrefl hexc
      (a + 1) (by omega) hψ hψle hϖ
    hstrueR CC hCC1 (fun i _ hiN s hs ↦ by
      have h := h7 i hiN k s hs 0 (Or.inl rfl)
      have hz : (fun s' ↦ T.pl.zOf k s' 0) = fun s' ↦ T.pl.childC k (T.pl.ofSlow k s') := by
        funext s'; simp [Tower.TowerData.zOf]
      rw [hz] at h; exact h.trans (by rw [hCC]; exact le_max_right _ _))
    (hfan.childC_smooth k) (fun t' ht' ↦ hT.drive k t' ⟨ht'.1, ht'.2.le⟩) CP hCP0
    (fun σv D sv smax Cfun hσ hD hsv hsD hCf hrange hder hctl ↦
      hP (T.pl.psi0 (k + 1)) σv D sv smax CC Cfun hψ hψle hσ hD hsv hsD (by linarith) hCf
          hrange hder hctl)
  obtain ⟨hexcC, hexcB⟩ := hlev
  have hψbd : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), |T.pl.ψ u - ψref u| <
      Real.pi / 2 := by
    intro u hu
    obtain ⟨sv, σv, -, -, -, -, hpe, -⟩ := hexc
    have hslow : 0 ≤ T.pl.slow k u := by
      unfold Tower.TowerData.slow
      exact mul_nonneg (mul_nonneg hψ.le (Real.sqrt_nonneg _)) (by linarith [hu.1])
    have h := hpe _ hslow
    simp only [fan_step_ring_s_pot_8_aux_ofSlow_slow T k hϖ] at h
    rw [h]
    exact Tower.lever_tilt_eq_excursion_aux_pe_lt _ _ _ _ _ hψ (by linarith [Real.pi_gt_three]) _
  obtain ⟨-, -, -, hwin, hman⟩ :=
    fan_step_ring_s_pot_8_aux_leverR (b := b) K hK χ₀ hχ η T T k hk hrunK.agrees htD1 htD2
    hrunK.smooth hrunK.smooth_ends.1 hrunK.smooth_ends.2.1 hrunK.window_law
      (hrunK.kin_realised k hk (by omega)) Cg
    (hT.state k hk) hH.wf ψref href0 hrefl hψbd
  have hman' := hman htD2.le ψref href0 hrefl
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hτC := (hsm k le_rfl).1
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max a₀ (T.pl.t k / 2) := ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.pl.t k := by rw [ha₁]; exact max_lt ha₀ (by linarith)
  have hτC₁ : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc a₁ (T.pl.t (k + 1))) :=
    hτC.mono (Icc_subset_Icc (by rw [ha₁]; exact le_max_left _ _) le_rfl)
  have hB0 : 0 ≤ CP * (1 + CC) ^ (a + 1) * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ i := by positivity
  rcases lt_or_ge t' (T.pl.manStart (k + 1)) with htm | htm
  · have hg := SolutionConstruction.fan_kit_aux_glue (f := T.pl.tauTilt k) (i := i)
        (B := CP * (1 + CC) ^ (a + 1) * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ i)
      ha₁0 ha₁k htD1 (hτC₁.mono (Icc_subset_Icc le_rfl htD2.le)) ?_
    · exact hg t' ⟨ht'.1, htm⟩
    intro a' b' hka _ hbm x hx
    have hz : Set.EqOn (T.pl.tauTilt k) (fun _ ↦ (0 : ℝ)) (Icc a' b') := fun y hy ↦
      hwin y ⟨by linarith [hy.1], le_min (by linarith [hy.2]) (by linarith [hy.2])⟩
    rw [iteratedDerivWithin_congr hz hx]
    have h0 : iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') x = 0 := by norm_num
    rw [h0, abs_zero]
    exact hB0
  · have hg := SolutionConstruction.fan_kit_aux_glue (f := T.pl.tauTilt k) (i := i)
        (B := CP * (1 + CC) ^ (a + 1) * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ i)
      ht0 htD1 htD2 (hτC.mono (Icc_subset_Icc ha₀.le le_rfl)) ?_
    · exact hg t' ⟨htm, ht'.2⟩
    intro a' b' hma hab hbk x hx
    have heq : Set.EqOn (T.pl.tauTilt k) (fun x ↦ T.pl.ψ x - ψref x) (Icc a' b') := fun y hy ↦
      hman' y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [iteratedDerivWithin_congr heq hx,
      iteratedDerivWithin_Icc_subset hab hma.le hbk.le hexcC hx]
    exact hexcB i hi x ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Weighted bounds for the normal and tangential components of an operator along the unit wave
vector. -/
theorem fan_step_ring_s_rc_2_aux_Mterm (T : Tower.TowerData g κc Pr) (l : ℕ) (X : ℝ → (R2 →L[ℝ] R2))
    {a' b' : ℝ} (hab : a' < b') (a : ℕ)
    {K P e₀ : ℝ} {W : ℕ → ℝ} (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0)
    (hP : 0 ≤ P) (he : 0 ≤ e₀)
    (hne : ∀ y ∈ Icc a' b', T.pl.xiN l y ≠ 0) (hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a' b'))
    (hτ : Kit.Weight.Bdd P W a (T.pl.tauTilt l) (Icc a' b'))
    (hXC : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) ((X s) (e j))) (Icc a' b'))
    (hX : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W a (fun s ↦ inner ℝ (e i) ((X s) (e j))) (Icc a' b')) :
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((X s) (unitVec (T.pl.xiN l s))))
      (Icc a' b') ∧
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s))
      ((X s) (perp (unitVec (T.pl.xiN l s))))) (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * e₀) W a
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((X s) (unitVec (T.pl.xiN l s)))) (Icc a' b') ∧
    Kit.Weight.Bdd (16 * 4 ^ a * K ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ a * K * (4 * P ^ 2 + 1) + 1) ^ a) ^ 2) * e₀) W a
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((X s) (perp (unitVec (T.pl.xiN l s)))))
        (Icc a' b') := by
  have hcoord : ∀ (s : ℝ) (u w : R2), inner ℝ u ((X s) w) =
      u 0 * (w 0 * inner ℝ (e 0) ((X s) (e 0)) + w 1 * inner ℝ (e 0) ((X s) (e 1))) +
      u 1 * (w 0 * inner ℝ (e 1) ((X s) (e 0)) + w 1 * inner ℝ (e 1) ((X s) (e 1))) := by
    intro s u w
    have hw : w = w 0 • e 0 + w 1 • e 1 := by ext i; fin_cases i <;> simp [e]
    have hXw : (X s) w = w 0 • (X s) (e 0) + w 1 • (X s) (e 1) := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul]
    rw [hXw, BoussinesqBlowup.inner_coord]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : ∀ q : Fin 2, ((X s) (e q)) 0 = inner ℝ (e 0) ((X s) (e q)) := fun q ↦ by
      rw [BoussinesqBlowup.inner_coord]; simp [e]
    have h1 : ∀ q : Fin 2, ((X s) (e q)) 1 = inner ℝ (e 1) ((X s) (e q)) := fun q ↦ by
      rw [BoussinesqBlowup.inner_coord]; simp [e]
    rw [h0 0, h0 1, h1 0, h1 1]
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN l s)) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦ (-Real.sin (T.pl.tauTilt l s)) • (e 0 : R2) +
        Real.cos (T.pl.tauTilt l s) • e 1) (Icc a' b') :=
      ((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const)
    exact h.congr fun s hs ↦ (fan_frame T.pl l l s (hne s hs) (hne s hs) 0).1
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.pl.xiN l s))) (Icc a' b') := by
    have hp : ContDiff ℝ ∞ (fun v : R2 ↦ perp v) := by
      have : (fun v : R2 ↦ perp v) = fun v ↦ (-(v 1)) • (e 0 : R2) + (v 0) • e 1 := by rfl
      rw [this]
      exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.neg.smul contDiff_const).add
        ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const))
    exact hp.comp_contDiffOn huC
  have hcoC : ∀ (p : Fin 2) {v : ℝ → R2}, ContDiffOn ℝ ∞ v (Icc a' b') →
      ContDiffOn ℝ ∞ (fun s ↦ v s p) (Icc a' b') :=
    fun p v hv ↦ (EuclideanSpace.proj p : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  have hsmooth : ∀ {v w : ℝ → R2}, ContDiffOn ℝ ∞ v (Icc a' b') → ContDiffOn ℝ ∞ w (Icc a' b') →
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (v s) ((X s) (w s))) (Icc a' b') := by
    intro v w hv hw
    have h := ((hcoC 0 hv).mul (((hcoC 0 hw).mul (hXC 0 0)).add ((hcoC 1 hw).mul (hXC 0 1)))).add
      ((hcoC 1 hv).mul (((hcoC 0 hw).mul (hXC 1 0)).add ((hcoC 1 hw).mul (hXC 1 1))))
    exact h.congr fun s _ ↦ hcoord s (v s) (w s)
  refine ⟨hsmooth huC huC, hsmooth huC hpC, ?_⟩
  have hz : Kit.Weight.Bdd 0 W a (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') := by
    intro m _ y _
    have h0 : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') y = 0 := by norm_num
    rw [h0, abs_zero, zero_mul]
  have hXC' : ∀ i j : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (e i) ((X s - (fun _ : ℝ ↦ (0 : ℝ)) s • Layer.shearCLM (T.pl.xi l s)) (e j)))
        (Icc a' b') :=
    fun i j ↦ (hXC i j).congr fun s _ ↦ by simp
  have hX' : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W a
      (fun s ↦ inner ℝ (e i) ((X s - (fun _ : ℝ ↦ (0 : ℝ)) s • Layer.shearCLM (T.pl.xi l s)) (e j)))
        (Icc a' b') := by
    intro i j m hm y hy
    have heq : Set.EqOn (fun s ↦
        inner ℝ (e i) ((X s - (fun _ : ℝ ↦ (0 : ℝ)) s • Layer.shearCLM (T.pl.xi l s)) (e j)))
        (fun s ↦ inner ℝ (e i) ((X s) (e j))) (Icc a' b') := fun s _ ↦ by simp
    rw [iteratedDerivWithin_congr heq hy]; exact hX i j m hm y hy
  obtain ⟨h1, h2, -, -⟩ := fan_frame_entries_bdd T.pl l l X (fun _ ↦ 0) hab a hW hW0 hP le_rfl he
      hne hne hτC hτC
    contDiffOn_const hXC' hτ hτ hz hX'
  refine ⟨fun m hm y hy ↦ (h2 m hm y hy).trans (le_of_eq (by ring)), fun m hm y hy ↦
      (h1 m hm y hy).trans (le_of_eq (by ring))⟩

/-- Young-type shift of the fan weights: `ψ₀ varpiS Ufan_(l-1) k m ≤ 2 Ufan_(l-1) k (m+1)`. -/
private theorem fan_step_ring_s_rc_2_aux_youngShift (T : Tower.TowerData g κc Pr)
    (hpos : ∀ l, 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l)
    (hϖmono : ∀ l l', l ≤ l' → T.pl.varpiS l ≤ T.pl.varpiS l')
    (hcur_eq : ∀ l k i, l ≤ k → T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (l k m : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) (hψ1 : ∀ j, j ≤ k → T.pl.psi0 (j + 1) ≤ 1) :
    T.pl.psi0 (l + 1) * T.pl.varpiS l * T.pl.Ufan (l - 1) k m ≤
      2 * T.pl.Ufan (l - 1) k (m + 1) := by
  have hψ0 := (hpos (l - 1)).1
  have hL : T.pl.psi0 (l - 1 + 1) * (T.pl.psi0 (l + 1) * T.pl.varpiS l * T.pl.Ufan (l - 1) k m) =
      T.pl.psi0 (l + 1) * T.pl.varpiS l * ∑ j ∈ Finset.Icc (l - 1) k,
        T.pl.psi0 (j + 1) * T.pl.varpiS j ^ m := by
    grind
  have hR : T.pl.psi0 (l - 1 + 1) * (2 * T.pl.Ufan (l - 1) k (m + 1)) =
      2 * ∑ j ∈ Finset.Icc (l - 1) k, T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) := by grind
  refine le_of_mul_le_mul_left ?_ hψ0
  rw [hL, hR]
  have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc (l - 1) k, f j =
      f (l - 1) + ∑ j ∈ Finset.Icc l k, f j := by
    intro f
    have : Finset.Icc (l - 1) k = insert (l - 1) (Finset.Icc l k) := by grind
    rw [this, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hnn : ∀ j, 0 ≤ T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) := fun j ↦
    mul_nonneg (hpos j).1.le (pow_nonneg (hpos j).2.1.le _)
  have hyoung : T.pl.psi0 (l + 1) * T.pl.varpiS l * ∑ j ∈ Finset.Icc l k,
      T.pl.psi0 (j + 1) * T.pl.varpiS j ^ m ≤
      ∑ j ∈ Finset.Icc l k, T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjl : l ≤ j := (Finset.mem_Icc.1 hj).1
    have h1 : T.pl.psi0 (l + 1) * T.pl.varpiS l ≤ 1 * T.pl.varpiS j :=
      mul_le_mul (hψ1 l hlk) (hϖmono l j hjl) (hpos l).2.1.le zero_le_one
    calc T.pl.psi0 (l + 1) * T.pl.varpiS l * (T.pl.psi0 (j + 1) * T.pl.varpiS j ^ m)
        ≤ (1 * T.pl.varpiS j) * (T.pl.psi0 (j + 1) * T.pl.varpiS j ^ m) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hpos j).1.le (pow_nonneg (hpos j).2.1.le _))
      _ = T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) := by ring
  have hold : T.pl.psi0 (l + 1) * T.pl.varpiS l *
      (T.pl.psi0 (l - 1 + 1) * T.pl.varpiS (l - 1) ^ m) ≤
      ∑ j ∈ Finset.Icc l k, T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) := by
    have h1 : T.pl.psi0 (l - 1 + 1) * T.pl.varpiS (l - 1) ^ m ≤ 1 * T.pl.varpiS l ^ m :=
      mul_le_mul (hψ1 (l - 1) (by omega))
        (pow_le_pow_left₀ (hpos _).2.1.le (hϖmono (l - 1) l (by omega)) m)
        (pow_nonneg (hpos _).2.1.le _) zero_le_one
    calc T.pl.psi0 (l + 1) * T.pl.varpiS l * (T.pl.psi0 (l - 1 + 1) * T.pl.varpiS (l - 1) ^ m)
        ≤ T.pl.psi0 (l + 1) * T.pl.varpiS l * (1 * T.pl.varpiS l ^ m) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hpos l).1.le (hpos l).2.1.le)
      _ = T.pl.psi0 (l + 1) * T.pl.varpiS l ^ (m + 1) := by ring
      _ ≤ ∑ j ∈ Finset.Icc l k, T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) :=
          Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_Icc.2 ⟨le_rfl, hlk⟩)
  have hsub : ∑ j ∈ Finset.Icc l k, T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) ≤
      ∑ j ∈ Finset.Icc (l - 1) k, T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m + 1) := by grind
  rw [hsplit (fun j ↦ T.pl.psi0 (j + 1) * T.pl.varpiS j ^ m), mul_add]
  linarith

set_option maxHeartbeats 800000 in
-- 278517 heartbeats: 24 `linarith`, 8 `nlinarith`, 7 `omega`; 242-line proof, 36-line statement
/-- The `(a+1)`-th time derivative of the rotation rate `Omega_l` is at most `C σ_flat Ufan`. -/
theorem fan_step_ring_s_for_3_aux_shear (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hcur : ((∀ l l', l ≤ l' → T.pl.psi0 (l' + 1) ≤ T.pl.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.pl.varpiS l ≤ T.pl.varpiS l') ∧
    (∀ l, 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ C * T.pl.varpiS l ∧
      T.pl.varpiS l ≤ C * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.pl.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.pl.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
      T.pl.psi0 (l + 1) * T.pl.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.pl.varpiS l' * T.pl.Ufan l k i ≤ T.pl.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.pl.varpiS l' ^ (i + 1) ≤
      C * T.pl.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.pl.Ufan l k a ≤ C * T.pl.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤ C)))
    (hbase_shear : ∀ k, 1 ≤ k → ∀ u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      HasDerivAt (T.pl.Omega 0) (κc * T.pl.Agrad 0 u * Real.sin (T.pl.tauTilt 0 u)) u)
    (hEOm : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (EOm T l) (Icc a' b') ∧
        Kit.Weight.Bdd (C * T.pl.sigmaFlat l * T.pl.varpiS l) (fun m ↦ T.pl.Ufan lam k m) a
          (EOm T l) (Icc a' b')) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.pl.Omega l) (Ici 0) t'| ≤
          C * T.pl.sigmaFlat l * T.pl.Ufan l k (a + 1) := by
  obtain ⟨_, _, hpos, ⟨Cσ, hσ⟩, _, ⟨CU, hU⟩, hcur_eq, hterm, hshift, -, -, -⟩ := hcur
  obtain ⟨C1, h1⟩ := hfan.tilt
  obtain ⟨C2, h2⟩ := hfan.shear
  obtain ⟨C3, h3⟩ := hfan.logA
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hκ := hT.kpos
  set P : ℝ := |C1| with hP
  set cS : ℝ := (P + 1) * (2 ^ a * CU * (P ^ 2 + 1) + 1) ^ a with hcS
  set cA : ℝ := (2 ^ a * CU * |C3| + 1) ^ a with hcA
  obtain ⟨CE, hCE0, hEOm'⟩ := hEOm
  refine ⟨2 ^ a * CU * 8 * cA * P * cS * Cσ + CE + |C2|, ?_⟩
  intro k hk l hl t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hψl : 0 < T.pl.psi0 (l + 1) := (hpos l).1
  have hϖl : 0 < T.pl.varpiS l := (hpos l).2.1
  have hσl : 0 < T.pl.sigmaFlat l := (hpos l).2.2
  have hψle : T.pl.psi0 (l + 1) ≤ 1 := by
    have :=
      ((Tower.schedule_sizes_ring (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cg (k + 1)
          (hT.state (k + 1) hk1)).1 (l + 1) (by omega) (by omega)).2.1
    linarith
  have hUK : Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan l k i) := hU l k hl
  have hCU : 0 < CU := hUK.K_pos
  have hU0 : 1 ≤ T.pl.Ufan l k 0 := by
    have h := hterm l k 0 hl l (Finset.mem_Icc.2 ⟨le_rfl, hl⟩)
    rw [pow_zero, mul_one] at h
    exact le_of_mul_le_mul_left (by linarith) hψl
  have hCσ : 0 ≤ Cσ := by
    have h := (hσ l).1
    have : 0 < T.pl.sigmaFlat l * T.pl.psi0 (l + 1) := mul_pos hσl hψl
    nlinarith
  have hP0 : 0 ≤ P := abs_nonneg _
  have htk0 : 0 < T.pl.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  obtain ⟨hτC, hΩC, hAC, -⟩ := hsm l hl
  set a₁ : ℝ := max a₀ (T.pl.t k / 2)
  have ha₁0 : 0 ≤ a₁ := le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.pl.t k := max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (le_max_left _ _) le_rfl
  set F : ℝ := 2 ^ a * CU * 8 * cA * P * cS * Cσ * T.pl.sigmaFlat l with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hgoal := fan_kit_aux_glue (f := T.pl.Omega l) (i := a + 1)
      (B := (F + (CE + |C2|) * T.pl.sigmaFlat l) * T.pl.Ufan l k (a + 1))
    ha₁0 ha₁k htkk (hΩC.mono hsub₁) ?_
  · have := hgoal t' ht'
    calc |iteratedDerivWithin (a + 1) (T.pl.Omega l) (Ici 0) t'| ≤
          (F + (CE + |C2|) * T.pl.sigmaFlat l) * T.pl.Ufan l k (a + 1) := this
      _ = (2 ^ a * CU * 8 * cA * P * cS * Cσ + CE + |C2|) * T.pl.sigmaFlat l *
          T.pl.Ufan l k (a + 1) := by rw [hF]; ring
  intro a' b' hka hab hbk x hx
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ y < T.pl.Tstar ∧
      y ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.2],
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  set a₂ : ℝ := (T.pl.t k + a') / 2 with ha₂
  have ha₂k : T.pl.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have hsub₂ : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hsubJ : Icc a' b' ⊆ Icc a₂ (T.pl.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hAwin : ∀ y ∈ Icc a₂ (T.pl.t (k + 1)), T.pl.Aflat l / 2 ≤ T.pl.Agrad l y ∧
      T.pl.Agrad l y ≤ 8 * T.pl.Aflat l := by
    intro y hy
    have hyI : y ∈ T.pl.I k := ⟨by linarith [hy.1], hy.2⟩
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · subst hl0
      have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl y).2.2.1
      have h2 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl (T.pl.t 0)).2.2.1
      have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := h2
      rw [h1, hA0]
      have := T.pl.base.A0_ge
      constructor <;> linarith
    · have hL := (hT.older k hk y hyI l hl1 hl).1
      have htl : T.pl.t l ≤ y := (hSF.t_strictMono.monotone hl).trans (by linarith [hy.1])
      exact hL.L.A_window y ⟨by
        change T.pl.t (l - 1) ≤ y
        exact (hSF.t_strictMono.monotone (show l - 1 ≤ k by omega)).trans (by linarith [hy.1]),
            le_rfl⟩ htl
  have hAflat : 0 < T.pl.Aflat l := hSF.A_pos l
  have hApos : ∀ y ∈ Icc a₂ (T.pl.t (k + 1)), 0 < T.pl.Agrad l y := fun y hy ↦ by
    linarith [(hAwin y hy).1]
  have hAC₂ : ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a₂ (T.pl.t (k + 1))) := hAC.mono hsub₂
  have hlogC₂ : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.pl.Agrad l x)) (Icc a₂ (T.pl.t (k + 1))) :=
    hAC₂.log fun y hy ↦ (hApos y hy).ne'
  have hτC₂ : ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a₂ (T.pl.t (k + 1))) := hτC.mono hsub₂
  have hΩCJ : ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a' b') := (hΩC.mono hsub₂).mono hsubJ
  have hACJ : ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a' b') := hAC₂.mono hsubJ
  have hτCJ : ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a' b') := hτC₂.mono hsubJ
  have hlogCJ : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.pl.Agrad l x)) (Icc a' b') := hlogC₂.mono hsubJ
  have hUJ := uniqueDiffOn_Icc hab
  have hτB : Kit.Weight.Bdd (P * T.pl.psi0 (l + 1)) (fun i ↦ T.pl.Ufan l k i) a (T.pl.tauTilt l)
      (Icc a' b') := by
    refine fan_kit_aux_read hτC₂ (by linarith) ha₂a hab hbk fun i hi y hy ↦ ?_
    have h := h1 i hi k hk l hl y (hJ y hy).2.2 (hJ y hy).2.1
    rw [← hcur_eq l k i hl] at h
    calc |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) y| ≤
          C1 * (T.pl.psi0 (l + 1) * T.pl.Ufan l k i) := h
      _ ≤ |C1| * (T.pl.psi0 (l + 1) * T.pl.Ufan l k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hψl.le (hUK.pos i).le)
      _ = P * T.pl.psi0 (l + 1) * T.pl.Ufan l k i := by rw [hP]; ring
  have hsinB : Kit.Weight.Bdd (P * T.pl.psi0 (l + 1) * cS) (fun i ↦ T.pl.Ufan l k i) a (fun x ↦
      Real.sin (T.pl.tauTilt l x)) (Icc a' b') := by
    have hPψ : 0 ≤ P * T.pl.psi0 (l + 1) := mul_nonneg hP0 hψl.le
    have h := (fan_kit_aux_sincos hab hUK hU0 hτCJ hPψ a hτB).1
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ (hUK.pos m).le)
    apply mul_le_mul_of_nonneg_left _ hPψ
    have hle : P * T.pl.psi0 (l + 1) ≤ P := by nlinarith
    rw [hcS]
    apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hCU.le)
        (by nlinarith : (0 : ℝ) ≤ P ^ 2 - (P * T.pl.psi0 (l + 1)) ^ 2)]
  set h : ℝ → ℝ := derivWithin (fun x ↦ Real.log (T.pl.Agrad l x)) (Icc a' b') with hh
  have hhC : ContDiffOn ℝ ∞ h (Icc a' b') := hlogCJ.derivWithin hUJ (by norm_cast)
  have hAd : ∀ y ∈ Icc a' b',
      HasDerivWithinAt (T.pl.Agrad l) (h y * T.pl.Agrad l y) (Icc a' b') y := by
    intro y hy
    have hyA : 0 < T.pl.Agrad l y := hApos y (hsubJ hy)
    have hd : HasDerivWithinAt (T.pl.Agrad l) (derivWithin (T.pl.Agrad l) (Icc a' b') y)
        (Icc a' b') y :=
      ((hACJ.differentiableOn (by simp)) y hy).hasDerivWithinAt
    have hlog := hd.log hyA.ne'
    have : h y = derivWithin (T.pl.Agrad l) (Icc a' b') y / T.pl.Agrad l y := by
      rw [hh]; exact hlog.derivWithin (hUJ y hy)
    refine hd.congr_deriv ?_
    rw [this]; field_simp
  have hAB : Kit.Weight.Bdd (8 * T.pl.Aflat l * cA) (fun i ↦ T.pl.Ufan l k i) a (T.pl.Agrad l)
      (Icc a' b') := by
    have h0 : ∀ y ∈ Icc a' b', |T.pl.Agrad l y| ≤ 8 * T.pl.Aflat l * T.pl.Ufan l k 0 := by
      intro y hy
      rw [abs_of_pos (hApos y (hsubJ hy))]
      calc T.pl.Agrad l y ≤ 8 * T.pl.Aflat l := (hAwin y (hsubJ hy)).2
        _ ≤ 8 * T.pl.Aflat l * T.pl.Ufan l k 0 := by nlinarith
    have hrows : ∀ m, m + 1 ≤ a → ∀ y ∈ Icc a' b', |iteratedDerivWithin m h (Icc a' b') y| ≤
        |C3| * T.pl.Ufan l k (m + 1) := by
      intro m hm y hy
      have heq : iteratedDerivWithin m h (Icc a' b') y =
          iteratedDerivWithin (m + 1) (fun x ↦ Real.log (T.pl.Agrad l x)) (Icc a' b') y := by
        rw [hh, iteratedDerivWithin_succ']
      rw [heq, iteratedDerivWithin_Icc_subset hab ha₂a.le hbk.le hlogC₂ hy]
      have hev : Icc a₂ (T.pl.t (k + 1)) =ᶠ[nhds y] Ici 0 := by
        have h1' : Ioo a₂ (T.pl.t (k + 1)) ∈ nhds y :=
          Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
        filter_upwards [h1'] with z hz
        simp only [eq_iff_iff]
        exact ⟨fun _ ↦ (by linarith [hz.1] : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
      rw [iteratedDerivWithin_congr_set hev]
      have := h3 (m + 1) (by omega) (by omega) k hk l hl y (hJ y hy).2.2 (hJ y hy).2.1
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hUK.pos _).le)
    have := fan_kit_aux_ode hab hUK hACJ hhC hAd (abs_nonneg C3) h0 a hrows
    rwa [hcA]
  have hprod := Kit.Weight.Bdd.mul hab hUK (hACJ.of_le (by norm_cast; exact le_top))
    ((Real.contDiff_sin.comp_contDiffOn hτCJ).of_le (by norm_cast; exact le_top)) hAB hsinB
  have hprodκ :=
    Kit.Weight.Bdd.const_mul hab κc
        ((hACJ.mul (Real.contDiff_sin.comp_contDiffOn hτCJ)).of_le
          (by norm_cast; exact le_top)) hprod
  have hsize : |κc| * (2 ^ a * CU * (8 * T.pl.Aflat l * cA) * (P * T.pl.psi0 (l + 1) * cS)) ≤
      F * T.pl.varpiS l := by
    rw [abs_of_pos hκ, hF]
    have hσ2 : κc * T.pl.Aflat l = T.pl.sigmaFlat l ^ 2 := by
      rw [Tower.TowerData.sigmaFlat, Real.sq_sqrt (mul_nonneg hκ.le hAflat.le)]
    have h1' := (hσ l).1
    calc κc * (2 ^ a * CU * (8 * T.pl.Aflat l * cA) * (P * T.pl.psi0 (l + 1) * cS))
        = 2 ^ a * CU * 8 * cA * P * cS * T.pl.sigmaFlat l *
          (T.pl.sigmaFlat l * T.pl.psi0 (l + 1)) := by
          grind
      _ ≤ 2 ^ a * CU * 8 * cA * P * cS * T.pl.sigmaFlat l * (Cσ * T.pl.varpiS l) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = 2 ^ a * CU * 8 * cA * P * cS * Cσ * T.pl.sigmaFlat l * T.pl.varpiS l := by ring
  have hrate : Kit.Weight.Bdd F (fun i ↦ T.pl.Ufan l k (i + 1)) a (fun x ↦
      κc * (T.pl.Agrad l x * Real.sin (T.pl.tauTilt l x)))
      (Icc a' b') := by
    refine fan_kit_aux_toRate (ρ := T.pl.varpiS l) ?_ hF0 (fun i _ ↦ hshift l l k i le_rfl hl)
    exact fun m hm y hy ↦ (hprodκ m hm y hy).trans (mul_le_mul_of_nonneg_right hsize (hUK.pos m).le)
  have h0Ω : ∀ y ∈ Icc a' b', |T.pl.Omega l y| ≤
      (F + (CE + |C2|) * T.pl.sigmaFlat l) * T.pl.Ufan l k 0 := by
    intro y hy
    have := h2 0 (Nat.zero_le _) k hk l hl y (hJ y hy).2.2 (hJ y hy).2.1
    simp only [iteratedDerivWithin_zero] at this
    have hCEσ : 0 ≤ CE * T.pl.sigmaFlat l := mul_nonneg hCE0 hσl.le
    calc |T.pl.Omega l y| ≤ C2 * T.pl.sigmaFlat l * T.pl.Ufan l k 0 := this
      _ ≤ |C2| * T.pl.sigmaFlat l * T.pl.Ufan l k 0 := by
          apply mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) hσl.le) (by linarith)
      _ ≤ (F + (CE + |C2|) * T.pl.sigmaFlat l) * T.pl.Ufan l k 0 := by nlinarith
  have hrate' : Kit.Weight.Bdd (F + |C2| * T.pl.sigmaFlat l) (fun i ↦ T.pl.Ufan l k (i + 1)) a
      (fun x ↦ κc * (T.pl.Agrad l x * Real.sin (T.pl.tauTilt l x))) (Icc a' b') :=
    fun m hm y hy ↦ (hrate m hm y hy).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C2]) (hUK.pos _).le)
  rcases Nat.eq_zero_or_pos l with hl0 | hl1
  · subst hl0
    have hq : ∀ y ∈ Icc a' b',
        HasDerivWithinAt (T.pl.Omega 0) (κc * (T.pl.Agrad 0 y * Real.sin (T.pl.tauTilt 0 y)))
        (Icc a' b') y := by
      intro y hy
      have := hbase_shear k hk y (hJ y hy).1
      rw [mul_assoc] at this
      exact this.hasDerivWithinAt
    have hrate'' : Kit.Weight.Bdd (F + (CE + |C2|) * T.pl.sigmaFlat 0) (fun i ↦
        T.pl.Ufan 0 k (i + 1)) a
        (fun x ↦ κc * (T.pl.Agrad 0 x * Real.sin (T.pl.tauTilt 0 x))) (Icc a' b') :=
      fun m hm y hy ↦ (hrate' m hm y hy).trans (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg hCE0 hσl.le]) (hUK.pos _).le)
    have hfin := Kit.Weight.Bdd.of_deriv hab hq hrate'' h0Ω
    exact hfin (a + 1) le_rfl x hx
  · have ha'k : T.pl.t k < a' := (hJ a' ⟨le_rfl, hab.le⟩).1.1
    have hb'k : b' < T.pl.t (k + 1) := (hJ b' ⟨hab.le, le_rfl⟩).1.2
    obtain ⟨hEC, hEB⟩ := hEOm' k hk l hl a' b' ha'k hab hb'k l hl1 le_rfl
    have hErate : Kit.Weight.Bdd (CE * T.pl.sigmaFlat l) (fun i ↦ T.pl.Ufan l k (i + 1)) a (EOm T l)
        (Icc a' b') := by
      intro m hm y hy
      refine (hEB m hm y hy).trans ?_
      have hsh := hshift l l k m le_rfl hl
      have : CE * T.pl.sigmaFlat l * T.pl.varpiS l * T.pl.Ufan l k m =
          CE * T.pl.sigmaFlat l * (T.pl.varpiS l * T.pl.Ufan l k m) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsh (mul_nonneg hCE0 hσl.le)
    have hfC : ContDiffOn ℝ a (fun x ↦
        κc * (T.pl.Agrad l x * Real.sin (T.pl.tauTilt l x))) (Icc a' b') :=
      (contDiffOn_const.mul (hACJ.mul (Real.contDiff_sin.comp_contDiffOn hτCJ))).of_le
        (by norm_cast; exact le_top)
    have hsum := Kit.Weight.Bdd.add hab hfC (hEC.of_le (by norm_cast; exact le_top)) hrate' hErate
    have hsum' : Kit.Weight.Bdd (F + (CE + |C2|) * T.pl.sigmaFlat l) (fun i ↦
        T.pl.Ufan l k (i + 1)) a
        (fun x ↦ κc * (T.pl.Agrad l x * Real.sin (T.pl.tauTilt l x)) + EOm T l x) (Icc a' b') :=
      fun m hm y hy ↦ (hsum m hm y hy).trans (le_of_eq (by ring))
    have hq : ∀ y ∈ Icc a' b', HasDerivWithinAt (T.pl.Omega l)
        (κc * (T.pl.Agrad l y * Real.sin (T.pl.tauTilt l y)) + EOm T l y) (Icc a' b') y := by
      intro y hy
      have :=
        (fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk y (hJ y hy).1 (hJ y hy).2.1).2.1
            l hl1 hl
      rw [mul_assoc] at this
      exact this.hasDerivWithinAt
    have hfin := Kit.Weight.Bdd.of_deriv hab hq hsum' h0Ω
    exact hfin (a + 1) le_rfl x hx

set_option maxHeartbeats 800000 in
-- 373292 heartbeats: 33 `omega`, 8 `nlinarith`, 20 `linarith`; 248-line proof, 54-line statement
/-- The `(a+1)`-th time derivative of `log |ξ_l|` is at most `C Ufan_(l-1)`. -/
theorem fan_step_ring_s_rc_2_aux_xinorm (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hcur : ((∀ l l', l ≤ l' → T.pl.psi0 (l' + 1) ≤ T.pl.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.pl.varpiS l ≤ T.pl.varpiS l') ∧
    (∀ l, 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ C * T.pl.varpiS l ∧
      T.pl.varpiS l ≤ C * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.pl.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.pl.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
      T.pl.psi0 (l + 1) * T.pl.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.pl.varpiS l' * T.pl.Ufan l k i ≤ T.pl.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.pl.varpiS l' ^ (i + 1) ≤
      C * T.pl.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.pl.Ufan l k a ≤ C * T.pl.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤ C)))
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) a (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hE : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → l' < k →
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') ∧
        ∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
          (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b'))
    (hET : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i j : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦ inner ℝ (e i) ((Mgrad T l s) (e j))) (Icc a' b')) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin (a + 1) (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Ici 0) t'| ≤
          C * T.pl.Ufan (l - 1) k (a + 1) := by
  obtain ⟨M, hM1, hread⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
  obtain ⟨Mc, hMc0, hMc⟩ := hconj
  obtain ⟨C0, hC00, hErows⟩ := hE
  obtain ⟨CM2, hCM20, hMrows⟩ := hET
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, _, ⟨_, _⟩, hcur_eq, _, hshift, ⟨C10, h10⟩, -, -⟩ := hcur
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hM0 : 0 ≤ M := by linarith
  have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.pl.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.pl.sigmaFlat m := fun m ↦ (hpos m).2.2
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M + |Cσ| + |C10| + Mc + C0 + CM2 + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hMcN : Mc ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hCM2N : CM2 ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hC0N : C0 ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hN0 : 0 ≤ N := by linarith
  have hMN : M ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hCσN : |Cσ| ≤ N := by rw [hNdef]; linarith [abs_nonneg C10]
  have hC10N : |C10| ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ]
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE = 16 * 4 ^ a * M ^ 2 * ((2 * (2 * N) + 1) ^ 4 *
      ((2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a) ^ 2) := ⟨_, rfl⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  refine ⟨2 * N ^ 5 * cE + 2 * N * cE, ?_⟩
  intro k hk l hl1 hl t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hψle : ∀ m, m ≤ k → T.pl.psi0 (m + 1) ≤ 1 := fun m hm ↦ by
    have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    obtain ⟨-, -, hst, -, -⟩ :=
      hT.older (k + 1) hk1 (T.pl.t (k + 1)) hIk1 (m + 1) (by omega) (by omega)
    have hst' : T.StagePDEAtRing Cr (m + 1) (T.pl.t (k + 1)) := hst
    obtain ⟨R, -, -, Kc, hH, -⟩ := hst'
    have h := hH.gauge.psi0_le
    change (T.pl.P (m + 1)).psi0 ≤ 1
    norm_num at h ⊢
    linarith
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have htkm : T.pl.t (k - 1) < T.pl.t k := hSF.t_strictMono (by omega)
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hne : ∀ y ∈ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)), T.pl.xiN l y ≠ 0 := fun y hy ↦
    fan_read1_ring_s_for_2_aux_xi_ne NStar Cr Cg K hK χ₀ hχ η T hT k l hl1 (by omega) y
      ⟨(hSF.t_strictMono.monotone (show l - 1 ≤ k - 1 by omega)).trans hy.1, hy.2⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max a₀ ((T.pl.t (k - 1) + T.pl.t k) / 2) := ⟨_, rfl⟩
  have ht0le : 0 ≤ T.pl.t (k - 1) := by
    have := hSF.t_strictMono.monotone (Nat.zero_le (k - 1)); rwa [hSF.t_zero] at this
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.pl.t k := by rw [ha₁]; exact max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact le_max_left _ _) le_rfl
  have hsub₁' : Icc a₁ (T.pl.t (k + 1)) ⊆ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)) le_rfl
  have hξC₁ : ContDiffOn ℝ ∞ (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Icc a₁ (T.pl.t (k + 1))) :=
    ((hsm l hl).2.2.2.mono hsub₁).log fun y hy ↦ (norm_ne_zero_iff.2 (hne y (hsub₁' hy)))
  have hgoal := fan_kit_aux_glue (f := fun x ↦ Real.log ‖T.pl.xiN l x‖) (i := a + 1)
    (B := (2 * N ^ 5 * cE + 2 * N * cE) * T.pl.Ufan (l - 1) k (a + 1)) ha₁0 ha₁k htkk hξC₁ ?_
  · exact hgoal t' ht'
  intro a' b' hka hab hbk x hx
  obtain ⟨hneJ, hsmJ, hW, hW0, hτold, hτyoung, -, _, -⟩ :=
    hread k hk (l - 1) (by omega) a' b' hka hab hbk
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ y < T.pl.Tstar ∧
      y ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
      lt_trans (by linarith [hy.2]) (hSF.t_lt (k + 1)),
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hUJ := uniqueDiffOn_Icc hab
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    exact_mod_cast le_top
  have hcΩC : ∀ l', l' ≤ l - 1 →
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') :=
    fun l' hl' ↦ (hMc k hk (l - 1) (by omega) a' b' hka hab hbk l' hl').2.1
  have hcΩN : ∀ l', l' ≤ l - 1 →
      Kit.Weight.Bdd (N * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan (l - 1) k i) a
      (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := fun l' hl' m hm y hy ↦
    ((hMc k hk (l - 1) (by omega) a' b' hka hab hbk l' hl').2.2.2 m hm y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMcN (hσp l').le) (hW.pos m).le)
  have hEN : ∀ l', l' ≤ l - 1 → l' < k → ∀ i j : Fin 2,
      Kit.Weight.Bdd (N * T.pl.psi0 (l' + 1) * T.pl.varpiS l') (fun i ↦ T.pl.Ufan (l - 1) k i) a
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e j)))
        (Icc a' b') :=
    fun l' hl' hl'k i j m hm y hy ↦
      ((hErows k hk (l - 1) (by omega) a' b' hka hab hbk l' hl' hl'k).2 i j m hm y hy).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0N (hψ l').le) (hϖ l').le)
        (hW.pos m).le)
  have hterm' : ∀ l' ∈ Finset.range l, Kit.Weight.Bdd (2 * N ^ 4 * cE * T.pl.varpiS l') (fun i ↦
      T.pl.Ufan (l - 1) k i) a
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s))))
        (Icc a' b') := by
    intro l' hl'm
    have hl' : l' ≤ l - 1 := by have := Finset.mem_range.1 hl'm; omega
    have hψl' := hψ l'
    have hϖl' := hϖ l'
    have hσl' := hσp l'
    have hP0 : 0 ≤ M * T.pl.psi0 (l' + 1) := mul_nonneg hM0 (hψ l').le
    have hτl : Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan (l - 1) k i) a
        (T.pl.tauTilt l) (Icc a' b') := by
      have h := hτyoung l (by omega) hl
      have hψll : T.pl.psi0 (l - 1 + 1) ≤ T.pl.psi0 (l' + 1) := hψmono l' (l - 1) hl'
      exact fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hψll hM0) (hW.pos m).le)
    have h :=
      (fan_entry_rows T.pl (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Reg.siteD T.pl l') l l'
          hab a hW hW0 hP0
      (mul_nonneg hN0 (hσp l').le)
      (mul_nonneg (mul_nonneg hN0 (hψ l').le) (hϖ l').le) (hneJ l (by omega)) (hneJ l' (by omega))
      (hsmJ l hl).1 (hsmJ l' (by omega)).1 (hcΩC l' hl') (hsmJ l' (by omega)).2.2.2.2
      hτl (hτold l' hl') (hcΩN l' hl') (hEN l' hl' (by omega))).2.1
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ (hW.pos m).le)
    have hPle : M * T.pl.psi0 (l' + 1) ≤ 2 * N := by nlinarith [hψle l' (by omega)]
    have hc_le : 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.pl.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ a * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) ≤ cE := by
      rw [hcE]
      have hq : (2 * (M * T.pl.psi0 (l' + 1)) + 1) ^ 4 ≤ (2 * (2 * N) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have hr : (2 ^ a * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a ≤
          (2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a := by
        apply pow_le_pow_left₀ (by positivity)
        have : (M * T.pl.psi0 (l' + 1)) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hP0 hPle 2
        nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hM0)
            (by nlinarith : (0 : ℝ) ≤ (2 * N) ^ 2 - (M * T.pl.psi0 (l' + 1)) ^ 2)]
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
        (by positivity)
    have hsize : N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) + N * T.pl.psi0 (l' + 1) *
        T.pl.varpiS l' ≤ 2 * N ^ 4 * T.pl.varpiS l' := by
      have h1' : T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1) ≤ N * T.pl.varpiS l' :=
        (hσ l').1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l').le)
      have hM2 : M * N ≤ N ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hMN hN0,
            pow_le_pow_right₀ hN1 (show 2 ≤ 3 by norm_num)]
      have b1 : (M * N) * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1)) ≤ N ^ 3 * (N * T.pl.varpiS l') :=
        mul_le_mul hM2 h1' (mul_nonneg (hσp l').le (hψ l').le) (by positivity)
      have b2 : N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' ≤ N ^ 4 * T.pl.varpiS l' := by
        have : N * T.pl.psi0 (l' + 1) ≤ N ^ 4 := by
          calc N * T.pl.psi0 (l' + 1) ≤ N * 1 := mul_le_mul_of_nonneg_left (hψle l' (by omega)) hN0
            _ ≤ N ^ 4 := by nlinarith [pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num)]
        exact mul_le_mul_of_nonneg_right this (hϖ l').le
      nlinarith
    calc 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.pl.psi0 (l' + 1)) + 1) ^ 4 *
          ((2 ^ a * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) *
          (N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) +
            N * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
        ≤ cE * (2 * N ^ 4 * T.pl.varpiS l') := mul_le_mul hc_le hsize (by positivity) hcE0
      _ = 2 * N ^ 4 * cE * T.pl.varpiS l' := by ring
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN l s)) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.pl.tauTilt l s)) • e 0 + Real.cos (T.pl.tauTilt l s) • e 1 : R2))
        (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn (hsmJ l hl).1).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn (hsmJ l hl).1).smul contDiffOn_const))
    exact h.congr fun s hs ↦
        (fan_frame T.pl l l s (hneJ l (by omega) s hs) (hneJ l (by omega) s hs) 0).1
  have hsumC : ∀ l' ∈ Finset.range l, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s))))
        (Icc a' b') := by
    intro l' hl'm
    have hl' : l' ≤ k := by have := Finset.mem_range.1 hl'm; omega
    exact huC.inner ℝ (((hsmJ l' hl').2.2.2.1).clm_apply huC)
  have hGsum := fan_kit_aux_sum_gen hab (Finset.range l)
    (fun l' s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s))))
    (fun l' ↦ 2 * N ^ 4 * cE * T.pl.varpiS l') (fun _ i ↦ T.pl.Ufan (l - 1) k i) hsumC
      hterm' a le_rfl x hx
  have hτlN : Kit.Weight.Bdd N (fun i ↦ T.pl.Ufan (l - 1) k i) a (T.pl.tauTilt l) (Icc a' b') :=
    fun m hm y hy ↦
    (hτyoung l (by omega) hl m hm y hy).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hψle (l - 1) (by omega)) hM0).trans (by rw [mul_one]; exact hMN))
        (hW.pos m).le)
  have hMl := fan_step_ring_s_rc_2_aux_Mterm T l (fun s ↦ Mgrad T l s) hab a hW hW0 hN0
    (mul_nonneg (mul_nonneg hN0 (hψ l).le) (hϖ l).le) (hneJ l (by omega)) (hsmJ l hl).1 hτlN
    (fun i j ↦
      ((((innerSL ℝ (e i : R2)).comp
        (ContinuousLinearMap.apply ℝ R2 (e j))).contDiff.comp_contDiffOn
      (hMrows k hk (l - 1) (by omega) a' b' hka hab hbk l hl1 (by omega)).1).congr
      fun s _ ↦ by simp))
    (fun i j m hm y hy ↦ by
      have h := (hMrows k hk (l - 1) (by omega) a' b' hka hab hbk l hl1 (by omega)).2 i j m hm y hy
      rw [min_eq_left hl] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM2N (hψ l).le) (hϖ l).le)
          (hW.pos m).le))
  have hMC := hMl.1
  have hcM_le : 16 * 4 ^ a * M ^ 2 *
      ((2 * N + 1) ^ 4 * ((2 ^ a * M * (4 * N ^ 2 + 1) + 1) ^ a) ^ 2) ≤ cE := by
    rw [hcE]
    have hq : (2 * N + 1) ^ 4 ≤ (2 * (2 * N) + 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hr : (2 ^ a * M * (4 * N ^ 2 + 1) + 1) ^ a ≤
        (2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos a).le hM0)
          (by nlinarith : (0 : ℝ) ≤ (2 * N) ^ 2 - N ^ 2)]
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
      (by positivity)
  have hMB : |iteratedDerivWithin a (fun s ↦
      inner ℝ (unitVec (T.pl.xiN l s)) ((Mgrad T l s) (unitVec (T.pl.xiN l s))))
      (Icc a' b') x| ≤ 2 * N * cE * T.pl.Ufan (l - 1) k (a + 1) := by
    have h := hMl.2.2.1 a le_rfl x hx
    have hys := fan_step_ring_s_rc_2_aux_youngShift T hpos hϖmono hcur_eq l k a hl1 hl hψle
    calc _ ≤ 16 * 4 ^ a * M ^ 2 * ((2 * N + 1) ^ 4 * ((2 ^ a * M * (4 * N ^ 2 + 1) + 1) ^ a) ^ 2) *
          (N * T.pl.psi0 (l + 1) * T.pl.varpiS l) * T.pl.Ufan (l - 1) k a := h
      _ ≤ cE * (N * T.pl.psi0 (l + 1) * T.pl.varpiS l) * T.pl.Ufan (l - 1) k a :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcM_le (mul_nonneg (mul_nonneg hN0 (hψ l).le) (hϖ l).le))
            (hW.pos a).le
      _ = cE * N * (T.pl.psi0 (l + 1) * T.pl.varpiS l * T.pl.Ufan (l - 1) k a) := by ring
      _ ≤ cE * N * (2 * T.pl.Ufan (l - 1) k (a + 1)) :=
        mul_le_mul_of_nonneg_left hys (by positivity)
      _ = 2 * N * cE * T.pl.Ufan (l - 1) k (a + 1) := by ring
  have hder : ∀ y ∈ Icc a' b', derivWithin (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Icc a' b') y =
      -((∑ l' ∈ Finset.range l,
        inner ℝ (unitVec (T.pl.xiN l y)) ((Reg.siteD T.pl l' y) (unitVec (T.pl.xiN l y)))) +
        inner ℝ (unitVec (T.pl.xiN l y)) ((Mgrad T l y) (unitVec (T.pl.xiN l y)))) := by
    intro y hy
    obtain ⟨hTT, -, -, -, hD, -⟩ :=
      fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk y (hJ y hy).1 (hJ y hy).2.1
    have hd :=
      (TowerEstimates.covector_rates ((hTT l hl1 (by omega)).2.hasDerivWithinAt (s := Set.univ))
          (hneJ l (by omega) y hy)).1
    have hd' := (hasDerivWithinAt_univ.1 hd).hasDerivWithinAt (s := Icc a' b')
    rw [hd'.derivWithin (hUJ y hy), add_apply, inner_add_right, hD l (by omega), fan_kit_aux_Jdiag,
      mul_zero, zero_add]
  have hcongr : iteratedDerivWithin (a + 1) (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Icc a' b') x =
      iteratedDerivWithin a (fun y ↦ -((∑ l' ∈ Finset.range l,
        inner ℝ (unitVec (T.pl.xiN l y)) ((Reg.siteD T.pl l' y) (unitVec (T.pl.xiN l y)))) +
        inner ℝ (unitVec (T.pl.xiN l y)) ((Mgrad T l y) (unitVec (T.pl.xiN l y)))))
          (Icc a' b') x := by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun y hy ↦ hder y hy) hx]
  rw [hcongr, iteratedDerivWithin_fun_neg, abs_neg,
    iteratedDerivWithin_fun_add hx hUJ
      (((ContDiffOn.sum fun l' hl' ↦ hsumC l' hl').contDiffWithinAt hx).of_le (le_top' a))
      ((hMC.contDiffWithinAt hx).of_le (le_top' a)), add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hGsum.trans ?_) hMB)
  have hsumϖ : ∑ l' ∈ Finset.range l, T.pl.varpiS l' ≤ N * T.pl.varpiS (l - 1) := by
    have hs1 := h10 0 l hl1
    simp only [zero_add, pow_one] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC10N) (hϖ _).le)
  calc ∑ l' ∈ Finset.range l, 2 * N ^ 4 * cE * T.pl.varpiS l' * T.pl.Ufan (l - 1) k a
      = 2 * N ^ 4 * cE * T.pl.Ufan (l - 1) k a * ∑ l' ∈ Finset.range l, T.pl.varpiS l' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * N ^ 4 * cE * T.pl.Ufan (l - 1) k a * (N * T.pl.varpiS (l - 1)) :=
        mul_le_mul_of_nonneg_left hsumϖ (mul_nonneg (by positivity) (hW.pos a).le)
    _ = 2 * N ^ 5 * cE * (T.pl.varpiS (l - 1) * T.pl.Ufan (l - 1) k a) := by ring
    _ ≤ 2 * N ^ 5 * cE * T.pl.Ufan (l - 1) k (a + 1) :=
        mul_le_mul_of_nonneg_left (hshift (l - 1) (l - 1) k a le_rfl (by omega)) (by positivity)

end SolutionConstruction
end Ring
end EulerBlowup
