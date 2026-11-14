/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit

public import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.SiteRows

/-!
# Time rows of the conjugation factor

On stage windows the conjugation factor `conjFactor l'` and its product with `Omega l'` have
weighted rows with the fan weights (`fanBridge_conjFactor_rows`). The proof bounds the radial
coordinate of the centre (`fanBridge_conjFactor_rows_s_pot_12_aux_xcRows`) and of each node offset
(`fanBridge_conjFactor_rows_s_tr_4_aux_relShiftAll`) and assembles the rows of `(r₀ + g) / c₀`
(`fanBridge_conjFactor_rows_s_tr_4_aux_assemble`).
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

/-- On a stage window, the radial coordinate of the centre has weighted rows. -/
private theorem fanBridge_conjFactor_rows_s_pot_12_aux_stageU {Cn : ℝ → ℝ}
    (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (k a₁ : ℕ) {T₂ aS K Pτ Ccmp PΩ Ru Rq PF PG : ℝ} {Ls Lv : ℕ → ℝ} {w : ℕ → ℝ → R2}
    (H : ConjWindowHyps b T k a₁ T₂ aS K Pτ Ccmp PΩ Ru Rq PF PG Ls Lv w) :
    ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ T.xc s 1) (Icc a' b') ∧
      Kit.Weight.Bdd (PF + 2 ^ a₁ * K * Rq * PG + Ru + 3 * |g.r₀|)
        (fun i ↦ T.pl.Ufan 0 k i) (a₁ + 1) (fun s ↦ T.xc s 1) (Icc a' b') := by
  intro a' b' hka hab hbk
  obtain ⟨-, ⟨F, Gf, hFC, hGfC, hu', hFrows, hGfrows⟩, huiC, huinvJ⟩ :=
    conjWindow_rows T hB H a' b' hka hab hbk
  obtain ⟨h0k, h12, hxc, -, -, hcore, hW, hW0, -, -, -, -, hPτ, -, -, -, -, -, -, hCcmp0, -, -,
      hN0, -, hPΩ, -,
    hPF, hPG, hRu0, -, hRq0, -⟩ := H
  set W : ℕ → ℝ := fun i ↦ T.pl.Ufan 0 k i
  set u : ℝ → ℝ := fun s ↦ g.rad (T.xc s)
  have hueq : u = fun s ↦ g.r₀ + (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (T.xc s) := by
    funext s; rfl
  have hu'' : ∀ s ∈ Icc a' b', HasDerivWithinAt u (F s + Gf s * (u s)⁻¹) (Icc a' b') s := hu'
  have hKpos := hW.K_pos
  have hr0 := g.r₀_pos
  have hWnn : ∀ m, 0 ≤ W m := fun m ↦ (hW.pos m).le
  have hJsub : Icc a' b' ⊆ Icc 0 (T.pl.t (k + 1)) := Icc_subset_Icc (h0k.le.trans hka.le) hbk.le
  have hsub2 : Icc 0 (T.pl.t (k + 1)) ⊆ Icc 0 T₂ := Icc_subset_Icc le_rfl h12.le
  have top : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') → ContDiffOn ℝ (a₁ : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have hprod : Kit.Weight.Bdd (2 ^ a₁ * K * Rq * PG) (fun m ↦ W (m + 1)) a₁
      (fun s ↦ (u s)⁻¹ * Gf s) (Icc a' b') :=
    Kit.Weight.Bdd.mul_shift hab hW (top huiC) (top hGfC) huinvJ hGfrows
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ (u s)⁻¹ * Gf s) (Icc a' b') := huiC.mul hGfC
  have hrateU : Kit.Weight.Bdd (PF + 2 ^ a₁ * K * Rq * PG) (fun m ↦ W (m + 1)) a₁ (fun s ↦
      F s + (u s)⁻¹ * Gf s) (Icc a' b') :=
    Kit.Weight.Bdd.add hab (top hFC) (top hpC) hFrows hprod
  have hPF0' : 0 ≤ PF := (show (0 : ℝ) ≤ _ from by positivity).trans hPF
  have hPG0' : 0 ≤ PG := (show (0 : ℝ) ≤ _ from by positivity).trans hPG
  have hCst0 : 0 ≤ PF + 2 ^ a₁ * K * Rq * PG + Ru := by positivity
  have hx1C : ContDiffOn ℝ ∞ (fun s ↦ T.xc s 1) (Icc a' b') :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hxc.mono (hJsub.trans hsub2)))
  have hx' : ∀ s ∈ Icc a' b',
      HasDerivWithinAt (fun s ↦ T.xc s 1) (F s + (u s)⁻¹ * Gf s) (Icc a' b') s := by
    intro s hs
    have h := (hu'' s hs).sub_const g.r₀
    have hfun : (fun x ↦ u x - g.r₀) = fun x ↦ T.xc x 1 := by cas
    rw [hfun] at h
    exact h.congr_deriv (by ring)
  have hx0 : ∀ s ∈ Icc a' b', |T.xc s 1| ≤ (PF + 2 ^ a₁ * K * Rq * PG + Ru + 3 * |g.r₀|) * W 0 := by
    intro s hs
    have h1 : |T.xc s 1| ≤ ‖T.xc s‖ := by
      have := PiLp.norm_apply_le (T.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖T.xc s‖ < g.r₀ / 2 := by
      have := hcore s (hJsub hs); have := b.ell0_le; have := g.R₀_le; have := b.ell0_pos; linarith
    have h3 : |T.xc s 1| ≤ 3 * |g.r₀| := by have := le_abs_self g.r₀; linarith
    calc |T.xc s 1| ≤ 3 * |g.r₀| := h3
      _ ≤ (PF + 2 ^ a₁ * K * Rq * PG + Ru + 3 * |g.r₀|) * 1 := by linarith
      _ ≤ (PF + 2 ^ a₁ * K * Rq * PG + Ru + 3 * |g.r₀|) * W 0 :=
          mul_le_mul_of_nonneg_left hW0 (by positivity)
  refine ⟨hx1C, ?_⟩
  exact Kit.Weight.Bdd.of_deriv hab hx'
    (fun m hm x hx ↦ (hrateU m hm x hx).trans (mul_le_mul_of_nonneg_right
      (by have := hRu0; have := abs_nonneg g.r₀; linarith) (hWnn _))) hx0

/-- Core of the centre rows: the radial coordinate of the centre has weighted rows on every stage
window. -/
private theorem fanBridge_conjFactor_rows_s_pot_12_aux_mainU (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n a₁ : ℕ) (ha₁ : a₁ ≤ n + 1) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hsmooth : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
      ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1))))
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hψ1le : T.pl.psi0 1 ≤ 1)
    (hlcut : ∀ l, 1 ≤ l → ∀ k₂, 2 ≤ k₂ → l ≤ k₂ → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
        (Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
    (htilt0 : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hshear0 : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
          t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Omega 0) (Ici 0) t'| ≤ C * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i)
    (hcmp : ∀ (Kc : ℝ), 1 ≤ Kc → ∀ (Ls Lv Ls' Lv' : ℕ → ℝ),
      (∀ m, 1 ≤ m → 0 ≤ Ls m ∧ Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) →
      (∀ m, 1 ≤ m → 0 ≤ Lv m ∧ Lv m ≤
          Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) →
      (∀ m, 1 ≤ m → 0 ≤ Ls' m ∧
          Ls' m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
            (3 / 4 * (T.pl.P m).β))) →
      (∀ m, 1 ≤ m → 0 ≤ Lv' m ∧
          Lv' m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ j ≤ n + 1,
        T.pl.base.N0 * (∑ l ∈ Finset.Icc 1 k,
          Ls l ^ j * Lv l + Ls' (k + 1) ^ (j + 1) * Lv' (k + 1)) ≤
          C * T.pl.psi0 1 * T.pl.Ufan 0 k j)
    (hD : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ b.ell0 / 4)
    (hN0D : T.pl.base.N0 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) ≤ 1)
    (hϖ0 : 1 ≤ T.pl.varpiS 0) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ T.xc s 1) (Icc a' b') ∧
      Kit.Weight.Bdd Cx (fun i ↦ T.pl.Ufan 0 k i) (a₁ + 1) (fun s ↦ T.xc s 1) (Icc a' b') := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hψ1 : 0 < T.pl.psi0 1 := (hpos 0).1
  have hσ0 : 0 < T.pl.sigmaFlat 0 := (hpos 0).2.2
  have hN0 : 0 < T.pl.base.N0 := by
    have h1 := hB.N0_ge; rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hr0 := g.r₀_pos
  have hψC : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := fun k hk ↦ by
    obtain ⟨hD', hrun⟩ := hT.run k hk; exact hrun.smooth
  have hvel : ∀ k, ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t (k + 1))) := fun k ↦ by
    have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
    have hU₂ : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 2))) :=
      uniqueDiffOn_Icc ((htpos (k + 1) (by omega)).trans h12)
    have hdx := ((contDiffOn_infty_iff_derivWithin hU₂).1 (hxc (k + 1))).2
    refine (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr fun s hs ↦ ?_
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hdTot : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), T.dTot 0 s ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 := by
    intro k s hs
    have hk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    refine le_trans ?_ (hT.dtot (k + 1) _ hk1)
    change (∫ u in (0 : ℝ)..s, ‖T.xcDot u‖) ≤ ∫ u in (0 : ℝ)..T.pl.t (k + 1), ‖T.xcDot u‖
    have hc := (hvel k).continuousOn.norm
    have h1 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume 0 s :=
      (hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume s (T.pl.t (k + 1)) :=
      (hc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have : 0 ≤ ∫ u in s..T.pl.t (k + 1), ‖T.xcDot u‖ :=
      intervalIntegral.integral_nonneg hs.2 fun u _ ↦ norm_nonneg _
    linarith
  have hcore : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ < b.ell0 / 2 := by
    intro k s hs
    have h1 := (Tower.site_within_dTot T s hs.1 hB.xc_zero
      (((hxc k).mono (Icc_subset_Icc le_rfl hs.2)).of_le (by norm_num))).1
    have hℓ := b.ell0_pos
    linarith [hdTot k s hs]
  have hcs : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.basePhaseOff (Icc 0 (T.pl.t (k + 1))) ∧
      (∀ s ∈ Icc 0 (T.pl.t (k + 1)), derivWithin T.basePhaseOff (Icc 0 (T.pl.t (k + 1))) s =
        inner ℝ (T.pl.xiN 0 s) (T.xcDot s)) ∧
      ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t (k + 1))) := fun k hk ↦
    fanBridge_conjFactor_rows_s_pot_12_aux_c1_csmooth T (htpos (k + 1) (by omega))
      (hSF.t_strictMono (by omega : k + 1 < k + 2))
      (hψC k hk) (hxc (k + 1))
  have hc0 : ∀ k, 1 ≤ k → ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.base.N0 * T.basePhaseOff s| ≤ 1 := by
    intro k hk s hs
    have hξC : ContinuousOn (fun u ↦ T.pl.xiN 0 u) (Icc 0 (T.pl.t (k + 1))) := by
      have : (fun u ↦ T.pl.xiN 0 u) = fun u ↦ frameE2 (T.pl.ψ u) := by
        funext u; simp [Tower.TowerData.xiN]
      rw [this]; unfold frameE2
      have hψc := (hψC k hk).continuousOn
      exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
        ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
    have hg : ContinuousOn (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 (T.pl.t (k + 1))) :=
      hξC.inner (hvel k).continuousOn
    have hcb := fanBridge_errG_base_rows_s_cyl_8_aux_cbound T hg (hvel k).continuousOn s hs
    rw [abs_mul, abs_of_pos hN0]
    calc T.pl.base.N0 * |T.basePhaseOff s| ≤
          T.pl.base.N0 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) :=
          mul_le_mul_of_nonneg_left (hcb.trans (hdTot k s hs)) hN0.le
      _ ≤ 1 := hN0D
  obtain ⟨Ccmp, hCcmp0, hlay⟩ := xcDot_layer_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT n a₁ ha₁
    (hsites.nodeVel_rows ha₁) hlcut hcmp hϖ0
  obtain ⟨Ct, hCt⟩ := htilt0
  obtain ⟨Cs, hCs⟩ := hshear0
  have hCU := hU 0 1 (Nat.zero_le 1) |>.K_pos
  set Pτ : ℝ := |Ct|
  set PΩ : ℝ := |Cs| * T.pl.sigmaFlat 0 with hPΩ
  have hPΩ0 : 0 ≤ PΩ := by positivity
  obtain ⟨PF, hPF⟩ : ∃ PF : ℝ, PF = T.pl.base.N0⁻¹ * ((a₁ + 1) * Ccmp) := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ PG : ℝ, PG =
      2 ^ a₁ * CU * (2 ^ a₁ * CU * (|g.r₀ / T.pl.base.N0| * PΩ) *
        ((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) *
      (((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
        2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) +
      1) *
      (2 ^ a₁ * CU *
        ((1 + (2 ^ a₁ * CU * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) +
          2 ^ a₁ * CU * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) * ((a₁ + 1) * Ccmp)) ^
      2 + 1) + 1) ^ a₁))) * (Pτ * ((Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁)) := ⟨_, rfl⟩
  have hPF0 : 0 ≤ PF := by rw [hPF]; positivity
  have hPG0 : 0 ≤ PG := by rw [hPG]; positivity
  obtain ⟨Ru, hRu0, hRu⟩ :=
    fanBridge_conjFactor_rows_s_pot_12_aux_c1_rcRows CU (2 * g.r₀) (g.r₀ / 2) PF PG (by positivity)
    (by positivity) a₁
  obtain ⟨Rq, hRq0, hRq⟩ := fan_weight_inv CU Ru (g.r₀ / 2) (by positivity) a₁
  refine ⟨PF + 2 ^ a₁ * CU * Rq * PG + Ru + 3 * |g.r₀|, by positivity, ?_⟩
  intro k hk a' b' hka hab hbk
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
  have hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1) := fun m ↦
    (le_mul_of_one_le_left (hW.pos m).le hϖ0).trans (hshift 0 0 k m le_rfl (Nat.zero_le k))
  obtain ⟨aₖ, haₖ, hsm, -⟩ := hsmooth k hk
  have hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt 0) (Icc (max aₖ 0) (T.pl.t (k + 1))) :=
    (hsm 0 (Nat.zero_le k)).1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hOmC : ContDiffOn ℝ ∞ (T.pl.Omega 0) (Icc (max aₖ 0) (T.pl.t (k + 1))) :=
    (hsm 0 (Nat.zero_le k)).2.1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hτrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) x| ≤ Pτ * T.pl.Ufan 0 k i := by
    intro i hi x hx
    refine (hCt i hi k hk x ⟨hx.1.le, hx.2⟩ (hx.2.trans hT1T)).trans ?_
    rw [← hcur_eq 0 k i (Nat.zero_le k)]
    have hU0 := (hW.pos i).le
    calc Ct * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) ≤
          |Ct| * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by have := hψ1; positivity)
      _ ≤ |Ct| * (1 * T.pl.Ufan 0 k i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ1le hU0) (abs_nonneg _)
      _ = Pτ * T.pl.Ufan 0 k i := by rw [one_mul]
  have hOmrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.Omega 0) (Ici 0) x| ≤ PΩ * T.pl.Ufan 0 k i := by
    intro i hi x hx
    refine (hCs i hi k hk x ⟨hx.1.le, hx.2⟩ (hx.2.trans hT1T)).trans ?_
    have hU0 := (hW.pos i).le
    calc Cs * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i ≤ |Cs| * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hσ0.le) hU0
      _ = PΩ * T.pl.Ufan 0 k i := by rw [hPΩ]
  obtain ⟨LsK, LvK, hLsK0, hLvK0, hvC, hvrow, hxcDot, hcmps⟩ := hlay k hk
  exact fanBridge_conjFactor_rows_s_pot_12_aux_stageU T hB k a₁ (Ls := LsK) (Lv := LvK)
    (w := fun l s ↦ T.cwt l s • (if T.pl.tIn l ≤ s then T.pl.uL l s 0 else (0 : R2)))
      (PF := PF) (PG := PG)
    ⟨htpos k hk, h12, hxc (k + 1), (hcs k hk).1, (hcs k hk).2.1, hcore k, hW, hW0, hWmono,
      le_max_right _ _,
      max_lt haₖ (htpos k hk), hτC, abs_nonneg Ct, hτrow, hLsK0, hLvK0, hvC, hvrow,
        hxcDot, hCcmp0, hcmps,
      hc0 k hk, hN0, hOmC, hPΩ0, hOmrow, le_of_eq hPF.symm, le_of_eq hPG.symm, hRu0,
      fun a' b' hab u F G huC hFC hGC hδ hQ hu' hF hG ↦
        hRu _ hW hW0 a' b' hab u F G huC hFC hGC hδ hQ hu' hF hG,
      hRq0, fun a' b' hab u huC hδ hu ↦ hRq _ hW hW0 a' b' hab u huC hδ hu⟩ a' b' hka hab hbk

/-- The radial coordinate of the centre has rows `Cx Ufan`. -/
private theorem fanBridge_conjFactor_rows_s_pot_12_aux_xcRows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (n a : ℕ) (ha : a ≤ n) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hfan : FanBoundsR T a)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1)))) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ T.xc s 1) (Icc a' b') ∧
      Kit.Weight.Bdd Cx (fun i ↦ T.pl.Ufan lam k i) (a + 1) (fun s ↦ T.xc s 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ s ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ T.xc s 1) (Icc a' b') s| ≤ Cx * T.pl.Ufan lam k i := by
  obtain ⟨hN0D, hϖ0⟩ := fanBridge_errG_base_rows_s_for_2_aux_numerics NStar Cr Cg K hK χ₀ hχ η
      T hT hNreg hCrle
  have hψ1le : T.pl.psi0 1 ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT 0).trans (by norm_num)
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hlcut : ∀ l, 1 ≤ l → ∀ k₂, 2 ≤ k₂ → l ≤ k₂ → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
        (Iic (T.pl.t k₂) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := fun l hl k₂ hk₂ hlk ↦
    (fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR T hT hΘ
      l hl k₂ hk₂ hlk).2.2
  have htilt0 : ∃ C : ℝ, ∀ i ≤ a, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
    obtain ⟨C, hC⟩ := hfan.tilt
    exact ⟨C, fun i hi k hk t' ht' hT' ↦ hC i hi k hk 0 (Nat.zero_le k) t' ht' hT'⟩
  have hshear0 : ∃ C : ℝ, ∀ i ≤ a, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Omega 0) (Ici 0) t'| ≤
          C * T.pl.sigmaFlat 0 * T.pl.Ufan 0 k i := by
    obtain ⟨C, hC⟩ := hfan.shear
    exact ⟨C, fun i hi k hk t' ht' hT' ↦ hC i hi k hk 0 (Nat.zero_le k) t' ht' hT'⟩
  obtain ⟨Cx, hCx0, hCx⟩ :=
    fanBridge_conjFactor_rows_s_pot_12_aux_mainU NStar Cr Cg K hK χ₀ hχ η T hT n a (by omega) hsites
    hfan.smooth hxc hψ1le hlcut htilt0 hshear0
    (fun Kc' hKc' Ls Lv Ls' Lv' hLs hLv hLs' hLv' ↦
      fanBridge_errG_base_rows_s_for_2_aux_cmp NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc' hKc'
      Ls Lv Ls' Lv' hLs hLv hLs' hLv')
    hΘ.core0 hN0D hϖ0
  obtain ⟨hψmono, hϖmono, hpos, -, -, -, hcur_eq, hterm, -, ⟨Ch, hCh⟩, hUϖ, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨C0, hC0⟩ := hUϖ 0
  have hCh0 : 0 ≤ Ch := by
    have h := hCh 0 1 le_rfl
    simp at h
    have := (hpos 0).2.1
    nlinarith
  have hcmpU : ∀ k lam i, lam ≤ k → 1 ≤ i → T.pl.Ufan 0 k i ≤ (Ch + 1) * T.pl.Ufan lam k i := by
    intro k lam i hlk hi
    have hψ1 := (hpos 0).1
    have hψl := (hpos lam).1
    have hUl : 0 ≤ T.pl.Ufan lam k i := by
      have h := hcur_eq lam k i hlk
      have hs : 0 ≤ ∑ m ∈ Finset.Icc lam k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i :=
        Finset.sum_nonneg fun m _ ↦ by have := (hpos m).1; have := (hpos m).2.1; positivity
      nlinarith
    have heq0 := hcur_eq 0 k i (Nat.zero_le k)
    have heql := hcur_eq lam k i hlk
    have hsplit : ∑ m ∈ Finset.Icc 0 k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i =
        (∑ m ∈ Finset.range lam, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) +
          ∑ m ∈ Finset.Icc lam k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
      have hd : Disjoint (Finset.range lam) (Finset.Icc lam k) := by
        rw [Finset.disjoint_left]; intro m hm hm'; simp at hm hm'; omega
      have hu : Finset.Icc 0 k = Finset.range lam ∪ Finset.Icc lam k := by grind
      rw [hu, Finset.sum_union hd]
    have htail : ∑ m ∈ Finset.Icc lam k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
        T.pl.psi0 1 * T.pl.Ufan lam k i := by
      rw [← heql]
      exact mul_le_mul_of_nonneg_right (hψmono 0 lam (Nat.zero_le _)) hUl
    have hhead : ∑ m ∈ Finset.range lam, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
        T.pl.psi0 1 * (Ch * T.pl.Ufan lam k i) := by
      rcases Nat.eq_zero_or_pos lam with h0 | hl1
      · subst h0; simp only [Finset.range_zero, Finset.sum_empty]; have := hψ1; have :
            0 ≤ Ch * T.pl.Ufan 0 k i := mul_nonneg hCh0 hUl; positivity
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h1 : ∑ m ∈ Finset.range lam, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (j + 1) ≤
            T.pl.psi0 1 * ∑ m ∈ Finset.range lam, T.pl.varpiS m ^ (j + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hψmono 0 m (Nat.zero_le _))
            (by have := (hpos m).2.1; positivity)
        have h2 := hCh j lam hl1
        have h3 : T.pl.varpiS (lam - 1) ^ (j + 1) ≤ T.pl.Ufan lam k (j + 1) := by
          have h4 : T.pl.varpiS (lam - 1) ^ (j + 1) ≤ T.pl.varpiS lam ^ (j + 1) :=
            pow_le_pow_left₀ (hpos _).2.1.le (hϖmono _ _ (by omega)) _
          have h5 := hterm lam k (j + 1) hlk lam (Finset.mem_Icc.2 ⟨le_rfl, hlk⟩)
          have h6 : T.pl.varpiS lam ^ (j + 1) ≤ T.pl.Ufan lam k (j + 1) :=
            le_of_mul_le_mul_left h5 hψl
          exact h4.trans h6
        calc ∑ m ∈ Finset.range lam, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (j + 1)
            ≤ T.pl.psi0 1 * ∑ m ∈ Finset.range lam, T.pl.varpiS m ^ (j + 1) := h1
          _ ≤ T.pl.psi0 1 * (Ch * T.pl.varpiS (lam - 1) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left h2 hψ1.le
          _ ≤ T.pl.psi0 1 * (Ch * T.pl.Ufan lam k (j + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCh0) hψ1.le
    have hfin : T.pl.psi0 1 * T.pl.Ufan 0 k i ≤ T.pl.psi0 1 * ((Ch + 1) * T.pl.Ufan lam k i) := by
      linarith
    exact le_of_mul_le_mul_left hfin hψ1
  refine ⟨(Ch + 1 + |C0|) * Cx, by positivity, ?_⟩
  intro k hk lam hlk a' b' hka hab hbk
  obtain ⟨hC, hB⟩ := hCx k hk a' b' hka hab hbk
  have hψl := (hpos lam).1
  have hU1 : 1 ≤ T.pl.Ufan lam k 0 := by
    have h5 := hterm lam k 0 hlk lam (Finset.mem_Icc.2 ⟨le_rfl, hlk⟩)
    rw [pow_zero, mul_one] at h5
    exact le_of_mul_le_mul_left (by linarith) hψl
  have hcmp0 : T.pl.Ufan 0 k 0 ≤ |C0| * T.pl.Ufan lam k 0 := by
    have h := hC0 0 k (Nat.zero_le k)
    rw [pow_zero, mul_one] at h
    calc T.pl.Ufan 0 k 0 ≤ |C0| := h.trans (le_abs_self _)
      _ = |C0| * 1 := (mul_one _).symm
      _ ≤ |C0| * T.pl.Ufan lam k 0 := mul_le_mul_of_nonneg_left hU1 (abs_nonneg _)
  have hcmpAll : ∀ m, T.pl.Ufan 0 k m ≤ (Ch + 1 + |C0|) * T.pl.Ufan lam k m := by
    intro m
    have hUl : 0 ≤ T.pl.Ufan lam k m := by
      have h := hcur_eq lam k m hlk
      have hs : 0 ≤ ∑ m' ∈ Finset.Icc lam k, T.pl.psi0 (m' + 1) * T.pl.varpiS m' ^ m :=
        Finset.sum_nonneg fun m' _ ↦ by have := (hpos m').1; have := (hpos m').2.1; positivity
      nlinarith
    rcases Nat.eq_zero_or_pos m with h0 | hm1
    · subst h0; exact hcmp0.trans (by nlinarith [abs_nonneg C0])
    · exact (hcmpU k lam m hlk hm1).trans (by nlinarith [abs_nonneg C0])
  have hB' : Kit.Weight.Bdd ((Ch + 1 + |C0|) * Cx) (fun i ↦ T.pl.Ufan lam k i) (a + 1)
      (fun s ↦ T.xc s 1) (Icc a' b') := by
    intro m hm x hx
    refine (hB m hm x hx).trans ?_
    have := hcmpAll m
    calc Cx * T.pl.Ufan 0 k m ≤
          Cx * ((Ch + 1 + |C0|) * T.pl.Ufan lam k m) := mul_le_mul_of_nonneg_left this hCx0
      _ = (Ch + 1 + |C0|) * Cx * T.pl.Ufan lam k m := by ring
  exact ⟨hC, hB', fun i _ hi s hs ↦ hB' i hi s hs⟩

/-- Iterated derivatives commute with a continuous linear map. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_clm_iter {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : R2 →L[ℝ] F) (N : ℝ → R2)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {x : ℝ} (hx : x ∈ s) {i : ℕ}
    (hN : ContDiffWithinAt ℝ i N s x) :
    iteratedDerivWithin i (fun t ↦ L (N t)) s x = L (iteratedDerivWithin i N s x) := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    show (fun t ↦ L (N t)) = (⇑L ∘ N) from rfl,
    ContinuousLinearMap.iteratedFDerivWithin_comp_left L hN hs hx le_rfl]
  rfl

/-- Iterated derivatives of a component are components of iterated derivatives, and bounded by
them. -/
theorem fanBridge_conjFactor_rows_s_tr_4_aux_comp (N : ℝ → R2) {a b : ℝ} (hab : a < b)
    (hN : ContDiffOn ℝ ∞ N (Icc a b)) (c : Fin 2)
    (i : ℕ) (x : ℝ) (hx : x ∈ Icc a b) :
    iteratedDerivWithin i (fun s ↦ (N s) c) (Icc a b) x = (iteratedDerivWithin i N (Icc a b) x) c ∧
    |iteratedDerivWithin i (fun s ↦ (N s) c) (Icc a b) x| ≤
        ‖iteratedDerivWithin i N (Icc a b) x‖ := by
  have hU := uniqueDiffOn_Icc hab
  have hNx : ContDiffWithinAt ℝ i N (Icc a b) x := (hN x hx).of_le (by exact_mod_cast le_top)
  have hcomp := fanBridge_conjFactor_rows_s_tr_4_aux_clm_iter
      (EuclideanSpace.proj (c : Fin 2) : R2 →L[ℝ] ℝ) N hU hx hNx
  have hL' : (fun t ↦ (EuclideanSpace.proj (c : Fin 2) : R2 →L[ℝ] ℝ) (N t)) = fun s ↦
      (N s) c := by funext t; rfl
  rw [hL'] at hcomp
  have heq : iteratedDerivWithin i (fun s ↦ (N s) c) (Icc a b) x =
      (iteratedDerivWithin i N (Icc a b) x) c := hcomp
  refine ⟨heq, ?_⟩
  rw [heq]
  have h := PiLp.norm_apply_le (iteratedDerivWithin i N (Icc a b) x) c
  rwa [Real.norm_eq_abs] at h

/-- Weighted rows of `(r₀ + g) / c₀` and of its product with `Ω`. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_core {W : ℕ → ℝ} {K : ℝ}
    (hW : Kit.Weight.SubMult K W)
    (hW0 : 1 ≤ W 0) {a b : ℝ} (hab : a < b) (n : ℕ)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Icc a b)) (r₀ c₀ : ℝ) (hc₀ : 0 < c₀)
    (CN : ℝ) (hCN : 0 ≤ CN) (hgrows : ∀ i, 1 ≤ i → i ≤ n →
      ∀ x ∈ Icc a b, |iteratedDerivWithin i g (Icc a b) x| ≤ CN * W i)
    (C0 : ℝ) (hC0 : ∀ x ∈ Icc a b, |(r₀ + g x) / c₀| ≤ C0)
    (Ω : ℝ → ℝ) (hΩ : ContDiffOn ℝ ∞ Ω (Icc a b)) (CΩ : ℝ)
    (hΩrows : Kit.Weight.Bdd CΩ W n Ω (Icc a b)) :
    ContDiffOn ℝ ∞ (fun s ↦ (r₀ + g s) / c₀) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun s ↦ (r₀ + g s) / c₀ * Ω s) (Icc a b) ∧
    Kit.Weight.Bdd (C0 + CN / c₀) W n (fun s ↦ (r₀ + g s) / c₀) (Icc a b) ∧
    Kit.Weight.Bdd (2 ^ n * K * (C0 + CN / c₀) * CΩ) W n (fun s ↦ (r₀ + g s) / c₀ * Ω s)
      (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  have hf : ContDiffOn ℝ ∞ (fun s ↦ (r₀ + g s) / c₀) (Icc a b) :=
    (contDiffOn_const.add hg).div_const c₀
  have hfΩ : ContDiffOn ℝ ∞ (fun s ↦ (r₀ + g s) / c₀ * Ω s) (Icc a b) := hf.mul hΩ
  have hWpos : ∀ i, 0 < W i := hW.pos
  have hderiv : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a b,
      iteratedDerivWithin i (fun s ↦ (r₀ + g s) / c₀) (Icc a b) x =
        iteratedDerivWithin i g (Icc a b) x / c₀ := by
    intro i hi _ x hx
    have e1 : (fun s ↦ (r₀ + g s) / c₀) = fun s ↦ r₀ / c₀ + c₀⁻¹ * g s := by grind
    rw [e1, iteratedDerivWithin_const_add (by omega) (r₀ / c₀)]
    have hgx : ContDiffWithinAt ℝ i g (Icc a b) x := (hg x hx).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_const_mul hx hU c₀⁻¹ hgx, div_eq_inv_mul]
  have hC0nn : 0 ≤ C0 := (abs_nonneg _).trans (hC0 a ⟨le_rfl, hab.le⟩)
  have hFf : Kit.Weight.Bdd (C0 + CN / c₀) W n (fun s ↦ (r₀ + g s) / c₀) (Icc a b) := by
    intro i hi x hx
    have hWi := hWpos i
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [iteratedDerivWithin_zero]
      have h1 : |(r₀ + g x) / c₀| ≤ C0 * W 0 := (hC0 x hx).trans (le_mul_of_one_le_right hC0nn hW0)
      have h2 : 0 ≤ CN / c₀ * W 0 := by positivity
      nlinarith
    · rw [hderiv i hpos hi x hx, abs_div, abs_of_pos hc₀]
      have h3 : |iteratedDerivWithin i g (Icc a b) x| / c₀ ≤ CN / c₀ * W i := by
        rw [div_le_iff₀ hc₀]
        calc |iteratedDerivWithin i g (Icc a b) x| ≤ CN * W i := hgrows i hpos hi x hx
          _ = CN / c₀ * W i * c₀ := by field_simp
      have h4 : 0 ≤ C0 * W i := by positivity
      nlinarith
  refine ⟨hf, hfΩ, hFf, ?_⟩
  exact Kit.Weight.Bdd.mul hab hW (hf.of_le (by exact_mod_cast le_top))
      (hΩ.of_le (by exact_mod_cast le_top)) hFf hΩrows

/-- Rows of a sum are the sums of the rows. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_addrows {W : ℕ → ℝ} {a b : ℝ}
    (hab : a < b) (n : ℕ)
    (g₁ g₂ : ℝ → ℝ)
    (h₁ : ContDiffOn ℝ ∞ g₁ (Icc a b)) (h₂ : ContDiffOn ℝ ∞ g₂ (Icc a b)) (C₁ C₂ : ℝ)
    (hr₁ : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a b, |iteratedDerivWithin i g₁ (Icc a b) x| ≤ C₁ * W i)
    (hr₂ : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a b, |iteratedDerivWithin i g₂ (Icc a b) x| ≤ C₂ * W i) :
    ContDiffOn ℝ ∞ (fun s ↦ g₁ s + g₂ s) (Icc a b) ∧
    ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a b, |iteratedDerivWithin i (fun s ↦ g₁ s + g₂ s) (Icc a b) x| ≤
      (C₁ + C₂) * W i := by
  refine ⟨h₁.add h₂, fun i hi hin x hx ↦ ?_⟩
  rw [iteratedDerivWithin_fun_add hx (uniqueDiffOn_Icc hab)
      ((h₁ x hx).of_le (by exact_mod_cast le_top))
    ((h₂ x hx).of_le (by exact_mod_cast le_top))]
  have := hr₁ i hi hin x hx; have := hr₂ i hi hin x hx
  calc |iteratedDerivWithin i g₁ (Icc a b) x + iteratedDerivWithin i g₂ (Icc a b) x|
      ≤ |iteratedDerivWithin i g₁ (Icc a b) x| + |iteratedDerivWithin i g₂ (Icc a b) x| :=
        abs_add_le _ _
    _ ≤ (C₁ + C₂) * W i := by linarith

/-- Assembly of the conjugation factor rows: weighted rows of `conjFactor` and of
`conjFactor Omega`. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_assemble {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (a₁ : ℕ)
    (CU : ℝ) (hsub : ∀ lam k, lam ≤ k → Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan lam k i))
    (hU0 : ∀ lam k, lam ≤ k → 1 ≤ T.pl.Ufan lam k 0)
    (hσ : ∀ l, 0 ≤ T.pl.sigmaFlat l)
    (CΩ : ℝ) (hCΩ : 0 ≤ CΩ)
    (hΩ : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
      Kit.Weight.Bdd (CΩ * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a₁
        (T.pl.Omega l') (Icc a' b'))
    (CN : ℝ) (hCN : 0 ≤ CN)
    (hN : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (fun s ↦ (T.node l' s) 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a₁ → ∀ x ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ (T.node l' s) 1) (Icc a' b') x| ≤ CN * T.pl.Ufan lam k i)
    (ρ C0 : ℝ) (hρ : 0 < ρ)
    (h0 : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
      ρ ≤ g.rad (T.node l' (T.pl.tIn l')) ∧ ∀ x ∈ Icc a' b', |T.conjFactor l' x| ≤ C0) :
    ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) a₁ (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a₁
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := by
  set F : ℝ := |C0| + CN / ρ
  have hCU : ∀ lam k, lam ≤ k → 0 < CU := fun lam k h ↦ (hsub lam k h).K_pos
  refine ⟨max F (2 ^ a₁ * CU * F * CΩ) ⊔ 0, le_sup_right, ?_⟩
  intro k hk lam hlam a' b' ha hab hb l' hl'
  obtain ⟨hΩs, hΩr⟩ := hΩ k hk lam hlam a' b' ha hab hb l' hl'
  obtain ⟨hgs, hgr⟩ := hN k hk lam hlam a' b' ha hab hb l' hl'
  obtain ⟨hρle, _⟩ := h0 k hk lam hlam a' b' ha hab hb l' hl'
  have hW := hsub lam k hlam
  have hCUpos := hCU lam k hlam
  set c₀ : ℝ := g.rad (T.node l' (T.pl.tIn l'))
  have hc₀ : 0 < c₀ := hρ.trans_le hρle
  have hcf : T.conjFactor l' = fun s ↦ (g.r₀ + (T.node l' s) 1) / c₀ := by rfl
  have hC0' : ∀ x ∈ Icc a' b', |(g.r₀ + (T.node l' x) 1) / c₀| ≤ |C0| := fun x hx ↦ by grind
  obtain ⟨h1, h2, h3, h4⟩ :=
    fanBridge_conjFactor_rows_s_tr_4_aux_core hW (hU0 lam k hlam) hab a₁ (fun s ↦ (T.node l' s) 1)
        hgs g.r₀ c₀ hc₀ CN hCN hgr |C0| hC0'
    (T.pl.Omega l') hΩs (CΩ * T.pl.sigmaFlat l') hΩr
  have hFle : |C0| + CN / c₀ ≤ F := by
    have : CN / c₀ ≤ CN / ρ := div_le_div_of_nonneg_left hCN hρ hρle
    linarith
  have hMc1 : F ≤ max F (2 ^ a₁ * CU * F * CΩ) ⊔ 0 := le_sup_left.trans' (le_max_left _ _)
  have hMc2 : 2 ^ a₁ * CU * F * CΩ ≤ max F (2 ^ a₁ * CU * F * CΩ) ⊔ 0 :=
    le_sup_left.trans' (le_max_right _ _)
  rw [hcf]
  refine ⟨h1, h2, h3.mono le_rfl (hFle.trans hMc1) hW, ?_⟩
  have h4' : Kit.Weight.Bdd (2 ^ a₁ * CU * F * CΩ * T.pl.sigmaFlat l')
      (fun i ↦ T.pl.Ufan lam k i) a₁
      (fun s ↦ (g.r₀ + (T.node l' s) 1) / c₀ * T.pl.Omega l' s) (Icc a' b') := by
    refine h4.mono le_rfl ?_ hW
    have : 2 ^ a₁ * CU * (|C0| + CN / c₀) * (CΩ * T.pl.sigmaFlat l') ≤
        2 ^ a₁ * CU * F * (CΩ * T.pl.sigmaFlat l') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFle (by positivity))
        (mul_nonneg hCΩ (hσ l'))
    linarith
  exact h4'.mono le_rfl (mul_le_mul_of_nonneg_right hMc2 (hσ l')) hW

/-- The radial coordinate of each node offset has rows `CR Ufan`. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_nodeRows {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (a₁ : ℕ)
    (Cx : ℝ)
    (hx : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ (T.xc s) 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a₁ → ∀ x ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ (T.xc s) 1) (Icc a' b') x| ≤ Cx * T.pl.Ufan lam k i)
    (CR : ℝ)
    (hR : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (fun s ↦ (T.nodeRel l' s) 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a₁ → ∀ x ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ (T.nodeRel l' s) 1) (Icc a' b') x| ≤
            CR * T.pl.Ufan lam k i) :
    ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
            ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (fun s ↦ (T.node l' s) 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a₁ → ∀ x ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ (T.node l' s) 1) (Icc a' b') x| ≤
            (Cx + CR) * T.pl.Ufan lam k i := by
  intro k hk lam hlam a' b' ha hab hb l' hl'
  obtain ⟨hxs, hxr⟩ := hx k hk lam hlam a' b' ha hab hb
  obtain ⟨hrs, hrr⟩ := hR k hk lam hlam a' b' ha hab hb l' hl'
  have heq : (fun s ↦ (T.node l' s) 1) = fun s ↦ (T.xc s) 1 + (T.nodeRel l' s) 1 := by
    funext s
    change (T.node l' s) 1 = (T.xc s) 1 + (T.node l' s - T.xc s) 1
    rw [PiLp.sub_apply]; ring
  rw [heq]
  exact fanBridge_conjFactor_rows_s_tr_4_aux_addrows hab a₁ _ _ hxs hrs Cx CR hxr hrr

/-- The fan weights are submultiplicative, at least 1 at order 0, and `σ_flat ≥ 0`. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_currency {κ : ℝ} {Pr : Layer.Profiles}
    (Tp : BoussinesqBlowup.Tower.TowerData κ Pr)
    (hpos : ∀ l, 0 < Tp.psi0 (l + 1) ∧ 0 < Tp.varpiS l ∧ 0 < Tp.sigmaFlat l)
    (hsub : ∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ Tp.Ufan l k i))
    (hterm : ∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, Tp.psi0 (m + 1) * Tp.varpiS m ^ i ≤
      Tp.psi0 (l + 1) * Tp.Ufan l k i) :
    (∃ CU : ℝ, ∀ lam k, lam ≤ k → Kit.Weight.SubMult CU (fun i ↦ Tp.Ufan lam k i)) ∧
    (∀ lam k, lam ≤ k → 1 ≤ Tp.Ufan lam k 0) ∧ (∀ l, 0 ≤ Tp.sigmaFlat l) := by
  refine ⟨hsub, fun lam k h ↦ ?_, fun l ↦ (hpos l).2.2.le⟩
  have h1 := hterm lam k 0 h lam (Finset.mem_Icc.2 ⟨le_rfl, h⟩)
  rw [pow_zero] at h1
  exact le_of_mul_le_mul_left h1 (hpos lam).1

/-- At order zero, nodes at birth are at distance at least `7 r₀ / 8` from the axis and the
conjugation factors are at most `9 / 7`. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_order0 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1)))) :
    ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
    ∀ l', l' ≤ lam →
      7 * g.r₀ / 8 ≤ g.rad (T.node l' (T.pl.tIn l')) ∧
      ∀ x ∈ Icc a' b', |T.conjFactor l' x| ≤ 9 / 7 := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hmono : Monotone T.pl.t := hSF.t_strictMono.monotone
  have hRle := g.R₀_le
  have hℓ := b.ell0_le
  have hℓ0 := b.ell0_pos
  have hvel : ∀ k, ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t (k + 1))) := fun k ↦ by
    have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
    have hU₂ : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 2))) :=
      uniqueDiffOn_Icc ((htpos (k + 1) (by omega)).trans h12)
    have hdx := ((contDiffOn_infty_iff_derivWithin hU₂).1 (hxc (k + 1))).2
    refine (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr fun s hs ↦ ?_
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hdTot : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), T.dTot 0 s ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 := by
    intro k s hs
    have hk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    refine le_trans ?_ (hT.dtot (k + 1) _ hk1)
    change (∫ u in (0 : ℝ)..s, ‖T.xcDot u‖) ≤ ∫ u in (0 : ℝ)..T.pl.t (k + 1), ‖T.xcDot u‖
    have hc := (hvel k).continuousOn.norm
    have h1 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume 0 s :=
      (hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume s (T.pl.t (k + 1)) :=
      (hc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have : 0 ≤ ∫ u in s..T.pl.t (k + 1), ‖T.xcDot u‖ :=
      intervalIntegral.integral_nonneg hs.2 fun u _ ↦ norm_nonneg _
    linarith
  have hsite : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ ≤ b.ell0 / 4 := by
    intro k s hs
    have h1 := (Tower.site_within_dTot T s hs.1 hB.xc_zero
      (((hxc k).mono (Icc_subset_Icc le_rfl hs.2)).of_le (by norm_num))).1
    linarith [hdTot k s hs, hΘ.core0]
  have hnodeOK : ∀ k, 1 ≤ k → ∀ b', T.pl.t k < b' → b' < T.pl.t (k + 1) → ∀ l', l' ≤ k →
      ∀ u ∈ Icc (T.pl.tIn l') b', ‖T.node l' u‖ ≤ g.R₀ / 2 := by
    intro k hk b' hb1 hb2 l' hl' u hu
    have hbI : b' ∈ T.pl.I k := ⟨hb1.le, hb2.le⟩
    rcases Nat.eq_zero_or_pos l' with hl0 | hl1
    · subst hl0
      have htIn0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; simpa using ht0
      rw [htIn0] at hu
      have hu' : u ∈ Icc 0 (T.pl.t (k + 1)) := ⟨hu.1, hu.2.trans hb2.le⟩
      have hdist := (hT.base_node k b' hbI).1.dist u hu
      have hx := hsite k u hu'
      have heq : T.node 0 u = T.xc u + T.nodeRel 0 u := by
        change T.node 0 u = T.xc u + (T.node 0 u - T.xc u); abel
      rw [heq]
      calc ‖T.xc u + T.nodeRel 0 u‖ ≤ ‖T.xc u‖ + ‖T.nodeRel 0 u‖ := norm_add_le _ _
        _ ≤ b.ell0 / 4 + 2 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) := by linarith
        _ ≤ g.R₀ / 2 := by linarith [hΘ.core0]
    · obtain ⟨-, -, hst, -, -⟩ := hT.older k hk b' hbI l' hl1 hl'
      obtain ⟨R, -, -, Kc, hH, -, -⟩ := (show T.StagePDEAtRing Cr l' b' from hst)
      have hok := hH.wf.node_ok u hu
      have hxc' : (T.nbg l' b').xc u = T.node l' u := by
        change T.node l' (max (min u b') (T.pl.tIn l')) + (u - max (min u b') (T.pl.tIn l')) •
          derivWithin (T.node l') (Icc (T.pl.tIn l') b') (max (min u b') (T.pl.tIn l')) =
            T.node l' u
        rw [min_eq_left hu.2, max_eq_left hu.1, sub_self, zero_smul, add_zero]
      have h : ‖(T.nbg l' b').xc u‖ ≤ g.R₀ / 2 := hok
      rwa [hxc'] at h
  have hrad : ∀ x : R2, ‖x‖ ≤ g.R₀ / 2 → 7 * g.r₀ / 8 ≤ g.rad x ∧ g.rad x ≤ 9 * g.r₀ / 8 := by
    intro x hx
    have hc : |x 1| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le x 1
      rwa [Real.norm_eq_abs] at h
    have h1 := (abs_le.1 (hc.trans hx))
    change 7 * g.r₀ / 8 ≤ Ring3D.rr g.r₀ x ∧ Ring3D.rr g.r₀ x ≤ 9 * g.r₀ / 8
    unfold Ring3D.rr
    constructor <;> linarith [h1.1, h1.2]
  intro k hk lam hlam a' b' ha hab hb l' hl'
  have hl'k : l' ≤ k := hl'.trans hlam
  have htInle : T.pl.tIn l' ≤ T.pl.t k := by
    change T.pl.t (l' - 1) ≤ T.pl.t k
    exact hmono (by omega)
  have hIn : T.pl.tIn l' ∈ Icc (T.pl.tIn l') b' := ⟨le_rfl, htInle.trans (ha.le.trans hab.le)⟩
  obtain ⟨hlo0, _⟩ := hrad _ (hnodeOK k hk b' (ha.trans hab) hb l' hl'k _ hIn)
  refine ⟨hlo0, fun x hx ↦ ?_⟩
  have hxu : x ∈ Icc (T.pl.tIn l') b' := ⟨htInle.trans (ha.le.trans hx.1), hx.2⟩
  obtain ⟨hlo, hhi⟩ := hrad _ (hnodeOK k hk b' (ha.trans hab) hb l' hl'k x hxu)
  have hc0 : 0 < g.rad (T.node l' (T.pl.tIn l')) := by linarith
  change |g.rad (T.node l' x) / g.rad (T.node l' (T.pl.tIn l'))| ≤ 9 / 7
  rw [abs_div, abs_of_pos hc0, abs_of_pos (by linarith), div_le_div_iff₀ hc0 (by norm_num)]
  nlinarith

/-- Rows of a vector path transfer to its radial coordinate. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_relTransfer (f : ℝ → R2) (t₀ a' b' b₀ : ℝ)
    (h0a : t₀ < a') (hab : a' < b') (hb : b' < b₀)
    (hf : ContDiffOn ℝ ∞ f (Icc t₀ b₀)) (B : ℕ → ℝ) (n : ℕ)
    (hrow : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a' b', ‖iteratedDerivWithin i f (Ici t₀) x‖ ≤ B i) :
    ContDiffOn ℝ ∞ (fun s ↦ (f s) 1) (Icc a' b') ∧
    ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ Icc a' b',
      |iteratedDerivWithin i (fun s ↦ (f s) 1) (Icc a' b') x| ≤ B i := by
  have hf' : ContDiffOn ℝ ∞ f (Icc a' b') := hf.mono (Icc_subset_Icc h0a.le hb.le)
  refine ⟨(EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf',
      fun i hi hin x hx ↦ ?_⟩
  obtain ⟨_, hle⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_comp f hab hf' 1 i x hx
  refine hle.trans ?_
  have h1 : iteratedDerivWithin i f (Icc a' b') x = iteratedDerivWithin i f (Icc t₀ b₀) x :=
    iteratedDerivWithin_Icc_subset hab h0a.le hb.le hf hx
  have h2 : iteratedDerivWithin i f (Icc t₀ b₀) x = iteratedDerivWithin i f (Ici t₀) x := by
    apply iteratedDerivWithin_congr_set
    have hxb : x < b₀ := lt_of_le_of_lt hx.2 hb
    filter_upwards [Iio_mem_nhds hxb] with u hu
    apply propext
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩⟩
  rw [h1, h2]
  exact hrow i hi hin x hx

/-- The conjugation factor rows from the node offset rows. -/
private theorem fanBridge_conjFactor_rows_s_tr_4_aux_main_of (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (n a : ℕ) (ha : a ≤ n) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hfan : FanBoundsR T a)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (a₁ : ℕ) (ha₁ : a₁ ≤ a + 1)
    (CΩ : ℝ) (hCΩ : 0 ≤ CΩ)
    (hΩ' : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
      Kit.Weight.Bdd (CΩ * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a₁
        (T.pl.Omega l') (Icc a' b'))
    (CR : ℝ) (hCR : 0 ≤ CR)
    (hrel' : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (fun s ↦ (T.nodeRel l' s) 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a₁ → ∀ x ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ (T.nodeRel l' s) 1) (Icc a' b') x| ≤
            CR * T.pl.Ufan lam k i) :
    ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
            b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) a₁ (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a₁
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := by
  obtain ⟨-, -, hpos, -, -, hsubU, -, hterm, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨⟨CU, hCU⟩, hU0, hσ⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_currency T.pl hpos hsubU hterm
  obtain ⟨Cx, hCx0, hx⟩ := fanBridge_conjFactor_rows_s_pot_12_aux_xcRows NStar Cr Cg K hK χ₀ hχ
      η T hT hΘ hCrle
    hNreg n a ha hsites hfan hxc
  have hx' : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ (T.xc s) 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a₁ → ∀ x ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ (T.xc s) 1) (Icc a' b') x| ≤ Cx * T.pl.Ufan lam k i :=
    fun k hk lam hlam a' b' h1 h2 h3 ↦
      ⟨(hx k hk lam hlam a' b' h1 h2 h3).1, fun i hi hin x hxm ↦
        (hx k hk lam hlam a' b' h1 h2 h3).2.2 i hi (hin.trans ha₁) x hxm⟩
  have hN := fanBridge_conjFactor_rows_s_tr_4_aux_nodeRows T a₁ Cx hx' CR hrel'
  have h0 := fanBridge_conjFactor_rows_s_tr_4_aux_order0 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hxc
  exact fanBridge_conjFactor_rows_s_tr_4_aux_assemble T a₁ CU (fun lam k h ↦ hCU lam k h) hU0 hσ CΩ
      hCΩ hΩ' (Cx + CR) (by positivity) hN
    (7 * g.r₀ / 8) (9 / 7) (by have := g.r₀_pos; positivity) h0

/-- `σ_flat N^(-2+17β/8) P ≤ A ψ₀²`. -/
theorem fanBridge_conjFactor_rows_s_tr_4_aux_absorbShift (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m, 1 ≤ m →
      T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 17 / 8 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        A * T.pl.psi0 (m + 1) ^ 2 := by
  have hκ := hT.kpos
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨Real.sqrt κc * Cs, by positivity, fun m hm ↦ ?_⟩
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  set N : ℝ := T.pl.N m
  set β : ℝ := (T.pl.P m).β
  have hβ : 0 < β := (T.pl.P m).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P m).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hP' : T.gaugeL Cg m ≤ N ^ (β / 4) := hP
  have hs := hsize m hm
  have hA0 : 0 ≤ Real.sqrt (T.pl.Aflat m) := Real.sqrt_nonneg _
  have hσ : T.pl.sigmaFlat m = Real.sqrt κc * Real.sqrt (T.pl.Aflat m) := by
    unfold TowerData.sigmaFlat; rw [Real.sqrt_mul hκ.le]
  have hpow : N ^ (-2 + 17 / 8 * β) * N ^ (β / 4) = N ^ (-(3 / 2 * β)) * N ^ (-2 + 31 / 8 * β) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
  have hsmall : N ^ (-2 + 31 / 8 * β) ≤ 1 := by
    calc N ^ (-2 + 31 / 8 * β) ≤ N ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = 1 := Real.rpow_zero _
  calc T.pl.sigmaFlat m * N ^ (-2 + 17 / 8 * β) * T.gaugeL Cg m
      ≤ T.pl.sigmaFlat m * N ^ (-2 + 17 / 8 * β) * N ^ (β / 4) := by
        apply mul_le_mul_of_nonneg_left hP'
        rw [hσ]; exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA0)
            (Real.rpow_nonneg hNpos.le _)
    _ = Real.sqrt κc * ((N ^ (-(3 / 2 * β)) * Real.sqrt (T.pl.Aflat m)) *
        N ^ (-2 + 31 / 8 * β)) := by
        grind
    _ ≤ Real.sqrt κc * ((Cs * T.pl.psi0 (m + 1) ^ 2) * 1) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact mul_le_mul hs hsmall (Real.rpow_nonneg hNpos.le _) (by positivity)
    _ = Real.sqrt κc * Cs * T.pl.psi0 (m + 1) ^ 2 := by ring

/-- Rows of the radial coordinates of all node offsets. -/
theorem fanBridge_conjFactor_rows_s_tr_4_aux_relShiftAll (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (n a₁ : ℕ) (ha₁ : a₁ ≤ n + 1) (C : ℝ) (hC : 0 ≤ C)
    (hraw : ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar →
      T.pl.tIn l ≤ u →
      ∀ a, 1 ≤ a → a ≤ n + 1 →
        ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
          C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
            T.gaugeL Cg (max l 1)) *
            T.pl.Ufan l k (a - 1)) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (fun s ↦ (T.nodeRel l' s) 1) (Icc a' b') ∧
      ∀ i, 1 ≤ i → i ≤ a₁ → ∀ x ∈ Icc a' b',
        |iteratedDerivWithin i (fun s ↦ (T.nodeRel l' s) 1) (Icc a' b') x| ≤
            CR * T.pl.Ufan lam k i := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨CM, hCM⟩ := hFS.U_mono
  have hUpos := hFS.U_pos
  have hCM0 : 0 ≤ CM := by
    have h := hCM 0 0 0 0 le_rfl le_rfl
    have hp := hUpos 0 0 0 le_rfl
    nlinarith
  obtain ⟨_, hϖmono, hpos, -, -, -, -, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨A, hA0, hA⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_absorbShift NStar Cr Cg K hK χ₀ hχ η
      T hT hNreg hCrle
  have hϖ0 : 0 < T.pl.varpiS 0 := (hpos 0).2.1
  have hmono : Monotone T.pl.t := hSF.t_strictMono.monotone
  refine ⟨C * A / T.pl.varpiS 0 * CM, by positivity, ?_⟩
  intro k hk lam hlam a' b' ha hab hb l' hl'
  have hl'k : l' ≤ k := hl'.trans hlam
  have htInk : T.pl.tIn l' ≤ T.pl.t k := by
    change T.pl.t (l' - 1) ≤ T.pl.t k; exact hmono (by omega)
  have htIn : T.pl.tIn l' < a' := lt_of_le_of_lt htInk ha
  have h0le : 0 ≤ T.pl.tIn l' := by
    have : T.pl.t 0 ≤ T.pl.t (l' - 1) := hmono (Nat.zero_le _)
    rw [hSF.t_zero] at this; exact this
  have hsm : ContDiffOn ℝ ∞ (T.nodeRel l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) := by
    have h1 := hnode k l' hl'k
    have h2 := (hxc k).mono (Icc_subset_Icc h0le le_rfl)
    exact (h1.sub h2).congr fun s _ ↦ rfl
  set m : ℕ := max l' 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hψ : T.pl.psi0 (m + 1) ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  have hψ0 : 0 < T.pl.psi0 (m + 1) := (hpos m).1
  have hϖl : T.pl.varpiS 0 ≤ T.pl.varpiS l' := hϖmono 0 l' (Nat.zero_le _)
  set E : ℝ := T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 17 / 8 * T.betaL m) * T.gaugeL Cg m with hEdef
  have hE : E ≤ A := by
    have h := hA m hm1
    have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ 1 := by nlinarith
    have hb : T.betaL m = (T.pl.P m).β := rfl
    rw [hEdef, hb]
    nlinarith
  have hrow : ∀ i, 1 ≤ i → i ≤ a₁ → ∀ u ∈ Icc a' b',
      ‖iteratedDerivWithin i (T.nodeRel l') (Ici (T.pl.tIn l')) u‖ ≤
        C * E * T.pl.Ufan l' k (i - 1) := by
    intro i hi hin u hu
    have huI : u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := ⟨ha.le.trans hu.1, lt_of_le_of_lt hu.2 hb⟩
    have huT : u < T.pl.Tstar := lt_trans huI.2 (hSF.t_lt (k + 1))
    have h := hraw k hk l' hl'k u huI huT (htInk.trans huI.1) i hi (hin.trans ha₁)
    rw [hEdef]; linarith
  obtain ⟨hs, hr⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_relTransfer (T.nodeRel l') (T.pl.tIn l')
      a' b' (T.pl.t (k + 1)) htIn hab hb hsm
    (fun i ↦ C * E * T.pl.Ufan l' k (i - 1)) a₁ hrow
  refine ⟨hs, fun i hi hin x hx ↦ (hr i hi hin x hx).trans ?_⟩
  have hUi1 : 0 ≤ T.pl.Ufan l' k (i - 1) := (hUpos l' k (i - 1) hl'k).le
  have hshift' : T.pl.varpiS l' * T.pl.Ufan l' k (i - 1) ≤ T.pl.Ufan l' k i := by grind
  have hU1 : T.pl.Ufan l' k (i - 1) ≤ T.pl.Ufan l' k i / T.pl.varpiS 0 := by
    rw [le_div_iff₀ hϖ0]
    calc T.pl.Ufan l' k (i - 1) * T.pl.varpiS 0 ≤ T.pl.Ufan l' k (i - 1) * T.pl.varpiS l' :=
          mul_le_mul_of_nonneg_left hϖl hUi1
      _ ≤ T.pl.Ufan l' k i := by rw [mul_comm]; exact hshift'
  have hU2 : T.pl.Ufan l' k i ≤ CM * T.pl.Ufan lam k i := hCM l' lam k i hl' hlam
  calc C * E * T.pl.Ufan l' k (i - 1)
      ≤ C * A * (T.pl.Ufan l' k i / T.pl.varpiS 0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE hC) hU1 hUi1 (by positivity)
    _ ≤ C * A * (CM * T.pl.Ufan lam k i / T.pl.varpiS 0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hU2 hϖ0.le
    _ = C * A / T.pl.varpiS 0 * CM * T.pl.Ufan lam k i := by ring

/-- The time rows of the conjugation factor: on stage windows, `conjFactor l'` and
`conjFactor l' Omega l'` have weighted rows with the fan weights. -/
theorem fanBridge_conjFactor_rows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (n a : ℕ) (ha : a ≤ n) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hfan : FanBoundsR T a)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k n)
    (a₁ : ℕ) (ha₁ : a₁ ≤ a + 1)
    (hΩ : ∃ CΩ : ℝ, 0 ≤ CΩ ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        Kit.Weight.Bdd (CΩ * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a₁
          (T.pl.Omega l') (Icc a' b')) :
    ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) a₁ (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a₁
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := by
  obtain ⟨C, hC0, hS⟩ := hsiteRows
  obtain ⟨CΩ, hCΩ, hΩ'⟩ := hΩ
  have ha₁' : a₁ ≤ n + 1 := ha₁.trans (by omega)
  obtain ⟨CR, hCR0, hR⟩ := fanBridge_conjFactor_rows_s_tr_4_aux_relShiftAll NStar Cr Cg K hK χ₀ hχ η
      T hT hNreg hCrle hxc hnode n a₁ ha₁' C hC0
    (fun k hk l hl u hu huT htIn a ha han ↦ by
      have h := ((hS k hk).nodeRel l (hl.trans (Nat.le_succ k)) u hu huT htIn).2.1 hl a ha han
          (fun h ↦ absurd h (by omega))
      rwa [max_eq_right hl] at h)
  exact fanBridge_conjFactor_rows_s_tr_4_aux_main_of NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hNreg n
      a ha hsites hfan hxc a₁ ha₁ CΩ hCΩ hΩ' CR hCR0 hR

end SolutionConstruction
end Ring
end EulerBlowup
