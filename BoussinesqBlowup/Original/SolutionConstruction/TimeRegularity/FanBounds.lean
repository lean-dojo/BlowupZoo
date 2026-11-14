/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanBounds.Schedule
public import BoussinesqBlowup.Kit.WeightCalc

/-!
# Background smoothness and the lever excursion

Proves that the background coefficients are smooth in time (`bg_coeff_smooth`) and bounds the time
derivatives of the lever excursion `ψ - ψref` on the manoeuvre by a constant times `psi0 varpi^i`
(`lever_excursion_rows`). `fan_currency` and `fan_rho_psi` collect the tilt, slow rate and ratio
facts the fan induction spends, and `eregS7_layer_bounds` bounds `EregS7 - 4 * Cg` for the
background time data. The fan bounds `FanBounds`, the schedule conditions `FanSched` and
`fan_sched` are in `BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanBounds.Schedule`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- The background gradient and temperature gradient at the origin are smooth in time. -/
theorem bg_coeff_smooth (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m k₁ : ℕ) (hm : m ≤ k₁) (t' : ℝ)
    (ht' : t' ∈ T.I k₁) :
    ContDiffOn ℝ ∞ (fun s ↦ (T.bg m t').D s) (Icc (T.tIn m) t') ∧
    ContDiffOn ℝ ∞ (fun s ↦ (T.bg m t').G s) (Icc (T.tIn m) t') := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have htlt := bg_coeff_smooth_aux_tlt NStar Cg T hT
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have ht00 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have ha0 : 0 ≤ T.tIn m := by
    rw [show T.tIn m = T.t (m - 1) from rfl, ← ht00]; exact hmono (Nat.zero_le _)
  have hab : T.tIn m < T.t (k₁ + 1) := lt_of_le_of_lt (hmono (show m - 1 ≤ k₁ by omega)) (htlt k₁)
  have hbT₂ : T.t (k₁ + 1) < T.t (k₁ + 2) := htlt (k₁ + 1)
  have hT₂T : T.t (k₁ + 2) < T.Tstar :=
    lt_of_lt_of_le (htlt (k₁ + 2)) (le_ciSup (f := T.t) hbdd (k₁ + 3))
  have hT₂0 : 0 < T.t (k₁ + 2) := lt_of_le_of_lt ha0 (hab.trans hbT₂)
  have hsub : Icc (T.tIn m) t' ⊆ Icc (T.tIn m) (T.t (k₁ + 1)) := Icc_subset_Icc le_rfl ht'.2
  have hlay : ∀ i, i < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.θL i z.1 z.2) (Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ univ) ∧
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.uL i z.1 z.2 c)
        (Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ univ) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · obtain ⟨hθ, -, hu⟩ := bg_coeff_smooth_aux_base_jointSmooth NStar Cg T hT
          (T.t (k₁ + 2)) hT₂0 hT₂T
      have hs : Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ (univ : Set R2) ⊆ Icc 0 (T.t (k₁ + 2)) ×ˢ univ :=
        prod_mono (Icc_subset_Icc ha0 hbT₂.le) le_rfl
      exact ⟨hθ.mono hs, fun c ↦ (hu c).mono hs⟩
    · obtain ⟨hθ, -, hu⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT i hipos (k₁ + 2)
          (by omega) (by omega)
      have hs : Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ (univ : Set R2) ⊆ Iic (T.t (k₁ + 2)) ×ˢ univ :=
        prod_mono (fun s hs ↦ (hs.2.trans hbT₂.le)) le_rfl
      have hin : ∀ z ∈ Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ (univ : Set R2), T.tIn i ≤ z.1 := fun z hz ↦
        le_trans (hmono (show i - 1 ≤ m - 1 by omega)) hz.1.1
      refine ⟨(hθ.mono hs).congr fun z hz ↦ ?_, fun c ↦ ((hu c).mono hs).congr fun z hz ↦ ?_⟩
      · simp only [ite_eq_left (hin z hz)]
      · simp only [ite_eq_left (hin z hz)]
  set gU : ℝ → R2 → R2 := fun s x ↦ ∑ i ∈ Finset.range m, T.uL i s x with hgU
  set gT : ℝ → R2 → ℝ := fun s x ↦ ∑ i ∈ Finset.range m, T.θL i s x with hgT
  have hgUsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gU z.1 z.2)
      (Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ univ) := by
    rw [contDiffOn_euclidean]
    intro c
    have : (fun z : ℝ × R2 ↦ gU z.1 z.2 c) = fun z ↦ ∑ i ∈ Finset.range m, T.uL i z.1 z.2 c := by
      cas
    rw [this]
    exact ContDiffOn.sum fun i hi ↦ (hlay i (Finset.mem_range.1 hi)).2 c
  have hgTsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gT z.1 z.2)
      (Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ univ) := by
    exact ContDiffOn.sum fun i hi ↦ (hlay i (Finset.mem_range.1 hi)).1
  obtain ⟨hgUd, hgUf⟩ := Kit.fderiv_slice_contDiffOn gU (T.tIn m) (T.t (k₁ + 1)) hgUsm
  obtain ⟨_, hgTf⟩ := Kit.fderiv_slice_contDiffOn gT (T.tIn m) (T.t (k₁ + 1)) hgTsm
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2))
      (Icc (T.tIn m) (T.t (k₁ + 1))) :=
    (contDiffOn_id.prodMk contDiffOn_const)
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc (T.tIn m) (T.t (k₁ + 1)))
      (Icc (T.tIn m) (T.t (k₁ + 1)) ×ˢ univ) := fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDU : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gU s) 0) (Icc (T.tIn m) (T.t (k₁ + 1))) :=
    hgUf.comp hline hlineM
  have hDT : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (gT s) 0) (Icc (T.tIn m) (T.t (k₁ + 1))) :=
    hgTf.comp hline hlineM
  obtain ⟨hψ', hψeq⟩ := bg_coeff_smooth_aux_steer NStar Cg T hT (T.t (k₁ + 2)) hT₂0 hT₂T
  have hsteer : ContDiffOn ℝ ∞ (fun s ↦ deriv T.ψ s • (Jop : R2 →L[ℝ] R2))
      (Icc (T.tIn m) (T.t (k₁ + 1))) := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ deriv T.ψ s) (Icc (T.tIn m) (T.t (k₁ + 1))) :=
      (hψ'.mono (Icc_subset_Icc ha0 hbT₂.le)).congr fun s hs ↦
        hψeq s ⟨ha0.trans hs.1, lt_of_le_of_lt hs.2 hbT₂⟩
    exact h1.smul contDiffOn_const
  have hst : ∀ s, HasFDerivAt (T.uSt s) (deriv T.ψ s • (Jop : R2 →L[ℝ] R2)) 0 := by
    intro s
    have hev : T.uSt s =ᶠ[𝓝 0] ⇑(deriv T.ψ s • (Jop : R2 →L[ℝ] R2)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    exact ((deriv T.ψ s • (Jop : R2 →L[ℝ] R2)).hasFDerivAt).congr_of_eventuallyEq hev
  refine ⟨?_, ?_⟩
  · have hform : ∀ s ∈ Icc (T.tIn m) t', (T.bg m t').D s = deriv T.ψ s • (Jop : R2 →L[ℝ] R2) +
        fderiv ℝ (gU s) 0 := by
      intro s hs
      have hU : (T.bg m t').U s = fun x ↦ T.uSt s x + gU s x := by
        funext x; simp only [TowerData.bg, TowerData.Ult, min_eq_left hs.2, hgU]
      change fderiv ℝ ((T.bg m t').U s) 0 = _
      rw [hU, fderiv_fun_add (hst s).differentiableAt (hgUd s (hsub hs) 0).differentiableAt,
          (hst s).fderiv]
    exact ((hsteer.add hDU).mono hsub).congr hform
  · have hform : ∀ s ∈ Icc (T.tIn m) t', (T.bg m t').G s =
        (fderiv ℝ (gT s) 0 (e 0)) • e 0 + (fderiv ℝ (gT s) 0 (e 1)) • e 1 := by
      intro s hs
      have hTh : (T.bg m t').Th s = gT s := by
        funext x; simp only [TowerData.bg, TowerData.Thlt, min_eq_left hs.2, hgT]
      change (pd 0 ((T.bg m t').Th s) 0) • e 0 + (pd 1 ((T.bg m t').Th s) 0) • e 1 = _
      rw [hTh]; rfl
    have h0 : ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (gT s) 0 (e 0)) • (e 0 : R2) +
        (fderiv ℝ (gT s) 0 (e 1)) • (e 1 : R2))
        (Icc (T.tIn m) (T.t (k₁ + 1))) :=
      ((hDT.clm_apply contDiffOn_const).smul contDiffOn_const).add
        ((hDT.clm_apply contDiffOn_const).smul contDiffOn_const)
    exact (h0.mono hsub).congr hform

/-- An upper bound inside an interval passes to the right end by continuity. -/
private theorem lever_excursion_rows_aux_llim (G : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hG : ContinuousOn G (Icc a b))
    (hM : ∀ x ∈ Ioo a b, G x ≤ M) : G b ≤ M := by
  have hc : ContinuousWithinAt G (Ioo a b) b := (hG b ⟨hab.le, le_rfl⟩).mono fun x hx ↦
      ⟨hx.1.le, hx.2.le⟩
  have : (𝓝[Ioo a b] b).NeBot := right_nhdsWithin_Ioo_neBot hab
  exact le_of_tendsto hc.tendsto (eventually_nhdsWithin_of_forall hM)

/-- A lower bound inside an interval passes to the right end by continuity. -/
private theorem lever_excursion_rows_aux_llim' (G : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hG : ContinuousOn G (Icc a b))
    (hM : ∀ x ∈ Ioo a b, M ≤ G x) : M ≤ G b := by
  have hc : ContinuousWithinAt G (Ioo a b) b := (hG b ⟨hab.le, le_rfl⟩).mono fun x hx ↦
      ⟨hx.1.le, hx.2.le⟩
  have : (𝓝[Ioo a b] b).NeBot := right_nhdsWithin_Ioo_neBot hab
  exact ge_of_tendsto hc.tendsto (eventually_nhdsWithin_of_forall hM)

/-- For `0 ≤ x ≤ 1/100`, `cos x ≥ 1/2` and `0 ≤ tan x ≤ 2 x` with `0.99 tan x ≤ x`. -/
theorem lever_excursion_rows_aux_tan (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 100) :
    1 / 2 ≤ Real.cos x ∧ 0 ≤ Real.tan x ∧ Real.tan x ≤ 2 * x ∧ (99 / 100) * Real.tan x ≤ x := by
  have hcos : 1 / 2 ≤ Real.cos x := by cas
  have hcos' : (99 / 100 : ℝ) ≤ Real.cos x := by cega
  have hcpos : 0 < Real.cos x := by linarith
  have hsin0 : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
  have hsinle : Real.sin x ≤ x := Real.sin_le h0
  have htan : Real.tan x = Real.sin x / Real.cos x := Real.tan_eq_sin_div_cos x
  refine ⟨hcos, ?_, ?_, ?_⟩
  · rw [htan]; positivity
  · rw [htan, div_le_iff₀ hcpos]; nlinarith
  · rw [htan]
    have : (99 / 100 : ℝ) * (Real.sin x / Real.cos x) =
        Real.sin x * ((99 / 100) / Real.cos x) := by ring
    rw [this]
    have h2 : (99 / 100 : ℝ) / Real.cos x ≤ 1 := by rw [div_le_one hcpos]; exact hcos'
    nlinarith

/-- The hump slope at the crossing is at most `2 B + 28 e^(-4) / flatZ`. -/
private theorem lever_excursion_rows_aux_sigmav (ψ₀ : ℝ) (hψ0 : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1 / 100) (Cf : ℝ → ℝ)
    (S sv σv B : ℝ) (hsv : sv ∈ Ioo 0 S) (hC : ContDiffOn ℝ ∞ Cf (Icc 0 S))
    (hC1 : |iteratedDerivWithin 1 Cf (Icc 0 S) sv| ≤ B) (hC0 : |Cf sv| ≤ 7)
    (hσ : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (Cf s)) σv (Iic sv) sv) :
    |σv| ≤ 2 * B + 28 * (Real.exp (-4) / flatZ) := by
  have hnhds : Icc 0 S ∈ 𝓝 sv := Icc_mem_nhds hsv.1 hsv.2
  have hCd : DifferentiableAt ℝ Cf sv :=
    ((hC.differentiableOn (by simp)).differentiableAt hnhds)
  have hCder : deriv Cf sv = iteratedDerivWithin 1 Cf (Icc 0 S) sv := by
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds]
  have hHd := ReducedSystem.flatStep_hasDerivAt_aux sv
  have hq01 : 0 ≤ flatStep sv ∧ flatStep sv ≤ 1 := by
    refine ⟨?_, ?_⟩
    · have := (ReducedSystem.flatStep_monotone).1 (show (0 : ℝ) ≤ sv from hsv.1.le)
      rwa [ReducedSystem.flatStep_of_nonpos 0 le_rfl] at this
    · rcases le_or_gt 1 sv with h | h
      · rw [ReducedSystem.flatStep_of_one_le sv h]
      · have := (ReducedSystem.flatStep_monotone).1 h.le
        rwa [ReducedSystem.flatStep_of_one_le 1 le_rfl] at this
  have hx0 : 0 ≤ ψ₀ * flatStep sv := mul_nonneg hψ0.le hq01.1
  have hx1 : ψ₀ * flatStep sv ≤ 1 / 100 := by nlinarith [hq01.2]
  obtain ⟨hcos, htan0, htan2, -⟩ := lever_excursion_rows_aux_tan (ψ₀ * flatStep sv) hx0 hx1
  have hcosne : Real.cos (ψ₀ * flatStep sv) ≠ 0 := by linarith
  have hinner : HasDerivAt (fun s ↦ ψ₀ * flatStep s) (ψ₀ * deriv flatStep sv) sv := by
    have := hHd.const_mul ψ₀
    rw [hHd.deriv]; exact this
  have htanD : HasDerivAt (fun s ↦ Real.tan (ψ₀ * flatStep s))
      ((1 / Real.cos (ψ₀ * flatStep sv) ^ 2) * (ψ₀ * deriv flatStep sv)) sv := by
    have h := (Real.hasDerivAt_tan hcosne).comp sv hinner
    exact h
  have hf : HasDerivAt (fun s ↦ overTilt ψ₀ (flatControl s) (Cf s))
      ((deriv Cf sv * Real.tan (ψ₀ * flatStep sv) +
        Cf sv * ((1 / Real.cos (ψ₀ * flatStep sv) ^ 2) * (ψ₀ * deriv flatStep sv))) / ψ₀) sv := by
    have h := ((hCd.hasDerivAt).mul htanD).div_const ψ₀
    have e : (fun s ↦ overTilt ψ₀ (flatControl s) (Cf s)) = fun s ↦
        Cf s * Real.tan (ψ₀ * flatStep s) / ψ₀ := by
      rfl
    rw [e]; exact h
  have heq : σv = deriv Cf sv * Real.tan (ψ₀ * flatStep sv) / ψ₀ +
      Cf sv * ((1 / Real.cos (ψ₀ * flatStep sv) ^ 2) * (ψ₀ * deriv flatStep sv)) / ψ₀ := by
    rw [← add_div]
    exact (uniqueDiffOn_Iic sv sv Set.self_mem_Iic).eq_deriv _ hσ hf.hasDerivWithinAt
  have hH0 := (ReducedSystem.flatStep_monotone).2 sv
  have hH1 := ReducedSystem.flatStep_deriv_le sv
  have h1 : |deriv Cf sv * Real.tan (ψ₀ * flatStep sv) / ψ₀| ≤ 2 * B := by
    rw [abs_div, abs_mul, abs_of_pos hψ0, abs_of_nonneg htan0, hCder]
    rw [div_le_iff₀ hψ0]
    have hB : 0 ≤ B := (abs_nonneg _).trans hC1
    calc |iteratedDerivWithin 1 Cf (Icc 0 S) sv| * Real.tan (ψ₀ * flatStep sv) ≤
          B * (2 * (ψ₀ * flatStep sv)) :=
          mul_le_mul hC1 htan2 htan0 hB
      _ = 2 * B * ψ₀ * flatStep sv := by ring
      _ ≤ 2 * B * ψ₀ * 1 := mul_le_mul_of_nonneg_left hq01.2 (by positivity)
      _ = 2 * B * ψ₀ := by ring
  have h2 : |Cf sv * ((1 / Real.cos (ψ₀ * flatStep sv) ^ 2) * (ψ₀ * deriv flatStep sv)) / ψ₀| ≤
      28 * (Real.exp (-4) / flatZ) := by
    have e : Cf sv * ((1 / Real.cos (ψ₀ * flatStep sv) ^ 2) * (ψ₀ * deriv flatStep sv)) / ψ₀ =
        Cf sv * (deriv flatStep sv / Real.cos (ψ₀ * flatStep sv) ^ 2) := by field_simp
    rw [e, abs_mul]
    have hc2 : 1 / 4 ≤ Real.cos (ψ₀ * flatStep sv) ^ 2 := by nlinarith
    have hfrac : |deriv flatStep sv / Real.cos (ψ₀ * flatStep sv) ^ 2| ≤
        4 * (Real.exp (-4) / flatZ) := by
      rw [abs_of_nonneg (div_nonneg hH0 (by positivity)), div_le_iff₀ (by positivity)]
      nlinarith
    calc |Cf sv| * |deriv flatStep sv / Real.cos (ψ₀ * flatStep sv) ^ 2| ≤
          7 * (4 * (Real.exp (-4) / flatZ)) :=
          mul_le_mul hC0 hfrac (abs_nonneg _) (by norm_num)
      _ = 28 * (Real.exp (-4) / flatZ) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Iterated derivatives of `p (varpi (t - m))` are `varpi^n` times those of `p`. -/
theorem lever_excursion_rows_aux_affine (ϖ m b S : ℝ) (hϖ : 0 < ϖ) (hmb : m < b)
    (hS : S = ϖ * (b - m)) :
    ∀ (n : ℕ) (p : ℝ → ℝ), ContDiffOn ℝ ∞ p (Icc 0 S) → ∀ t ∈ Icc m b,
      iteratedDerivWithin n (fun t' ↦ p (ϖ * (t' - m))) (Icc m b) t =
        ϖ ^ n * iteratedDerivWithin n p (Icc 0 S) (ϖ * (t - m)) := by
  have hSpos : 0 < S := by rw [hS]; exact mul_pos hϖ (by linarith)
  have hmap : MapsTo (fun t' ↦ ϖ * (t' - m)) (Icc m b) (Icc 0 S) := fun u hu ↦
    ⟨mul_nonneg hϖ.le (by linarith [hu.1]),
      by rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  have hU := uniqueDiffOn_Icc hmb
  have hUS := uniqueDiffOn_Icc hSpos
  have haffsm : ContDiff ℝ ∞ (fun t' : ℝ ↦ ϖ * (t' - m)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  intro n
  induction n with
  | zero => intro p _ t _; simp
  | succ n ih =>
    intro p hp t ht
    have hder : EqOn (derivWithin (fun t' ↦ p (ϖ * (t' - m))) (Icc m b))
        (fun u ↦ ϖ * derivWithin p (Icc 0 S) (ϖ * (u - m))) (Icc m b) := by
      intro u hu
      have hpd : DifferentiableWithinAt ℝ p (Icc 0 S) (ϖ * (u - m)) :=
        (hp.differentiableOn (by simp)) _ (hmap hu)
      have haff : HasDerivWithinAt (fun t' : ℝ ↦ ϖ * (t' - m)) ϖ (Icc m b) u := by cas
      have hcomp : HasDerivWithinAt (fun t' ↦ p (ϖ * (t' - m)))
          (derivWithin p (Icc 0 S) (ϖ * (u - m)) * ϖ)
          (Icc m b) u := hpd.hasDerivWithinAt.comp u haff hmap
      change derivWithin (fun t' ↦ p (ϖ * (t' - m))) (Icc m b) u =
          ϖ * derivWithin p (Icc 0 S) (ϖ * (u - m))
      rw [hcomp.derivWithin (hU u hu)]; ring
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hder ht]
    have hp' : ContDiffOn ℝ ∞ (derivWithin p (Icc 0 S)) (Icc 0 S) :=
      ((contDiffOn_infty_iff_derivWithin hUS).1 hp).2
    have hin : ContDiffOn ℝ ∞ (fun t' ↦ derivWithin p (Icc 0 S) (ϖ * (t' - m))) (Icc m b) :=
      hp'.comp haffsm.contDiffOn hmap
    rw [iteratedDerivWithin_const_mul ht hU ϖ
        ((hin.of_le (by exact_mod_cast le_top)).contDiffWithinAt ht),
      ih _ hp' t ht, iteratedDerivWithin_succ', pow_succ]
    ring

/-- The time derivatives of the lever excursion `ψ - ψref` on the manoeuvre are at most a constant
times `psi0 varpi^i`. -/
theorem lever_excursion_rows (T : TowerData κ Pr) (k : ℕ) (c : ControlMember flatScheme)
    (Sfun ψref : ℝ → ℝ)
    (htkms : T.t k < T.manStart (k + 1)) (hmsb : T.manStart (k + 1) < T.t (k + 1))
    (htk0 : 0 ≤ T.t k)
    (hψsm : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t (k + 1))))
    (hrefl : ∀ t' ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)),
      HasDerivWithinAt ψref (-(Sfun t')) (Icc (T.manStart (k + 1)) (T.t (k + 1))) t')
    (hexc : flatScheme.IsExcursion (T.psi0 (k + 1)) c.D (fun s ↦
      T.ψ (T.ofSlow k s) - ψref (T.ofSlow k s))
      (fun s ↦ T.childC k (T.ofSlow k s)) (T.slow k (T.t (k + 1))))
    (N : ℕ) (hN : 1 ≤ N) (hψ0 : 0 < T.psi0 (k + 1)) (hψ1 : T.psi0 (k + 1) ≤ 1 / 100)
    (hϖ : 0 < T.varpiS k)
    (hSsm : ContDiffOn ℝ ∞ (Sfun) (Icc (T.t k) (T.t (k + 1))))
    (CC : ℝ) (hCC : 1 ≤ CC)
    (hCrow : ∀ i, 1 ≤ i → i ≤ N → ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |iteratedDerivWithin i (fun s' ↦ T.childC k (T.ofSlow k s'))
          (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ CC)
    (hCsm : ContDiffOn ℝ ∞ (fun s' ↦ T.childC k (T.ofSlow k s')) (Icc 0 (T.slow k (T.t (k + 1)))))
    (hdrive : ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), StageDrive T T k t')
    (CP : ℝ) (hCP0 : 0 ≤ CP)
    (hP : ∀ (σv D sv smax : ℝ) (Cfun : ℝ → ℝ),
      σv ∈ Icc (-(2 * CC + 28 * (Real.exp (-4) / flatZ))) (2 * CC + 28 * (Real.exp (-4) / flatZ)) →
      D ∈ Icc (1 / 5 : ℝ) (8 / 5) → 0 < sv → sv + D ≤ smax →
      ContDiffOn ℝ ∞ Cfun (Icc 0 smax) →
      (∀ s ∈ Icc sv smax, Cfun s ∈ Icc (99 / 100 : ℝ) 7) →
      (∀ i, 1 ≤ i → i ≤ N → ∀ s ∈ Icc 0 smax,
          |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ CC ^ i) →
      ContDiffOn ℝ ∞ (ReducedSystem.flatRealizedControl (T.psi0 (k + 1)) σv D sv Cfun)
              (Icc 0 smax) →
      ∀ i ≤ N, ∀ s ∈ Icc 0 smax,
        |iteratedDerivWithin i (ReducedSystem.flatRealizedControl (T.psi0 (k + 1)) σv D sv Cfun)
            (Icc 0 smax)
            s| ≤ CP * (1 + CC) ^ i) :
    ContDiffOn ℝ ∞ (fun x ↦ T.ψ x - ψref x) (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
    ∀ i ≤ N, ∀ t' ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ T.ψ x - ψref x) (Icc (T.manStart (k + 1)) (T.t (k + 1))) t'| ≤
        CP * (1 + CC) ^ N * T.psi0 (k + 1) * T.varpiS k ^ i := by
  set tk := T.t k
  set b := T.t (k + 1)
  set ms := T.manStart (k + 1)
  set ψ₀ := T.psi0 (k + 1)
  set ϖ := T.varpiS k
  set S := T.slow k b with hSdef
  set Cs : ℝ → ℝ := fun s' ↦ T.childC k (T.ofSlow k s')
  dsimp only [flatScheme] at hexc
  obtain ⟨sv, σv, hsv0, _, hat, hσ, hpe, hSD⟩ := hexc
  set p := ReducedSystem.flatRealizedControl ψ₀ σv c.D sv Cs
  have hslow : ∀ u, T.slow k u = ϖ * (u - ms) := fun u ↦ by rfl
  have hofslow : ∀ s, T.ofSlow k s = ms + s / ϖ := fun s ↦ rfl
  have hϖne : ϖ ≠ 0 := hϖ.ne'
  have hinv1 : ∀ u, T.ofSlow k (T.slow k u) = u := fun u ↦ by grind
  have hinv2 : ∀ s, T.slow k (T.ofSlow k s) = s := fun s ↦ by grind
  have hSeq' : S = ϖ * (b - ms) := by rw [hSdef, hslow]
  have hSpos : 0 < S := by rw [hSeq']; exact mul_pos hϖ (by linarith)
  have hDpos : 0 < c.D := c.pos
  have hSeq : S = sv + c.D := hSD
  have hsvS : sv < S := by linarith
  have hsplit : ∀ u ∈ Icc ms b, T.ψ u - ψref u = ψ₀ * p (ϖ * (u - ms)) := by
    intro u hu
    have hs0 : 0 ≤ T.slow k u := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1])
    have h := hpe (T.slow k u) hs0
    rw [hinv1] at h
    rw [← hslow u]; exact h
  have hIsub : Icc ms b ⊆ Icc tk b := fun u hu ↦ ⟨htkms.le.trans hu.1, hu.2⟩
  have hSsm' : ContDiffOn ℝ ∞ (Sfun) (Icc ms b) := hSsm.mono hIsub
  have hrefsm : ContDiffOn ℝ ∞ ψref (Icc ms b) := by
    apply (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hmsb)).2
    refine ⟨fun u hu ↦ (hrefl u hu).differentiableWithinAt, ?_⟩
    exact hSsm'.neg.congr fun u hu ↦ (hrefl u hu).derivWithin (uniqueDiffOn_Icc hmsb u hu)
  have hψsm' : ContDiffOn ℝ ∞ T.ψ (Icc ms b) :=
    hψsm.mono fun u hu ↦ ⟨htk0.trans (htkms.le.trans hu.1), hu.2⟩
  have hqsm : ContDiffOn ℝ ∞ (fun x ↦ T.ψ x - ψref x) (Icc ms b) := hψsm'.sub hrefsm
  have hmapo : MapsTo (T.ofSlow k) (Icc 0 S) (Icc ms b) := by
    intro s hs
    rw [hofslow]
    have h1 : 0 ≤ s / ϖ := div_nonneg hs.1 hϖ.le
    have h2 : s / ϖ ≤ b - ms := by
      rw [div_le_iff₀ hϖ]; have := hs.2; rw [hSeq'] at this; linarith
    exact ⟨by linarith, by linarith⟩
  have hofsm : ContDiff ℝ ∞ (T.ofSlow k) := by
    change ContDiff ℝ ∞ (fun s ↦ T.manStart (k + 1) + s / T.varpiS k)
    exact contDiff_const.add (contDiff_id.div_const _)
  have hpsm : ContDiffOn ℝ ∞ p (Icc 0 S) := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ (T.ψ (T.ofSlow k s) - ψref (T.ofSlow k s)) / ψ₀) (Icc 0 S) :=
      ((hψsm'.comp hofsm.contDiffOn hmapo).sub (hrefsm.comp hofsm.contDiffOn hmapo)).div_const _
    refine h1.congr fun s hs ↦ ?_
    have h := hpe s hs.1
    rw [eq_div_iff hψ0.ne', mul_comm]
    exact h.symm
  have hCat : ∀ s ∈ Ico 0 S, T.ofSlow k s ∈ Ico tk b ∧ ms ≤ T.ofSlow k s ∧
      T.slow k (T.ofSlow k s) = s := by
    intro s hs
    refine ⟨⟨htkms.le.trans (hmapo ⟨hs.1, hs.2.le⟩).1, ?_⟩, (hmapo ⟨hs.1, hs.2.le⟩).1, hinv2 s⟩
    rw [hofslow]
    have : s / ϖ < b - ms := by
      rw [div_lt_iff₀ hϖ]; have := hs.2; rw [hSeq'] at this; linarith
    linarith
  obtain ⟨-, -, -, htan99⟩ := lever_excursion_rows_aux_tan ψ₀ hψ0.le hψ1
  have htanpos : 0 < Real.tan ψ₀ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψ0 (by linarith [Real.pi_gt_three])
  have hfloor : (99 / 100 : ℝ) ≤ ψ₀ / Real.tan ψ₀ := by
    rw [le_div_iff₀ htanpos]; exact htan99
  have hClo : ∀ s ∈ Ico sv S, (99 / 100 : ℝ) ≤ Cs s := by
    intro s hs
    obtain ⟨hu, hmsu, hsl⟩ := hCat s ⟨hsv0.le.trans hs.1, hs.2⟩
    have hfl := (hdrive _ hu).2.2.1 hmsu ⟨sv, ⟨hsv0.le, by rw [hsl]; exact hs.1⟩, hat⟩
    exact hfloor.trans hfl
  have hChi : ∀ s ∈ Ico 0 S, Cs s ≤ 7 := by
    intro s hs
    obtain ⟨hu, hmsu, -⟩ := hCat s hs
    exact (hdrive _ hu).2.2.2.2.1 hmsu
  have hCcont : ContinuousOn Cs (Icc 0 S) := hCsm.continuousOn
  have hCrange : ∀ s ∈ Icc sv S, Cs s ∈ Icc (99 / 100 : ℝ) 7 := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact ⟨hClo s ⟨hs.1, hlt⟩, hChi s ⟨hsv0.le.trans hs.1, hlt⟩⟩
    · rw [heq]
      exact ⟨lever_excursion_rows_aux_llim' Cs sv S _ hsvS (hCcont.mono fun x hx ↦
          ⟨hsv0.le.trans hx.1, hx.2⟩)
          fun x hx ↦ hClo x ⟨hx.1.le, hx.2⟩,
        lever_excursion_rows_aux_llim Cs 0 S _ hSpos hCcont fun x hx ↦ hChi x ⟨hx.1.le, hx.2⟩⟩
  have hCrow' : ∀ i, 1 ≤ i → i ≤ N →
      ∀ s ∈ Icc 0 S, |iteratedDerivWithin i Cs (Icc 0 S) s| ≤ CC ^ i := by
    intro i hi hin s hs
    exact (hCrow i hi hin s hs).trans (le_self_pow₀ hCC (by omega))
  have hσv : |σv| ≤ 2 * CC + 28 * (Real.exp (-4) / flatZ) := by
    have hC1 : |iteratedDerivWithin 1 Cs (Icc 0 S) sv| ≤ CC :=
      hCrow 1 le_rfl hN sv ⟨hsv0.le, hsvS.le⟩
    have hC0 : |Cs sv| ≤ 7 := by grind
    exact lever_excursion_rows_aux_sigmav ψ₀ hψ0 hψ1 Cs S sv σv CC ⟨hsv0, hsvS⟩ hCsm hC1 hC0 hσ
  have hDbox : c.D ∈ Icc (1 / 5 : ℝ) (8 / 5) := by
    refine ⟨?_, ?_⟩
    · have h := c.lo; rw [flatScheme.u0_eq] at h; linarith
    · have h := c.le; rw [flatScheme.Dhi_eq] at h; norm_num at h ⊢; exact h
  have hpb : ∀ i ≤ N, ∀ s ∈ Icc 0 S, |iteratedDerivWithin i p (Icc 0 S) s| ≤ CP * (1 + CC) ^ N := by
    intro i hi s hs
    have h := hP σv c.D sv S Cs (abs_le.1 hσv) hDbox hsv0 hSeq.ge hCsm hCrange hCrow' hpsm i hi s hs
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hi) hCP0)
  have hmap' : MapsTo (fun u ↦ ϖ * (u - ms)) (Icc ms b) (Icc 0 S) := fun u hu ↦
    ⟨mul_nonneg hϖ.le (by linarith [hu.1]),
      by rw [hSeq']; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  refine ⟨hqsm, fun i hi u hu ↦ ?_⟩
  have hinner : ContDiffOn ℝ ∞ (fun u' ↦ p (ϖ * (u' - ms))) (Icc ms b) :=
    hpsm.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn hmap'
  have hcongr : EqOn (fun x ↦ T.ψ x - ψref x) (fun u' ↦ ψ₀ * p (ϖ * (u' - ms))) (Icc ms b) := hsplit
  rw [iteratedDerivWithin_congr hcongr hu,
    iteratedDerivWithin_const_mul hu (uniqueDiffOn_Icc hmsb) ψ₀
      ((hinner.of_le (by exact_mod_cast le_top)).contDiffWithinAt hu),
    lever_excursion_rows_aux_affine ϖ ms b S hϖ hmsb hSeq' i p hpsm u hu, abs_mul, abs_mul,
      abs_of_pos hψ0,
    abs_of_pos (pow_pos hϖ i)]
  have h := hpb i hi _ (hmap' hu)
  calc ψ₀ * (ϖ ^ i * |iteratedDerivWithin i p (Icc 0 S) (ϖ * (u - ms))|)
      ≤ ψ₀ * (ϖ ^ i * (CP * (1 + CC) ^ N)) := by gcongr
    _ = CP * (1 + CC) ^ N * ψ₀ * ϖ ^ i := by ring

/-- A sequence that grows by `1/q` sums below its last term over `1 - q`. -/
theorem fan_currency_aux_revgeom (g : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (h0 : ∀ m, 0 ≤ g m)
    (hlad : ∀ m, g m ≤ q * g (m + 1)) (l : ℕ) (hl : 1 ≤ l) :
    (1 - q) * ∑ l' ∈ Finset.range l, g l' ≤ g (l - 1) := by
  induction l, hl using Nat.le_induction with
  | base => rw [Finset.sum_range_one, Nat.sub_self]; nlinarith [h0 0]
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have h1 := hlad (n - 1)
    rw [show n - 1 + 1 = n by omega] at h1
    nlinarith [h0 n]

/-- The sums `∑ varpi psi0 Ufan` over the older layers are bounded. -/
private theorem fan_currency_aux_hold (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (i : ℕ) :
    ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k, T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ C := by
  have hF := fan_sched NStar T hT
  have hpos := hF.pos
  obtain ⟨q, hq0, hq1, hq⟩ := hF.varpi_ladder
  have hq' : 0 < 1 - q := by linarith
  obtain ⟨Ξ, hΞ⟩ := fan_sched_aux_xi_sum NStar T hT (i + 1)
  have hgeo : ∀ m, ∑ l' ∈ Finset.range (m + 1), T.varpiS l' ≤ T.varpiS m / (1 - q) := by
    intro m
    have key := fan_currency_aux_revgeom T.varpiS q hq0.le (fun n ↦ (hpos n).2.le) hq
        (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at key
    rw [le_div_iff₀ hq']; linarith
  refine ⟨Ξ / (1 - q), fun k ↦ ?_⟩
  have hf : ∀ l' m, 0 ≤ T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) :=
    fun l' m ↦ mul_nonneg (hpos l').2.le (mul_pos (hpos m).1 (pow_pos (hpos m).2 i)).le
  have hterm : ∀ l' ∈ Finset.range k, T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) =
      ∑ m ∈ Finset.range (k + 1), if l' ≤
        m then T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) else 0 := by
    intro l' _
    unfold TowerData.Ufan
    rw [mul_div_cancel₀ _ (hpos l').1.ne', Finset.mul_sum]
    have hfil : (Finset.range (k + 1)).filter (fun m ↦ l' ≤ m) = Finset.Icc l' k := by grind
    rw [← Finset.sum_filter, hfil]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range (k + 1),
      ∑ l' ∈ Finset.range k, (if l' ≤
        m then T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) else 0) ≤
        T.psi0 (m + 1) * T.varpiS m ^ (i + 1) / (1 - q) := by
    intro m _
    calc ∑ l' ∈ Finset.range k, (if l' ≤
        m then T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) else 0)
        ≤ ∑ l' ∈ Finset.range (m + 1), T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l' _ _ ↦ hf l' m)
          intro l' hl'
          simp only [Finset.mem_filter, Finset.mem_range] at hl' ⊢; omega
      _ = (∑ l' ∈ Finset.range (m + 1), T.varpiS l') * (T.psi0 (m + 1) * T.varpiS m ^ i) := by
          rw [Finset.sum_mul]
      _ ≤ T.varpiS m / (1 - q) * (T.psi0 (m + 1) * T.varpiS m ^ i) :=
          mul_le_mul_of_nonneg_right (hgeo m) (mul_pos (hpos m).1 (pow_pos (hpos m).2 i)).le
      _ = T.psi0 (m + 1) * T.varpiS m ^ (i + 1) / (1 - q) := by rw [pow_succ]; ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hΞ (k + 1)) hq'.le

/-- The currency of the fan induction: the tilts decrease and the slow rates increase with the
layer, power sums of the slow rates are dominated by their last term, fan sums are bounded by powers
of the slow rate, and the weighted older sums are bounded. -/
theorem fan_currency (NStar : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpecCore NStar T) :
    (∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.varpiS l ≤ T.varpiS l') ∧
    (∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
      T.varpiS l ≤ C * (T.sigmaFlat l * T.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.varpiS l' * T.Ufan l k i ≤ T.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.varpiS l' ^ (i + 1) ≤
      C * T.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ C) := by
  have hF := fan_sched NStar T hT
  have hpos := hF.pos
  have hanti : Antitone (fun m ↦ T.psi0 (m + 1)) := antitone_nat_of_succ_le hF.psi_mono
  obtain ⟨q, hq0, hq1, hq⟩ := hF.varpi_ladder
  have hle : ∀ n, T.varpiS n ≤ T.varpiS (n + 1) := fun n ↦ by
    have := hq n; have := (hpos (n + 1)).2; nlinarith
  have hmono : Monotone T.varpiS := monotone_nat_of_le_succ hle
  have h7 : ∀ l k i, T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i := by
    intro l k i; unfold TowerData.Ufan; rw [mul_div_cancel₀ _ (hpos l).1.ne']
  refine ⟨fun l l' h ↦ hanti h, fun l l' h ↦ hmono h, fun l ↦ ⟨(hpos l).1, (hpos l).2, ?_⟩, ?_,
      fun l ↦ ?_, ?_,
    fun l k i _ ↦ h7 l k i, fun l k i _ m hm ↦ ?_, fun l' l k i hl'l _ ↦ ?_, ?_,
    fun a ↦ fan_sched_aux_Uvarpi NStar T hT a, fun i ↦ fan_currency_aux_hold NStar T hT i⟩
  · unfold TowerData.sigmaFlat
    exact Real.sqrt_pos.2 (mul_pos hT.kpos (staircase_facts_Apos_aux NStar T hT l))
  · obtain ⟨C, hC⟩ := fan_sched_aux_sigma_psi NStar T hT
    exact ⟨C, fun l ↦ ⟨(hC l).1, by rw [← mul_assoc]; exact (hC l).2⟩⟩
  · exact ⟨fun n ↦ pow_pos (hpos l).2 n, fun m n ↦ by grind⟩
  · obtain ⟨C, hC⟩ := hF.U_submult
    exact ⟨C, fun l k hlk ↦ ⟨fun n ↦ hF.U_pos l k n hlk, fun m n ↦ hC l k m n hlk⟩⟩
  · rw [h7]
    exact Finset.single_le_sum (fun m' _ ↦ (mul_pos (hpos m').1 (pow_pos (hpos m').2 i)).le) hm
  · unfold TowerData.Ufan
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hpos l).1.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm' : l' ≤ m := hl'l.trans (Finset.mem_Icc.1 hm).1
    calc T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i)
        = T.psi0 (m + 1) * T.varpiS m ^ i * T.varpiS l' := by ring
      _ ≤ T.psi0 (m + 1) * T.varpiS m ^ i * T.varpiS m :=
          mul_le_mul_of_nonneg_left (hmono hm') (mul_pos (hpos m).1 (pow_pos (hpos m).2 i)).le
      _ = T.psi0 (m + 1) * T.varpiS m ^ (i + 1) := by ring
  · refine ⟨1 / (1 - q), fun i l hl ↦ ?_⟩
    have hq' : 0 < 1 - q := by linarith
    have hlad : ∀ m, T.varpiS m ^ (i + 1) ≤ q * T.varpiS (m + 1) ^ (i + 1) := by
      intro m
      have h1 : T.varpiS m ^ (i + 1) ≤ (q * T.varpiS (m + 1)) ^ (i + 1) :=
        pow_le_pow_left₀ (hpos m).2.le (hq m) _
      have h2 : q ^ (i + 1) ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
      rw [mul_pow] at h1
      nlinarith [pow_pos (hpos (m + 1)).2 (i + 1)]
    have key := fan_currency_aux_revgeom (fun m ↦ T.varpiS m ^ (i + 1)) q hq0.le
      (fun m ↦ (pow_pos (hpos m).2 _).le) hlad l hl
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hq']
    linarith

/-- Under the gap law `rho m psi0 (m + 1)^2 ≥ 1/10`. -/
private theorem fan_rho_psi_aux_sched (frakA rho : ℕ → ℝ) (h : Schedule.GapLaw frakA rho)
    (m : ℕ) (hm : 1 ≤ m) :
    1 / 10 ≤ rho m * Schedule.psi0R frakA (Schedule.steerR frakA rho) (m + 1) ^ 2 := by
  have hA := h.frakA_pos
  have hρ : 0 < rho m := lt_of_lt_of_le (by norm_num) (h.rho_floor m hm)
  rcases (show m = 1 ∨ 2 ≤ m by omega) with h1 | h2
  · subst h1
    have hs : Schedule.steerR frakA rho (1 + 1) = 0.45 / Real.sqrt 2 := by rfl
    have hθsq : (0.45 / Real.sqrt 2) ^ 2 = 0.10125 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    unfold Schedule.psi0R
    rw [hs, show (1 + 1 - 1 : ℕ) = 1 from rfl, h.mult 1 le_rfl, show (1 - 1 : ℕ) =
        0 from rfl, mul_pow, hθsq]
    have hA0 := hA 0
    have hρ1 : frakA 0 ^ 2 ≤ rho 1 := by
      have := h.rho1; have := h.frakA0; nlinarith [sq_nonneg (frakA 0)]
    have e : rho 1 * (0.10125 * ((frakA 0 * rho 1) ^ (-(1 / 3 : ℝ))) ^ 2) =
        0.10125 * (rho 1 ^ (1 / 3 : ℝ) * frakA 0 ^ (-(2 / 3 : ℝ))) := by
      rw [Real.mul_rpow hA0.le hρ.le, mul_pow, ← Real.rpow_natCast (frakA 0 ^ (-(1 / 3 : ℝ))),
        ← Real.rpow_natCast (rho 1 ^ (-(1 / 3 : ℝ))), ← Real.rpow_mul hA0.le, ← Real.rpow_mul hρ.le]
      have e1 : rho 1 = rho 1 ^ (1 : ℝ) := (Real.rpow_one _).symm
      have e2 : rho 1 ^ (1 : ℝ) * rho 1 ^ (-(1 / 3 : ℝ) * ((2 : ℕ) : ℝ)) = rho 1 ^ (1 / 3 : ℝ) := by
        cas
      calc rho 1 * (0.10125 * (frakA 0 ^ (-(1 / 3 : ℝ) * ((2 : ℕ) : ℝ)) * rho 1 ^
          (-(1 / 3 : ℝ) * ((2 : ℕ) : ℝ))))
          = 0.10125 * ((rho 1 ^ (1 : ℝ) * rho 1 ^ (-(1 / 3 : ℝ) * ((2 : ℕ) : ℝ))) * frakA 0 ^
            (-(1 / 3 : ℝ) * ((2 : ℕ) : ℝ))) := by
            grind
        _ = _ := by rw [e2]; norm_num
    rw [e]
    have hX : 1 ≤ rho 1 ^ (1 / 3 : ℝ) * frakA 0 ^ (-(2 / 3 : ℝ)) := by
      have h13 : frakA 0 ^ (2 / 3 : ℝ) ≤ rho 1 ^ (1 / 3 : ℝ) := by
        have : (frakA 0 ^ 2) ^ (1 / 3 : ℝ) ≤ rho 1 ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hρ1 (by norm_num)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hA0.le,
            show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at this
      have hinv : frakA 0 ^ (2 / 3 : ℝ) * frakA 0 ^ (-(2 / 3 : ℝ)) = 1 := by cas
      have h0 : 0 ≤ frakA 0 ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hA0.le _
      nlinarith [mul_le_mul_of_nonneg_right h13 h0]
    nlinarith
  · obtain ⟨e1, -⟩ := Schedule.Xi_summable_form_aux frakA rho h m h2
    rw [e1, mul_pow, ← Real.rpow_natCast (rho m ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hρ.le]
    have e : rho m * ((55.2 : ℝ) ^ 2 * rho m ^ (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ))) = 55.2 ^ 2 := by
      have : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]; field_simp
    rw [e]; norm_num

/-- The tower ratios `ρ` against `ψ₀`, the recursion for `Aflat`, the `ρ` floor and the fan sum
bound, from the gap
  law, the fan schedule, the schedule bridge and the positivity of `Aflat`. -/
theorem fan_rho_psi_of (T : TowerData κ Pr) (hgl : Schedule.GapLaw T.frakA T.rho) (hF : FanSched T)
    (hbridge : ∀ n : ℕ, ∃ ρ : ℝ, Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ ρ ∧
      ρ ≤ Real.exp (0.123 * (1 / 6)) ∧
      T.psi0 (n + 1) = Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) / ρ ^ 2 ∧
      T.varpiS n = ρ * Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ∧
      T.varpiS n = ρ ^ 3 * (T.sigmaFlat n * T.psi0 (n + 1)))
    (hApos : ∀ n, 0 < T.Aflat n) :
    (∃ c : ℝ, 0 < c ∧ ∀ m, 1 ≤ m → c ≤ T.rho m * T.psi0 (m + 1) ^ 2) ∧
    (∀ m, 1 ≤ m → T.Aflat m = T.rho m * T.Aflat (m - 1)) ∧
    (∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.rho m) ∧
    (∃ C : ℝ, ∀ l k i, l ≤ k → ∑ l' ∈ Finset.Ico l k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤
      C * (T.psi0 (l + 1) * T.Ufan l k (i + 1))) := by
  have hpos := hF.pos
  obtain ⟨hc₁, -, hc₂, -⟩ := fan_sched_aux_consts
  have hc₁hi : Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  refine ⟨⟨1 / 160, by norm_num, fun m hm ↦ ?_⟩, fun m _ ↦ ?_, fun m hm ↦ hgl.rho_floor m hm, ?_⟩
  · obtain ⟨ρ, hρ1, hρ2, hψ, -, -⟩ := hbridge m
    have hρpos : 0 < ρ := hc₁.trans_le hρ1
    have hρ4 : ρ ^ 2 ≤ 4 := by nlinarith
    have hs := fan_rho_psi_aux_sched T.frakA T.rho hgl m hm
    rw [hψ, div_pow]
    have h16 : (ρ ^ 2) ^ 2 ≤ 16 := by nlinarith
    have hρ20 : 0 < (ρ ^ 2) ^ 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hρ20]
    nlinarith
  · have hA := hApos (m - 1)
    unfold TowerData.rho; rw [div_mul_cancel₀ _ hA.ne']
  · obtain ⟨q, hq0, hq1, hq⟩ := hF.varpi_ladder
    have hq' : 0 < 1 - q := by linarith
    have hgeo : ∀ m, ∑ l' ∈ Finset.range (m + 1), T.varpiS l' ≤ T.varpiS m / (1 - q) := by
      intro m
      have key := fan_currency_aux_revgeom T.varpiS q hq0.le (fun n ↦ (hpos n).2.le) hq
          (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at key
      rw [le_div_iff₀ hq']; linarith
    refine ⟨1 / (1 - q), fun l k i _ ↦ ?_⟩
    have hf : ∀ l' m, 0 ≤ T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) :=
      fun l' m ↦ mul_nonneg (hpos l').2.le (mul_pos (hpos m).1 (pow_pos (hpos m).2 i)).le
    have hterm : ∀ l' ∈ Finset.Ico l k, T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) =
        ∑ m ∈ Finset.Icc l k, if l' ≤
          m then T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) else 0 := by
      intro l' hl'
      obtain ⟨hll', -⟩ := Finset.mem_Ico.1 hl'
      unfold TowerData.Ufan
      rw [mul_div_cancel₀ _ (hpos l').1.ne', Finset.mul_sum]
      have hfil : (Finset.Icc l k).filter (fun m ↦ l' ≤ m) = Finset.Icc l' k := by grind
      rw [← Finset.sum_filter, hfil]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.Icc l k,
        ∑ l' ∈ Finset.Ico l k, (if l' ≤
          m then T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) else 0) ≤
          T.psi0 (m + 1) * T.varpiS m ^ (i + 1) / (1 - q) := by
      intro m _
      calc ∑ l' ∈ Finset.Ico l k, (if l' ≤
          m then T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) else 0)
          ≤ ∑ l' ∈ Finset.range (m + 1), T.varpiS l' * (T.psi0 (m + 1) * T.varpiS m ^ i) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l' _ _ ↦ hf l' m)
            intro l' hl'
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hl' ⊢; omega
        _ = (∑ l' ∈ Finset.range (m + 1), T.varpiS l') * (T.psi0 (m + 1) * T.varpiS m ^ i) := by
            rw [Finset.sum_mul]
        _ ≤ T.varpiS m / (1 - q) * (T.psi0 (m + 1) * T.varpiS m ^ i) :=
            mul_le_mul_of_nonneg_right (hgeo m) (mul_pos (hpos m).1 (pow_pos (hpos m).2 i)).le
        _ = T.psi0 (m + 1) * T.varpiS m ^ (i + 1) / (1 - q) := by rw [pow_succ]; ring
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.sum_div]
    unfold TowerData.Ufan
    rw [mul_div_cancel₀ _ (hpos l).1.ne', one_div, ← div_eq_inv_mul]

/-- The ratio and tilt facts for the fan: `rho m psi0 (m + 1)^2` is bounded below, the flat values
multiply by `rho`, the ratios are at least `1e10`, and the older weighted sums are dominated by the
next fan sum. -/
theorem fan_rho_psi (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    (∃ c : ℝ, 0 < c ∧ ∀ m, 1 ≤ m → c ≤ T.rho m * T.psi0 (m + 1) ^ 2) ∧
    (∀ m, 1 ≤ m → T.Aflat m = T.rho m * T.Aflat (m - 1)) ∧
    (∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.rho m) ∧
    (∃ C : ℝ, ∀ l k i, l ≤ k → ∑ l' ∈ Finset.Ico l k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤
      C * (T.psi0 (l + 1) * T.Ufan l k (i + 1))) :=
  fan_rho_psi_of T (Tstar_le_gap_aux NStar T hT.toCore) (fan_sched NStar T hT.toCore)
    (fan_sched_aux_bridge NStar T hT.toCore)
    (staircase_facts_Apos_aux NStar T hT.toCore)

/-- `sin τ = -v_0 / ‖v‖` for the tilt `τ` of `v`. -/
theorem fan_ident_aux_sin (v : R2) :
    Real.sin (Complex.arg ((⟨v 0, v 1⟩ : ℂ) * (starRingEnd ℂ) Complex.I)) = -(v 0) / ‖v‖ := by
  obtain ⟨-, him, hn⟩ := Tower.lever_tilt_eq_excursion_aux_geom v
  rw [Complex.sin_arg, him, hn]

/-- The ODE weighted bound of `fan_kit_aux_ode` one order higher. -/
theorem fan_kit_aux_ode1 {K H Q : ℝ} {W : ℕ → ℝ} {q h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W)
    (hqC : ContDiffOn ℝ ∞ q (Icc a b)) (hhC : ContDiffOn ℝ ∞ h (Icc a b))
    (hq : ∀ x ∈ Icc a b, HasDerivWithinAt q (h x * q x) (Icc a b) x) (hH : 0 ≤ H)
    (h0 : ∀ x ∈ Icc a b, |q x| ≤ Q * W 0) :
    ∀ n, Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n h (Icc a b) →
    Kit.Weight.Bdd (Q * (2 ^ n * K * H + 1) ^ (n + 1)) W (n + 1) q (Icc a b) := by
  have hK := hW.K_pos
  have hQ : 0 ≤ Q := by
    have := (abs_nonneg _).trans (h0 a ⟨le_rfl, hab.le⟩)
    exact nonneg_of_mul_nonneg_left this (hW.pos 0)
  intro n
  induction n with
  | zero =>
    intro hh
    have hp : Kit.Weight.Bdd (Q * (2 ^ 0 * K * H + 1) ^ (0 + 1)) (fun m ↦ W (m + 1)) 0
        (fun x ↦ h x * q x) (Icc a b) := by
      intro m hm x hx
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [iteratedDerivWithin_zero, pow_zero, one_mul, zero_add, pow_one]
      have h1 := hh 0 le_rfl x hx
      have h2 := h0 x hx
      simp only [iteratedDerivWithin_zero, zero_add] at h1
      rw [abs_mul]
      calc |h x| * |q x| ≤ (H * W 1) * (Q * W 0) := mul_le_mul h1 h2 (abs_nonneg _)
            (mul_nonneg hH (hW.pos 1).le)
        _ = Q * H * (W 0 * W 1) := by ring
        _ ≤ Q * H * (K * W (0 + 1)) := mul_le_mul_of_nonneg_left (hW.mul_le 0 1) (mul_nonneg hQ hH)
        _ ≤ Q * (K * H + 1) * W (0 + 1) := by nlinarith [mul_nonneg hQ (hW.pos (0 + 1)).le]
    have h0' : ∀ x ∈ Icc a b, |q x| ≤ Q * (2 ^ 0 * K * H + 1) ^ (0 + 1) * W 0 := fun x hx ↦
      (h0 x hx).trans (by
        simp only [pow_zero, one_mul, zero_add, pow_one]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hQ hK.le) hH) (hW.pos 0).le])
    exact Kit.Weight.Bdd.of_deriv hab hq hp h0'
  | succ n ih =>
    intro hh
    have hh' : Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n h (Icc a b) :=
      fun m hm x hx ↦ hh m (by omega) x hx
    have hqn := ih hh'
    have hprod := Kit.Weight.Bdd.mul_shift hab hW (hqC.of_le (by norm_cast; exact le_top))
        (hhC.of_le (by norm_cast; exact le_top)) hqn hh
    set Qn : ℝ := Q * (2 ^ n * K * H + 1) ^ (n + 1) with hQn
    have hle1 : 2 ^ (n + 1) * K * Qn * H ≤ Q * (2 ^ (n + 1) * K * H + 1) ^ (n + 1 + 1) := by
      have h1 : (2 ^ n * K * H + 1) ^ (n + 1) ≤ (2 ^ (n + 1) * K * H + 1) ^ (n + 1) := by
        apply pow_le_pow_left₀ (by positivity)
        rw [pow_succ]
        nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos n).le hK.le) hH]
      calc 2 ^ (n + 1) * K * Qn * H =
            Q * (2 ^ n * K * H + 1) ^ (n + 1) * (2 ^ (n + 1) * K * H) := by rw [hQn]; ring
        _ ≤ Q * (2 ^ (n + 1) * K * H + 1) ^ (n + 1) * (2 ^ (n + 1) * K * H + 1) := by
            have h4 : (0 : ℝ) ≤ 2 ^ (n + 1) * K * H :=
              mul_nonneg (mul_nonneg (pow_pos two_pos (n + 1)).le hK.le) hH
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hQ) (by linarith) h4 (by positivity)
        _ = Q * (2 ^ (n + 1) * K * H + 1) ^ (n + 1 + 1) := by ring
    have hle0 : Q ≤ Q * (2 ^ (n + 1) * K * H + 1) ^ (n + 1 + 1) := by
      have h4 : (0 : ℝ) ≤ 2 ^ (n + 1) * K * H :=
        mul_nonneg (mul_nonneg (pow_pos two_pos (n + 1)).le hK.le) hH
      have : (1 : ℝ) ≤ (2 ^ (n + 1) * K * H + 1) ^ (n + 1 + 1) := one_le_pow₀ (by linarith)
      exact le_mul_of_one_le_right hQ this
    have hp : Kit.Weight.Bdd (Q * (2 ^ (n + 1) * K * H + 1) ^ (n + 1 + 1)) (fun m ↦ W (m + 1))
        (n + 1) (fun x ↦ h x * q x)
        (Icc a b) := by
      intro m hm x hx
      have := hprod m hm x hx
      have hfun : (fun x ↦ h x * q x) = (fun x ↦ q x * h x) := by funext y; ring
      rw [hfun]
      exact this.trans (mul_le_mul_of_nonneg_right hle1 (hW.pos _).le)
    exact Kit.Weight.Bdd.of_deriv hab hq hp (fun x hx ↦
        (h0 x hx).trans (mul_le_mul_of_nonneg_right hle0 (hW.pos 0).le))

/-- Weighted bounds pass to finite sums. -/
theorem fan_kit_aux_sum_gen {n : ℕ} {a b : ℝ} (hab : a < b) (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (F : ℕ → ℝ) (W : ℕ → ℕ → ℝ)
    (hC : ∀ j ∈ s, ContDiffOn ℝ ∞ (f j) (Icc a b))
    (hB : ∀ j ∈ s, Kit.Weight.Bdd (F j) (W j) n (f j) (Icc a b)) :
    ∀ m ≤ n, ∀ x ∈ Icc a b, |iteratedDerivWithin m (fun x ↦ ∑ j ∈ s, f j x) (Icc a b) x| ≤ ∑ j ∈ s,
      F j * W j m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m _ x _
    simp only [Finset.sum_empty]
    have : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) x = 0 := by norm_num
    rw [this, abs_zero]
  | insert j s hj ih =>
    intro m hm x hx
    have hC' : ∀ j' ∈ s, ContDiffOn ℝ ∞ (f j') (Icc a b) :=
      fun j' hj' ↦ hC j' (Finset.mem_insert_of_mem hj')
    have hB' : ∀ j' ∈ s, Kit.Weight.Bdd (F j') (W j') n (f j') (Icc a b) :=
      fun j' hj' ↦ hB j' (Finset.mem_insert_of_mem hj')
    have h1 := ih hC' hB' m hm x hx
    have hsumC : ContDiffOn ℝ ∞ (fun x ↦ ∑ j' ∈ s, f j' x) (Icc a b) :=
      ContDiffOn.sum fun j' hj' ↦ hC' j' hj'
    have hU := uniqueDiffOn_Icc hab
    simp only [Finset.sum_insert hj]
    have hfj := hC j (Finset.mem_insert_self j s)
    rw [iteratedDerivWithin_fun_add hx hU
        ((hfj.contDiffWithinAt hx).of_le (by norm_cast; exact le_top))
      ((hsumC.contDiffWithinAt hx).of_le (by norm_cast; exact le_top))]
    exact (abs_add_le _ _).trans (add_le_add (hB j (Finset.mem_insert_self j s) m hm x hx) h1)

/-- Weighted bounds pass to finite sums with the summed constant. -/
theorem fan_kit_aux_sum {W : ℕ → ℝ} {n : ℕ} {a b : ℝ} (hab : a < b) (s : Finset ℕ)
    (f : ℕ → ℝ → ℝ) (F : ℕ → ℝ)
    (hC : ∀ j ∈ s, ContDiffOn ℝ ∞ (f j) (Icc a b))
    (hB : ∀ j ∈ s, Kit.Weight.Bdd (F j) W n (f j) (Icc a b)) :
    Kit.Weight.Bdd (∑ j ∈ s, F j) W n (fun x ↦ ∑ j ∈ s, f j x) (Icc a b) := fun m hm x hx ↦
  (fan_kit_aux_sum_gen hab s f F (fun _ ↦ W) hC hB m hm x hx).trans_eq (Finset.sum_mul _ _ _).symm

/-- The bounds on `EregS7 - 4 * Cg` used for the background time data, at exponents
`βm ≤ βl ≤ 1 / 80` whose
  halving chains are nested. -/
theorem eregS7_layer_bounds (Cg : ℝ → ℝ) (n : ℕ) {βl βm : ℝ} (hβm0 : 0 < βm) (hml : βm ≤ βl)
    (hβl1 : βl ≤ 1 / 80)
    (hsub : Layer.halvingChain βl ⊆ Layer.halvingChain βm) (hk : Layer.kmaxβ βl ≤ Layer.kmaxβ βm)
    (hmemm : βm ∈ Layer.halvingChain βm) :
    1 ≤ RchiAt Pr ∧
    RchiAt Pr + 13 ≤ EregS7 Pr Cg n βl - 4 * Cg βl ∧
    EregS7 Pr Cg n βl - 4 * Cg βl ≤ EregS7 Pr Cg n βm - 4 * Cg βm ∧
    (∀ j, j < n + Layer.kmaxβ βm + 2 → 2 * CBAt Pr j ≤ EregS7 Pr Cg n βm - 4 * Cg βm) ∧
    (∑ k ∈ Finset.range (n + Layer.kmaxβ βm + 3), CHAt Pr k) ≤ EregS7 Pr Cg n βm - 4 * Cg βm ∧
    (∀ j, j < n + 3 → 2 * (CxAt Cg βm j + CbKinAt Cg βm j) ≤
      EregS7 Pr Cg n βm - 4 * Cg βm) := by
  have hβl0 : 0 < βl := hβm0.trans_le hml
  have hR1 : 1 ≤ RchiAt Pr := le_max_left _ _
  have hCf0 : ∀ β' j, 0 ≤ Layer.CfAt Pr Cg β' j := fun β' j ↦ by
    unfold Layer.CfAt; exact (Classical.choose_spec (Layer.nthrRates_spec Pr β' (Cg β'))).1 j
  have hCB1 : ∀ j, 1 ≤ CBAt Pr j := fun j ↦ by
    unfold CBAt; exact (Classical.choose_spec (base_time_rows Pr)).1 j
  have hCH0 : ∀ k, 0 ≤ CHAt Pr k := fun k ↦ by
    unfold CHAt; exact Finset.sum_nonneg fun c _ ↦ ENNReal.toReal_nonneg
  have hCx : ∀ β' i, 1 ≤ CxAt Cg β' i ∧ 1 ≤ CbKinAt Cg β' i := fun β' i ↦ by
    unfold CxAt CbKinAt; exact (Classical.choose_spec
        (Classical.choose_spec (Layer.nthrRates_kin β' (Cg β')))).1 i
  have hCx0 : ∀ β' i, 0 ≤ 2 * (CxAt Cg β' i + CbKinAt Cg β' i) := fun β' i ↦ by grind
  have e : ∀ β, EregS7 Pr Cg n β - 4 * Cg β = 8 / β + 8 + ((n : ℝ) + (Layer.kmaxβ β : ℝ) + 3) ^ 2 +
      (∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2),
        Layer.CfAt Pr Cg β' i) +
      (∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2), 2 * CBAt Pr i) +
      (∑ i ∈ Finset.range (n + Layer.kmaxβ β + 3), CHAt Pr i) + RchiAt Pr +
      (∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 3),
        2 * (CxAt Cg β' i + CbKinAt Cg β' i)) := by
    intro β; unfold EregS7 Layer.Ereg; ring
  have hS1 : ∀ β, 0 ≤ ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2),
      Layer.CfAt Pr Cg β' i :=
    fun β ↦ Finset.sum_nonneg fun β' _ ↦ Finset.sum_nonneg fun i _ ↦ hCf0 β' i
  have hS2 : ∀ β, 0 ≤ ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2), 2 * CBAt Pr i :=
    fun β ↦ Finset.sum_nonneg fun i _ ↦ by linarith [hCB1 i]
  have hS3 : ∀ β, 0 ≤ ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 3), CHAt Pr i :=
    fun β ↦ Finset.sum_nonneg fun i _ ↦ hCH0 i
  have hS4 : ∀ β, 0 ≤ ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 3),
      2 * (CxAt Cg β' i + CbKinAt Cg β' i) :=
    fun β ↦ Finset.sum_nonneg fun β' _ ↦ Finset.sum_nonneg fun i _ ↦ hCx0 β' i
  refine ⟨hR1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    have h8 : (640 : ℝ) ≤ 8 / βl := by rw [le_div_iff₀ hβl0]; nlinarith
    nlinarith [hS1 βl, hS2 βl, hS3 βl, hS4 βl,
      sq_nonneg ((n : ℝ) + (Layer.kmaxβ βl : ℝ) + 3)]
  · rw [e, e]
    have h8 : 8 / βl ≤ 8 / βm := div_le_div_of_nonneg_left (by norm_num) hβm0 hml
    have hk' : ((Layer.kmaxβ βl : ℕ) : ℝ) ≤ (Layer.kmaxβ βm : ℕ) := by exact_mod_cast hk
    have hsq : ((n : ℝ) + (Layer.kmaxβ βl : ℝ) + 3) ^ 2 ≤
        ((n : ℝ) + (Layer.kmaxβ βm : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hr2 : Finset.range (n + Layer.kmaxβ βl + 2) ⊆ Finset.range (n + Layer.kmaxβ βm + 2) :=
      Finset.range_subset_range.2 (by omega)
    have hr3 : Finset.range (n + Layer.kmaxβ βl + 3) ⊆ Finset.range (n + Layer.kmaxβ βm + 3) :=
      Finset.range_subset_range.2 (by omega)
    have hA : ∑ β' ∈ Layer.halvingChain βl, ∑ i ∈ Finset.range (n + Layer.kmaxβ βl + 2),
        Layer.CfAt Pr Cg β' i ≤
        ∑ β' ∈ Layer.halvingChain βm, ∑ i ∈ Finset.range (n + Layer.kmaxβ βm + 2),
          Layer.CfAt Pr Cg β' i := by
      calc ∑ β' ∈ Layer.halvingChain βl, ∑ i ∈ Finset.range (n + Layer.kmaxβ βl + 2),
            Layer.CfAt Pr Cg β' i
          ≤ ∑ β' ∈ Layer.halvingChain βl, ∑ i ∈ Finset.range (n + Layer.kmaxβ βm + 2),
            Layer.CfAt Pr Cg β' i :=
            Finset.sum_le_sum fun β' _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg hr2 fun i _ _ ↦ hCf0 β' i
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun β' _ _ ↦
            Finset.sum_nonneg fun i _ ↦ hCf0 β' i
    have hB : ∑ i ∈ Finset.range (n + Layer.kmaxβ βl + 2), 2 * CBAt Pr i ≤
        ∑ i ∈ Finset.range (n + Layer.kmaxβ βm + 2), 2 * CBAt Pr i :=
      Finset.sum_le_sum_of_subset_of_nonneg hr2 fun i _ _ ↦ by linarith [hCB1 i]
    have hC : ∑ i ∈ Finset.range (n + Layer.kmaxβ βl + 3), CHAt Pr i ≤
        ∑ i ∈ Finset.range (n + Layer.kmaxβ βm + 3), CHAt Pr i :=
      Finset.sum_le_sum_of_subset_of_nonneg hr3 fun i _ _ ↦ hCH0 i
    have hD : ∑ β' ∈ Layer.halvingChain βl, ∑ i ∈ Finset.range (n + 3),
        2 * (CxAt Cg β' i + CbKinAt Cg β' i) ≤
        ∑ β' ∈ Layer.halvingChain βm, ∑ i ∈ Finset.range (n + 3),
          2 * (CxAt Cg β' i + CbKinAt Cg β' i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β' _ _ ↦ Finset.sum_nonneg fun i _ ↦ hCx0 β' i
    linarith
  · intro j hj
    rw [e]
    have hsingle : 2 * CBAt Pr j ≤ ∑ i ∈ Finset.range (n + Layer.kmaxβ βm + 2), 2 * CBAt Pr i :=
      Finset.single_le_sum (f := fun i ↦ 2 * CBAt Pr i) (fun i _ ↦ by linarith [hCB1 i])
        (Finset.mem_range.2 hj)
    have h8 : 0 ≤ 8 / βm := by positivity
    nlinarith [hS1 βm, hS3 βm, hS4 βm, sq_nonneg ((n : ℝ) + (Layer.kmaxβ βm : ℝ) + 3)]
  · rw [e]
    have h8 : 0 ≤ 8 / βm := by positivity
    nlinarith [hS1 βm, hS2 βm, hS4 βm, sq_nonneg ((n : ℝ) + (Layer.kmaxβ βm : ℝ) + 3)]
  · intro j hj
    rw [e]
    have hin : 2 * (CxAt Cg βm j + CbKinAt Cg βm j) ≤
        ∑ i ∈ Finset.range (n + 3), 2 * (CxAt Cg βm i + CbKinAt Cg βm i) :=
      Finset.single_le_sum (f := fun i ↦ 2 * (CxAt Cg βm i + CbKinAt Cg βm i))
        (fun i _ ↦ hCx0 _ i) (Finset.mem_range.2 hj)
    have hout : ∑ i ∈ Finset.range (n + 3), 2 * (CxAt Cg βm i + CbKinAt Cg βm i) ≤
        ∑ β' ∈ Layer.halvingChain βm, ∑ i ∈ Finset.range (n + 3),
          2 * (CxAt Cg β' i + CbKinAt Cg β' i) :=
      Finset.single_le_sum (f := fun β' ↦ ∑ i ∈ Finset.range (n + 3),
        2 * (CxAt Cg β' i + CbKinAt Cg β' i))
        (fun β' _ ↦ Finset.sum_nonneg fun i _ ↦ hCx0 β' i) hmemm
    have h8 : 0 ≤ 8 / βm := by positivity
    nlinarith [hS1 βm, hS2 βm, hS3 βm, sq_nonneg ((n : ℝ) + (Layer.kmaxβ βm : ℝ) + 3)]

end SolutionConstruction
end BoussinesqBlowup
