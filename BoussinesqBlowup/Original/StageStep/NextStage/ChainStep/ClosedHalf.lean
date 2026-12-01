/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Angles
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.PropagatorBound
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.DriveWindow
import BoussinesqBlowup.Original.StageStep.NextStage.LeverBudget
import CAS.CEGA

/-!
# The carried facts and the closed half of the bootstrap step

Defines the weak list of facts `StageCarried` that the bootstrap carries along a run: the stage
conditions, `|ψ'| ≤ 1`, the propagator bounds `StageH1`, the Jacobian and wave vector bounds
`StageH2`, the amplitude bounds `StageAmp` and the length bounds `StageLen`. If the stage
conditions hold at `t k` and on `[t k, ts)`, they hold at `ts` by continuity (`chain_closed`).
Toward the open half, the clocks of the landed layers do not decrease just after `ts`
(`chain_open_aux_monotone`), and propagator bounds glue across `ts` (`chain_open_aux_square`,
`chain_open_aux_corner`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The carried propagator bounds at time `s`: each built layer keeps `H1m` with constant `1.1 C`.
-/
@[expose]
def StageH1 {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k → ∀ C : ℝ, 0 < C → 2 * C ≤ (T.P m).gauge (Cg (T.P m).β) → T.H1m m C (T.t m) →
    T.H1m m (1.05 * C) (T.t k) → T'.H1m m (1.1 * C) s

/-- The carried Jacobian and wave vector bounds `H2m` of the built layers at time `s`. -/
@[expose] def StageH2 {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k → T'.H2m m s

/-- The carried amplitude bounds: the built layers keep their temperature amplitudes within
`e^(±2e-8)` of their parked values on `[t k, s]`. -/
@[expose] def StageAmp {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.t k) s,
    Real.exp (-2e-8) ≤ T'.Theta m u / T'.Theta m (T'.t m) ∧
    T'.Theta m u / T'.Theta m (T'.t m) ≤ Real.exp 2e-8

/-- The carried length bounds: the free part lasts at most `1.09 / sigmaFlat (k - 1)`, and the
parent's gradient at the manoeuvre start is at most `e^0.0064 Aflat k`. -/
@[expose] def StageLen {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (s : ℝ) : Prop :=
  (min s (T'.manStart (k + 1)) - T.t k ≤ 1.09 / T.sigmaFlat (k - 1)) ∧
  (T'.manStart (k + 1) ≤ s → T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.0064 * T.Aflat k)

/-- The weak list the bootstrap carries at time `s`: the stage conditions, `|ψ'| ≤ 1`, the
propagator, Jacobian and amplitude bounds, and the length bounds. -/
@[expose] def StageCarried {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T T' : TowerData κ Pr) (k : ℕ)
    (s : ℝ) : Prop :=
  StageCond T T' k s ∧ |deriv T'.ψ s| ≤ 1 ∧ StageH1 Cg T T' k s ∧ StageH2 T' k s ∧
    StageAmp T T' k s ∧ StageLen T T' k s

/-- An upper bound on `[a, ts)` passes to `ts` for a function continuous within `[a, ts]` at `ts`.
-/
theorem chain_closed_aux_le_of_Ico {f : ℝ → ℝ} {a ts c : ℝ} (hlt : a < ts)
    (hf : ContinuousWithinAt f (Icc a ts) ts) (h : ∀ u ∈ Ico a ts, f u ≤ c) : f ts ≤ c := by
  have : (𝓝[Ico a ts] ts).NeBot := right_nhdsWithin_Ico_neBot hlt
  have ht : Tendsto f (𝓝[Ico a ts] ts) (𝓝 (f ts)) := (hf.mono Ico_subset_Icc_self).tendsto
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall h)

/-- A lower bound on `[a, ts)` passes to `ts` by continuity. -/
theorem chain_closed_aux_ge_of_Ico {f : ℝ → ℝ} {a ts c : ℝ} (hlt : a < ts)
    (hf : ContinuousWithinAt f (Icc a ts) ts) (h : ∀ u ∈ Ico a ts, c ≤ f u) : c ≤ f ts := by
  have : (𝓝[Ico a ts] ts).NeBot := right_nhdsWithin_Ico_neBot hlt
  have ht : Tendsto f (𝓝[Ico a ts] ts) (𝓝 (f ts)) := (hf.mono Ico_subset_Icc_self).tendsto
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

/-- An inequality between two functions on `[a, ts)` passes to `ts` by continuity. -/
theorem chain_closed_aux_le_of_Ico₂ {f g : ℝ → ℝ} {a ts : ℝ} (hlt : a < ts)
    (hf : ContinuousWithinAt f (Icc a ts) ts) (hg : ContinuousWithinAt g (Icc a ts) ts)
    (h : ∀ u ∈ Ico a ts, f u ≤ g u) : f ts ≤ g ts := by
  have : (𝓝[Ico a ts] ts).NeBot := right_nhdsWithin_Ico_neBot hlt
  exact le_of_tendsto_of_tendsto (hf.mono Ico_subset_Icc_self).tendsto
      (hg.mono Ico_subset_Icc_self).tendsto
    (eventually_nhdsWithin_of_forall h)

/-- Membership in a closed interval on `[a, ts)` passes to `ts` by continuity. -/
theorem chain_closed_aux_mem_Icc_of_Ico {f : ℝ → ℝ} {a ts lo hi : ℝ} (hlt : a < ts)
    (hf : ContinuousWithinAt f (Icc a ts) ts) (h : ∀ u ∈ Ico a ts, f u ∈ Icc lo hi) :
      f ts ∈ Icc lo hi :=
  ⟨chain_closed_aux_ge_of_Ico hlt hf fun u hu ↦
    (h u hu).1, chain_closed_aux_le_of_Ico hlt hf fun u hu ↦ (h u hu).2⟩

/-- Facts on `[lo, s']` for every `s' < ts` give the fact on `[lo, ts)`. -/
theorem chain_closed_aux_of_weak {Q : ℝ → Prop} {lo tk ts : ℝ} (hlt : tk < ts)
    (h : ∀ s' ∈ Ico tk ts, ∀ u ∈ Icc lo s', Q u) : ∀ u ∈ Ico lo ts, Q u := by
  intro u hu
  by_cases hut : u ≤ tk
  · exact h tk ⟨le_rfl, hlt⟩ u ⟨hu.1, hut⟩
  · push Not at hut
    exact h u ⟨hut.le, hu.2⟩ u ⟨hu.1, le_rfl⟩

/-- A fact on `[lo, ts)` and at `ts` holds on `[lo, ts]`. -/
theorem chain_closed_aux_Icc_of_Ico {Q : ℝ → Prop} {lo ts : ℝ}
    (h : ∀ u ∈ Ico lo ts, Q u) (hts : Q ts) :
    ∀ u ∈ Icc lo ts, Q u := by grind

/-- Continuity on `[lo, hi]` gives continuity within `[a, ts]` at `ts`. -/
theorem chain_closed_aux_cwa {f : ℝ → ℝ} {lo hi a ts : ℝ}
    (hf : ContinuousOn f (Icc lo hi)) (hlo : lo ≤ a)
    (hts : ts ∈ Icc lo hi) : ContinuousWithinAt f (Icc a ts) ts :=
  (hf ts hts).mono (Icc_subset_Icc hlo hts.2)

/-- If the arguments of a nonvanishing continuous complex path stay in `[lo, hi]` with
`|lo|, |hi| < π` on `[a, ts)`, the path is in the slit plane at `ts`, its argument is continuous
there and lies in `[lo, hi]`. -/
theorem chain_closed_aux_arg {w : ℝ → ℂ} {a ts lo hi : ℝ} (hlt : a < ts)
    (hw : ContinuousWithinAt w (Icc a ts) ts) (hne : ∀ u ∈ Icc a ts, w u ≠ 0)
    (hlo : |lo| < Real.pi) (hhi : |hi| < Real.pi)
    (h : ∀ u ∈ Ico a ts, Complex.arg (w u) ∈ Icc lo hi) :
    w ts ∈ Complex.slitPlane ∧ ContinuousWithinAt (fun u ↦ Complex.arg (w u)) (Icc a ts) ts ∧
      Complex.arg (w ts) ∈ Icc lo hi := by
  set M : ℝ := max |lo| |hi|
  have hMpi : M < Real.pi := max_lt hlo hhi
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hcos : ∀ u ∈ Ico a ts, Real.cos M ≤ (w u).re / ‖w u‖ := by
    intro u hu
    have hz := hne u (Ico_subset_Icc_self hu)
    rw [← Complex.cos_arg hz, ← Real.cos_abs (Complex.arg (w u))]
    have hb : |Complex.arg (w u)| ≤ M := by grind
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hMpi.le hb
  have hq : ContinuousWithinAt (fun u ↦ (w u).re / ‖w u‖) (Icc a ts) ts :=
    ((Complex.continuous_re.continuousAt).comp_continuousWithinAt hw).div
      (continuous_norm.continuousAt.comp_continuousWithinAt hw)
        (norm_ne_zero_iff.2 (hne ts ⟨hlt.le, le_rfl⟩))
  have hge : Real.cos M ≤ (w ts).re / ‖w ts‖ :=
    chain_closed_aux_ge_of_Ico (f := fun u ↦ (w u).re / ‖w u‖) hlt hq hcos
  have hslit : w ts ∈ Complex.slitPlane := by
    by_contra hns
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hns
    have hz := hne ts ⟨hlt.le, le_rfl⟩
    have hre : (w ts).re < 0 := by
      rcases lt_or_eq_of_le hns.1 with h' | h'
      · exact h'
      · exact absurd (Complex.ext h' hns.2) hz
    have hpi : Complex.arg (w ts) = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hre, hns.2⟩
    have hval : (w ts).re / ‖w ts‖ = -1 := by rw [← Complex.cos_arg hz, hpi, Real.cos_pi]
    have hcM : -1 < Real.cos M := by
      rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hM0 le_rfl hMpi
    linarith
  have hcont : ContinuousWithinAt (fun u ↦ Complex.arg (w u)) (Icc a ts) ts :=
    (Complex.continuousAt_arg hslit).comp_continuousWithinAt hw
  exact ⟨hslit, hcont, chain_closed_aux_mem_Icc_of_Ico (f := fun u ↦ Complex.arg (w u)) hlt hcont h⟩

/-- A continuous amplitude propagator makes the growth, `whatD`, amplitudes and clock of a layer
continuous. -/
theorem chain_closed_aux_red_cont {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (m : ℕ)
    (hm : m ≠ 0) {t₁ : ℝ}
    (htIn : T.tIn m ≤ t₁)
    (hR : ContinuousOn (fun p : ℝ × ℝ ↦ T.Rhat m p.1 p.2) (Icc (T.tIn m) t₁ ×ˢ Icc (T.tIn m) t₁)) :
    ContinuousOn (T.growth m) (Icc (T.tIn m) t₁) ∧ ContinuousOn (T.whatD m) (Icc (T.tIn m) t₁) ∧
    ContinuousOn (T.Theta m) (Icc (T.tIn m) t₁) ∧ ContinuousOn (T.Omega m) (Icc (T.tIn m) t₁) ∧
    ContinuousOn (T.clock m) (Icc (T.tIn m) t₁) := by
  have hs : ContinuousOn (fun t ↦ T.Rhat m t (T.tIn m)) (Icc (T.tIn m) t₁) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ (t, T.tIn m)) (Icc (T.tIn m) t₁) :=
      continuousOn_id.prodMk continuousOn_const
    exact hR.comp hmap fun t ht ↦ ⟨ht, ⟨le_rfl, htIn⟩⟩
  have hv : ContinuousOn (fun t ↦ T.Rhat m t (T.tIn m) (e 0)) (Icc (T.tIn m) t₁) :=
    (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous.comp_continuousOn hs
  have hg : ContinuousOn (T.growth m) (Icc (T.tIn m) t₁) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp_continuousOn hv
  have hw : ContinuousOn (T.whatD m) (Icc (T.tIn m) t₁) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp_continuousOn hv
  have hramp : Continuous (T.ramp m) := by
    change Continuous fun t' ↦ Pr.wb (T.N (m - 1) * (t' - T.tIn m))
    exact Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hΘ : ContinuousOn (T.Theta m) (Icc (T.tIn m) t₁) := by
    have hfun : T.Theta m = fun t' ↦
        TowerData.sgnAmp * (T.ramp m t' * (T.P m).thetaSeed * T.growth m t') := by
      funext t'; simp [TowerData.Theta, hm]
    rw [hfun]
    exact continuousOn_const.mul (((hramp.continuousOn).mul continuousOn_const).mul hg)
  have hΩ : ContinuousOn (T.Omega m) (Icc (T.tIn m) t₁) := by
    have hfun : T.Omega m = fun t' ↦
        TowerData.sgnAmp * (T.nu m * (T.ramp m t' * (T.P m).thetaSeed * T.whatD m t')) := by
      funext t'; simp [TowerData.Omega, hm]
    rw [hfun]
    exact continuousOn_const.mul
        (continuousOn_const.mul (((hramp.continuousOn).mul continuousOn_const).mul hw))
  refine ⟨hg, hw, hΘ, hΩ, ?_⟩
  have hfun : T.clock m = fun t' ↦ T.Omega m t' / T.sigmaS2 m := rfl
  rw [hfun]
  exact hΩ.div_const _

/-- The wave vectors of a layer with a matching recipe are continuous. -/
private theorem chain_closed_aux_xi_cont {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (m : ℕ)
    (hm : 1 ≤ m) (t₁ : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m t₁)) (hK : T.IsKinOn m t₁ R) :
    ContinuousOn (T.xiN m) (Icc (T.tIn m) t₁) ∧ ContinuousOn (T.xi m) (Icc (T.tIn m) t₁) ∧
    ContinuousOn (fun u ↦ ‖T.xi m u‖) (Icc (T.tIn m) t₁) ∧
    ContinuousOn (T.zc m) (Icc (T.tIn m) t₁) := by
  have hIcc : Icc (T.bg m t₁).tIn (T.bg m t₁).τ = Icc (T.tIn m) t₁ := rfl
  have hXt : ContinuousOn R.Xt (Icc (T.tIn m) t₁) := by
    intro t ht
    have h := R.phase.solves t (hIcc ▸ ht)
    rw [hIcc] at h
    exact h.continuousWithinAt
  have heq := TowerEstimates.TowerData.xiN_eq_recipe T m hm t₁ R hK
  have hlin : Continuous (Analysis.Poly.linVec : Analysis.Poly (T.P m).M → R2) := by
    apply LipschitzWith.continuous (K := 2)
    refine LipschitzWith.of_dist_le_mul fun G G' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact_mod_cast (Evolution.linVec_sub_le G G').1
  have hξ : ContinuousOn (T.xiN m) (Icc (T.tIn m) t₁) :=
    (hlin.comp_continuousOn hXt).congr fun t ht ↦ heq t ht
  have hxi : ContinuousOn (T.xi m) (Icc (T.tIn m) t₁) := by
    have hfun : T.xi m = fun u ↦ T.N m • T.xiN m u := rfl
    rw [hfun]; exact (continuousOn_const (c := T.N m)).smul hξ
  exact ⟨hξ, hxi, hxi.norm, TowerEstimates.TowerData.angle_continuity_aux_zc T m _ hξ⟩

/-- Slices of a jointly continuous family of linear maps are continuous in norm. -/
theorem chain_closed_aux_slices {F : ℝ → ℝ → (R2 →L[ℝ] R2)} {J : Set ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (J ×ˢ J))
    {v : ℝ} (hv : v ∈ J) :
    ContinuousOn (fun u ↦ ‖F u v‖) J ∧ ContinuousOn (fun u ↦ ‖F v u‖) J := by
  have h1 : ContinuousOn (fun u ↦ F u v) J :=
    hF.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hv⟩
  have h2 : ContinuousOn (fun u ↦ F v u) J :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hv, hu⟩
  exact ⟨h1.norm, h2.norm⟩

/-- With a continuous stirrer, the base readings are continuous and the base wave vector never
vanishes. -/
theorem chain_closed_aux_base_cont {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    {ts : ℝ} (hts : 0 ≤ ts)
    (hψ : ContinuousOn T.ψ (Icc 0 ts)) :
    ContinuousOn (T.xiN 0) (Icc 0 ts) ∧ ContinuousOn (fun u ↦ ‖T.xi 0 u‖) (Icc 0 ts) ∧
    ContinuousOn (T.Agrad 0) (Icc 0 ts) ∧ ContinuousOn (T.Omega 0) (Icc 0 ts) ∧
    ContinuousOn (T.clock 0) (Icc 0 ts) ∧ ContinuousOn (T.zc 0) (Icc 0 ts) ∧
    (∀ u, T.zc 0 u ≠ 0) := by
  have hfr : Continuous frameE2 := by
    change Continuous fun b ↦ (-(Real.sin b)) • e 0 + (Real.cos b) • e 1
    exact (Real.continuous_sin.neg.smul continuous_const).add
        (Real.continuous_cos.smul continuous_const)
  have hξfun : T.xiN 0 = fun u ↦ frameE2 (T.ψ u) := by funext u; simp [TowerData.xiN]
  have hξ : ContinuousOn (T.xiN 0) (Icc 0 ts) := by rw [hξfun]; exact hfr.comp_continuousOn hψ
  have hxi : ContinuousOn (T.xi 0) (Icc 0 ts) := by
    have hfun : T.xi 0 = fun u ↦ T.N 0 • T.xiN 0 u := rfl
    rw [hfun]; exact (continuousOn_const (c := T.N 0)).smul hξ
  have hΘ : ContinuousOn (T.Theta 0) (Icc 0 ts) := by
    have hfun : T.Theta 0 = fun _ ↦ T.base.Theta0 := by funext u; simp [TowerData.Theta]
    rw [hfun]; exact continuousOn_const
  have hA : ContinuousOn (T.Agrad 0) (Icc 0 ts) := by
    have hfun : T.Agrad 0 = fun u ↦ |T.Theta 0 u| * ‖T.xi 0 u‖ := rfl
    rw [hfun]; exact (continuous_abs.comp_continuousOn hΘ).mul hxi.norm
  have hΩ : ContinuousOn (T.Omega 0) (Icc 0 ts) := by
    have hfun : T.Omega 0 = fun t' ↦ κ * T.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T.ψ τ) := by rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T.ψ τ)) (uIcc 0 ts) volume := by
      rw [uIcc_of_le hts]
      exact (Real.continuous_sin.comp_continuousOn hψ).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le hts] at hprim
    exact continuousOn_const.mul hprim
  have hzc_ne : ∀ u, T.zc 0 u ≠ 0 := by
    intro u hz
    have h := congrArg Complex.normSq hz
    simp only [TowerData.zc, Complex.normSq_mk, map_zero] at h
    have hc : T.xiN 0 u 0 = -(Real.sin (T.ψ u)) ∧ T.xiN 0 u 1 = Real.cos (T.ψ u) := by
      rw [hξfun]; constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2] at h
    nlinarith [Real.sin_sq_add_cos_sq (T.ψ u)]
  refine ⟨hξ, hxi.norm, hA, hΩ, ?_,
      TowerEstimates.TowerData.angle_continuity_aux_zc T 0 _ hξ, hzc_ne⟩
  have hfun : T.clock 0 = fun t' ↦ T.Omega 0 t' / T.sigmaS2 0 := rfl
  rw [hfun]; exact hΩ.div_const _

/-- The tilt of the base layer is the stirrer angle while it lies in `(-π, π]`. -/
theorem chain_closed_aux_base_tilt {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (u : ℝ)
    (hψ : T.ψ u ∈ Ioc (-Real.pi) Real.pi) : T.tauTilt 0 u = T.ψ u := by
  have hz : T.zc 0 u * (starRingEnd ℂ) Complex.I = Complex.cos (T.ψ u) + Complex.sin (T.ψ u) *
      Complex.I := by
    have hc : T.xiN 0 u 0 = -(Real.sin (T.ψ u)) ∧ T.xiN 0 u 1 = Real.cos (T.ψ u) := by
      constructor <;> simp [TowerData.xiN, frameE2, e]
    apply Complex.ext <;> simp [TowerData.zc, hc.1, hc.2, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
  unfold TowerData.tauTilt
  rw [hz]
  have := Complex.arg_cos_add_sin_mul_I hψ
  simpa using this

/-- The layer bounds `IntervalL` on `[lo, s']` for every `s' < ts` pass to `[lo, ts]`. -/
theorem chain_closed_aux_L_at {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (m : ℕ) {lo tk ts : ℝ}
    (hlo : lo ≤ tk) (hlt : tk < ts) (hgm : T'.t m ≤ tk)
    (hw : ∀ s' ∈ Ico tk ts, T'.IntervalL m lo s')
    (hA : ContinuousWithinAt (T'.Agrad m) (Icc tk ts) ts)
    (hΩ : ContinuousWithinAt (T'.Omega m) (Icc tk ts) ts)
    (hξ : ContinuousWithinAt (fun u ↦ ‖T'.xi m u‖) (Icc tk ts) ts)
    (hΦ : ∀ v ∈ Icc lo ts, ContinuousWithinAt (fun u ↦ ‖T'.Phi m u v‖) (Icc tk ts) ts ∧
      ContinuousWithinAt (fun u ↦ ‖T'.Phi m v u‖) (Icc tk ts) ts) :
    T'.IntervalL m lo ts := by
  have hIco : ∀ {Q : ℝ → Prop}, (∀ s' ∈ Ico tk ts, ∀ u ∈ Icc lo s', Q u) → ∀ u ∈ Ico lo ts, Q u :=
    fun h ↦ chain_closed_aux_of_weak hlt h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpt : ∀ u ∈ Ico lo ts, T'.t m ≤ u → T'.Aflat m / 2 ≤ T'.Agrad m u ∧
        T'.Agrad m u ≤ 8 * T'.Aflat m :=
      hIco fun s' hs' ↦ (hw s' hs').A_window
    refine chain_closed_aux_Icc_of_Ico hpt fun _ ↦ ?_
    have h' : ∀ u ∈ Ico tk ts, T'.Agrad m u ∈ Icc (T'.Aflat m / 2) (8 * T'.Aflat m) :=
      fun u hu ↦ hpt u ⟨hlo.trans hu.1, hu.2⟩ (hgm.trans hu.1)
    exact chain_closed_aux_mem_Icc_of_Ico hlt hA h'
  · have hpt : ∀ u ∈ Ico lo ts, T'.t m ≤ u → |T'.Omega m u| ≤ 3.3 * T'.sigmaFlat m :=
      hIco fun s' hs' ↦ (hw s' hs').Omega_le
    refine chain_closed_aux_Icc_of_Ico hpt fun _ ↦ ?_
    exact chain_closed_aux_le_of_Ico (f := fun u ↦ |T'.Omega m u|) hlt
      (continuous_abs.continuousAt.comp_continuousWithinAt hΩ) fun u hu ↦
        hpt u ⟨hlo.trans hu.1, hu.2⟩ (hgm.trans hu.1)
  · have hpt : ∀ u ∈ Ico lo ts, ‖T'.xi m u‖ ≤ (T'.P m).gammaStar * T'.N m := hIco fun s' hs' ↦
        (hw s' hs').stretch
    refine chain_closed_aux_Icc_of_Ico hpt ?_
    exact chain_closed_aux_le_of_Ico (f := fun u ↦ ‖T'.xi m u‖) hlt hξ fun u hu ↦
        hpt u ⟨hlo.trans hu.1, hu.2⟩
  · have hpair : ∀ u ∈ Ico lo ts, ∀ v ∈ Ico lo ts, ‖T'.Phi m v u‖ ≤ (T'.P m).gammaStar := by
      intro u hu v hv
      have hs : max (max u v) tk ∈ Ico tk ts := ⟨le_max_right _ _, max_lt (max_lt hu.2 hv.2) hlt⟩
      exact (hw _ hs).deform u ⟨hu.1, (le_max_left _ _).trans (le_max_left _ _)⟩ v
        ⟨hv.1, (le_max_right _ _).trans (le_max_left _ _)⟩
    have hstage1 : ∀ u ∈ Ico lo ts, ‖T'.Phi m ts u‖ ≤ (T'.P m).gammaStar := by
      intro u hu
      exact chain_closed_aux_le_of_Ico (f := fun v ↦ ‖T'.Phi m v u‖) hlt
          (hΦ u (Ico_subset_Icc_self hu)).1
        fun v hv ↦ hpair u hu v ⟨hlo.trans hv.1, hv.2⟩
    have hstage1' : ∀ u ∈ Ico lo ts, ∀ v ∈ Icc lo ts, ‖T'.Phi m v u‖ ≤ (T'.P m).gammaStar :=
      fun u hu ↦ chain_closed_aux_Icc_of_Ico (fun v hv ↦ hpair u hu v hv) (hstage1 u hu)
    have hstage2 : ∀ v ∈ Icc lo ts, ‖T'.Phi m v ts‖ ≤ (T'.P m).gammaStar := by
      intro v hv
      exact chain_closed_aux_le_of_Ico (f := fun u ↦ ‖T'.Phi m v u‖) hlt (hΦ v hv).2
        fun u hu ↦ hstage1' u ⟨hlo.trans hu.1, hu.2⟩ v hv
    intro u hu v hv
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · rw [h']; exact hstage2 v hv
    · exact hstage1' u ⟨hu.1, h'⟩ v hv

/-- The abandoned tilt bounds pass to `ts` by continuity. -/
theorem chain_closed_aux_ab_at {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (m : ℕ) {lo tk ts : ℝ}
    (hlo : lo ≤ tk) (hlt : tk < ts) (hw : ∀ s' ∈ Ico tk ts, T'.Abandoned m lo s')
    (hτ : ContinuousWithinAt (T'.tauTilt m) (Icc tk ts) ts) : T'.Abandoned m lo ts := by
  have hpt : ∀ u ∈ Ico lo ts, 0 ≤ T'.tauTilt m u ∧ T'.tauTilt m u ≤ 0.312 * T'.psi0 (m + 1) :=
    chain_closed_aux_of_weak hlt fun s' hs' ↦ (hw s' hs').tilt
  refine ⟨chain_closed_aux_Icc_of_Ico hpt ?_⟩
  exact chain_closed_aux_mem_Icc_of_Ico hlt hτ fun u hu ↦ hpt u ⟨hlo.trans hu.1, hu.2⟩

/-- The windows `WindowsBcore` pass to `ts` by continuity. -/
theorem chain_closed_aux_core_at {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (m : ℕ) {lo tk ts : ℝ}
    (hlo : lo ≤ tk) (hlt : tk < ts) (hg1 : T'.t (m + 1) ≤ tk) (hg0 : T'.t m ≤ tk)
    (htIn : T'.tIn m ≤ tk)
    (hψ : 0 ≤ T'.psi0 (m + 1)) (hw : ∀ s' ∈ Ico tk ts, T'.WindowsBcore m lo s')
    (hc : ContinuousWithinAt (T'.clock m) (Icc tk ts) ts)
    (hA : ContinuousWithinAt (T'.Agrad m) (Icc tk ts) ts)
    (hδ : ContinuousWithinAt (T'.delta m) (Icc tk ts) ts)
    (hτ : (∀ u ∈ Ico tk ts, T'.tauTilt m u ≤ 0.312 * T'.psi0 (m + 1)) →
      T'.tauTilt m ts ≤ 0.312 * T'.psi0 (m + 1))
    (hΦ : 1 ≤ m → ∀ v ∈ Icc lo ts, ContinuousWithinAt (fun u ↦ ‖T'.Phi m u v‖) (Icc tk ts) ts ∧
      ContinuousWithinAt (fun u ↦ ‖T'.Phi m v u‖) (Icc tk ts) ts) :
    T'.WindowsBcore m lo ts := by
  have hIco : ∀ {Q : ℝ → Prop}, (∀ s' ∈ Ico tk ts, ∀ u ∈ Icc lo s', Q u) → ∀ u ∈ Ico lo ts, Q u :=
    fun h ↦ chain_closed_aux_of_weak hlt h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpt : ∀ u ∈ Ico lo ts, T'.t (m + 1) ≤ u → T'.clock m u ∈ Icc (2.12 : ℝ) 2.467 :=
      hIco fun s' hs' ↦ (hw s' hs').clock
    exact chain_closed_aux_Icc_of_Ico hpt fun _ ↦
      chain_closed_aux_mem_Icc_of_Ico hlt hc fun u hu ↦
        hpt u ⟨hlo.trans hu.1, hu.2⟩ (hg1.trans hu.1)
  · have hpt : ∀ u ∈ Ico lo ts, T'.t (m + 1) ≤ u →
        T'.delta m u ∈ Icc (0.1538 * T'.psi0 (m + 1)) (0.312 * T'.psi0 (m + 1)) :=
          hIco fun s' hs' ↦ (hw s' hs').angle
    exact chain_closed_aux_Icc_of_Ico hpt fun _ ↦
      chain_closed_aux_mem_Icc_of_Ico hlt hδ fun u hu ↦
        hpt u ⟨hlo.trans hu.1, hu.2⟩ (hg1.trans hu.1)
  · have hpt : ∀ u ∈ Ico lo ts, ∀ v ∈ Icc (T'.t (m + 1)) u, T'.delta m u ≤
        T'.delta m v + 1e-4 * T'.psi0 (m + 1) :=
      hIco fun s' hs' ↦ (hw s' hs').angle_mono
    refine chain_closed_aux_Icc_of_Ico hpt ?_
    intro v hv
    rcases eq_or_lt_of_le hv.2 with h' | h'
    · rw [h']; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1e-4) hψ]
    · have hlt' : max v tk < ts := max_lt h' hlt
      have hδ' : ContinuousWithinAt (T'.delta m) (Icc (max v tk) ts) ts :=
        hδ.mono (Icc_subset_Icc (le_max_right _ _) le_rfl)
      exact chain_closed_aux_le_of_Ico (f := T'.delta m) hlt' hδ' fun u hu ↦
        hpt u ⟨hlo.trans ((le_max_right _ _).trans hu.1), hu.2⟩ v ⟨hv.1,
          (le_max_left _ _).trans hu.1⟩
  · have hpt : ∀ u ∈ Ico lo ts, T'.t m ≤ u →
        Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad m u / T'.Aflat m ∧ T'.Agrad m u / T'.Aflat m ≤
          Real.exp 0.123 :=
      hIco fun s' hs' ↦ (hw s' hs').grad
    exact chain_closed_aux_Icc_of_Ico hpt fun _ ↦
      chain_closed_aux_mem_Icc_of_Ico (f := fun u ↦ T'.Agrad m u / T'.Aflat m) hlt (hA.div_const _)
        fun u hu ↦ hpt u ⟨hlo.trans hu.1, hu.2⟩ (hg0.trans hu.1)
  · have hpt : ∀ u ∈ Ico lo ts, T'.t (m + 1) ≤ u → T'.tauTilt m u ≤ 0.312 * T'.psi0 (m + 1) :=
      hIco fun s' hs' ↦ (hw s' hs').tilt
    exact chain_closed_aux_Icc_of_Ico hpt fun _ ↦
        hτ (fun u hu ↦ hpt u ⟨hlo.trans hu.1, hu.2⟩ (hg1.trans hu.1))
  · intro hm1
    have hpair : ∀ u ∈ Ico lo ts, ∀ v ∈ Ico lo ts, T'.tIn m ≤ v →
        ‖T'.Phi m u v‖ ≤ 10 / T'.psi0 m := by
      intro u hu v hv hge
      have hs : max (max u v) tk ∈ Ico tk ts := ⟨le_max_right _ _, max_lt (max_lt hu.2 hv.2) hlt⟩
      exact (hw _ hs).deform hm1 u ⟨hu.1, (le_max_left _ _).trans (le_max_left _ _)⟩ v
        ⟨hv.1, (le_max_right _ _).trans (le_max_left _ _)⟩ hge
    have hstage1 : ∀ v ∈ Ico lo ts, T'.tIn m ≤ v → ∀ u ∈ Icc lo ts, ‖T'.Phi m u v‖ ≤
        10 / T'.psi0 m := by
      intro v hv hge
      refine chain_closed_aux_Icc_of_Ico (fun u hu ↦ hpair u hu v hv hge) ?_
      exact chain_closed_aux_le_of_Ico (f := fun u ↦ ‖T'.Phi m u v‖) hlt
          (hΦ hm1 v (Ico_subset_Icc_self hv)).1
        fun u hu ↦ hpair u ⟨hlo.trans hu.1, hu.2⟩ v hv hge
    have hstage2 : ∀ u ∈ Icc lo ts, T'.tIn m ≤ ts → ‖T'.Phi m u ts‖ ≤ 10 / T'.psi0 m := by
      intro u hu _
      refine chain_closed_aux_le_of_Ico (f := fun v ↦ ‖T'.Phi m u v‖) hlt
          (hΦ hm1 u hu).2 fun v hv ↦ ?_
      exact hstage1 v ⟨hlo.trans hv.1, hv.2⟩ (htIn.trans hv.1) u hu
    intro u hu v hv hge
    rcases eq_or_lt_of_le hv.2 with h' | h'
    · rw [h'] at hge ⊢; exact hstage2 u hu hge
    · exact hstage1 v ⟨hv.1, h'⟩ hge u hu

/-- A nonnegative sequence that at least halves at each step has partial sums at most `2 a 1 - a n`.
-/
theorem chain_closed_aux_geom (a : ℕ → ℝ) (h0 : ∀ j, 1 ≤ j → 0 ≤ a j)
    (hr : ∀ j, 1 ≤ j → a (j + 1) ≤ (1 / 2) * a j) : ∀ n, ∑ j ∈ Finset.Icc 1 n, a j ≤
      2 * a 1 - a n * (if n = 0 then 0 else 1) := by
  intro n
  induction n with
  | zero => simp; linarith [h0 1 le_rfl]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp; linarith [h0 1 le_rfl]
    · have hne : n ≠ 0 := by omega
      simp only [hne, ite_false, mul_one, Nat.succ_ne_zero] at ih ⊢
      have := hr n hn
      have := h0 (n + 1) (by omega)
      linarith

/-- The closed half of the bootstrap step: the stage conditions at `t k` and on `[t k, ts)` give the
stage conditions at `ts`. -/
theorem chain_closed {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hpark : StageCond T T' k (T.t k))
    (hweak : ∀ s ∈ Ico (T.t k) ts, StageCond T T' k s) :
    StageCond T T' k ts := by
  rcases eq_or_lt_of_le hts.1 with heq | hlt
  · rw [← heq]; exact hpark
  obtain ⟨hA, -, -, -, _, -, -, -, _, hdiff, -, hkc, -, hkin⟩ := hrun
  have hk1 : 1 ≤ k := hD.hk
  have hSR : T.StateRed k := hD.state.1
  have ht' : ∀ m, m ≤ k → T'.t m = T.t m := fun m hm ↦ (hA.times m hm).1
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hle_tk : ∀ m, m ≤ k → T'.t m ≤ T.t k := fun m hm ↦ by
    rw [ht' m hm]; exact hmonoT m k hm le_rfl
  have htIn_le : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k := fun m hm ↦ hle_tk (m - 1) (by omega)
  have h0tk : 0 ≤ T.t k := by rw [← hSR.t_zero]; exact hmonoT 0 k (Nat.zero_le _) le_rfl
  have hts1 : T.t k ≤ t₁ := hts.1.trans hts.2
  have hS' : T'.State Cg k := state_transport Cg T T' k hA hD.state
  obtain ⟨hψ0, hψS, hψr, -⟩ := TowerEstimates.TowerData.schedule_sizes T' k Cg hS'
  have hψpos : ∀ m, 1 ≤ m → m ≤ k → 0 < T'.psi0 m ∧ T'.psi0 m ≤ 0.0069 := fun m hm hmk ↦
    ⟨(hψ0 m hm hmk).1, (hψ0 m hm hmk).2.1⟩
  have hconts : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousWithinAt (T'.Agrad m) (Icc (T.t k) ts) ts ∧
      ContinuousWithinAt (T'.Omega m) (Icc (T.t k) ts) ts ∧
      ContinuousWithinAt (T'.clock m) (Icc (T.t k) ts) ts ∧
      ContinuousWithinAt (fun u ↦ ‖T'.xi m u‖) (Icc (T.t k) ts) ts ∧
      ContinuousWithinAt (T'.zc m) (Icc (T.t k) ts) ts ∧
      ContinuousWithinAt (T'.Theta m) (Icc (T.t k) ts) ts ∧
      (∀ v ∈ Icc (T'.tIn m) ts, ContinuousWithinAt (fun u ↦ ‖T'.Phi m u v‖) (Icc (T.t k) ts) ts ∧
        ContinuousWithinAt (fun u ↦ ‖T'.Phi m v u‖) (Icc (T.t k) ts) ts) := by
    intro m hm hmk
    have hI : T'.tIn m ≤ T.t k := htIn_le m (by omega)
    have hsub : Icc (T.t k) ts ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc hI hts.2
    have hmem : ts ∈ Icc (T'.tIn m) t₁ := ⟨hI.trans hts.1, hts.2⟩
    have cw : ∀ {β : Type} [TopologicalSpace β] {f : ℝ → β}, ContinuousOn f (Icc (T'.tIn m) t₁) →
        ContinuousWithinAt f (Icc (T.t k) ts) ts := fun hf ↦ (hf ts hmem).mono hsub
    obtain ⟨hΦj, hRj, -⟩ := hkc m hm (by omega)
    obtain ⟨-, -, hΘ, hΩ, hcl⟩ := chain_closed_aux_red_cont T' m (by omega) (hI.trans hts1) hRj
    obtain ⟨R, hK, -⟩ := hkin m hm (by omega)
    obtain ⟨_, _, hnorm, hzc⟩ := chain_closed_aux_xi_cont T' m hm t₁ R hK
    have hAg : ContinuousOn (T'.Agrad m) (Icc (T'.tIn m) t₁) := by
      have hfun : T'.Agrad m = fun u ↦ |T'.Theta m u| * ‖T'.xi m u‖ := rfl
      rw [hfun]; exact (continuous_abs.comp_continuousOn hΘ).mul hnorm
    refine ⟨cw hAg, cw hΩ, cw hcl, cw hnorm, cw hzc, cw hΘ, fun v hv ↦ ?_⟩
    obtain ⟨h1, h2⟩ := chain_closed_aux_slices hΦj (v := v) ⟨hv.1, hv.2.trans hts.2⟩
    exact ⟨cw h1, cw h2⟩
  have hψc : ContinuousOn T'.ψ (Icc 0 ts) := hdiff.continuousOn.mono (Icc_subset_Icc le_rfl hts.2)
  obtain ⟨_, _, hA0, _, hc0, hzc0, hzc0ne⟩ := chain_closed_aux_base_cont T' (h0tk.trans hts.1) hψc
  have cw0 : ∀ {β : Type} [TopologicalSpace β] {f : ℝ → β}, ContinuousOn f (Icc 0 ts) →
      ContinuousWithinAt f (Icc (T.t k) ts) ts :=
        fun hf ↦ (hf ts ⟨h0tk.trans hts.1, le_rfl⟩).mono (Icc_subset_Icc h0tk le_rfl)
  have hB1 : (1 : ℝ) / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j < 1 := by
    have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j ≤ 2 * (2 * T'.psi0Sched 1) := by
      set a : ℕ → ℝ := fun j ↦ if 1 ≤ j ∧ j ≤ k + 1 then 2 * T'.psi0Sched j else 0 with ha
      have ha0 : ∀ j, 1 ≤ j → 0 ≤ a j := fun j _ ↦ by
        by_cases hc : 1 ≤ j ∧ j ≤ k + 1
        · simp only [ha, hc, and_self, ite_true]; exact mul_nonneg (by norm_num)
              (hψS j hc.1 hc.2).1.le
        · simp only [ha, hc, ite_false]; exact le_rfl
      have har : ∀ j, 1 ≤ j → a (j + 1) ≤ (1 / 2) * a j := fun j hj ↦ by
        by_cases hc : j + 1 ≤ k + 1
        · have hc1 : (1 ≤ j + 1 ∧ j + 1 ≤ k + 1) := ⟨by omega, hc⟩
          have hc2 : (1 ≤ j ∧ j ≤ k + 1) := ⟨hj, by omega⟩
          simp only [ha, hc1, hc2, and_self, ite_true]
          have := hψr j hj (by omega)
          nlinarith [(hψS j hj (by omega)).1]
        · have hc1 : ¬ (1 ≤ j + 1 ∧ j + 1 ≤ k + 1) := fun h' ↦ hc h'.2
          simp only [ha, hc1, ite_false]
          exact mul_nonneg (by norm_num) (ha0 j hj)
      have h := chain_closed_aux_geom a ha0 har (k + 1)
      have hre : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j = ∑ j ∈ Finset.Icc 1 (k + 1), a j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [ha, hj.1, hj.2]
      rw [hre]
      refine h.trans ?_
      have ha1 : a 1 = 2 * T'.psi0Sched 1 := by simp [ha, show 1 ≤ k + 1 from by omega]
      have hak : 0 ≤ a (k + 1) := ha0 (k + 1) (by omega)
      simp only [Nat.succ_ne_zero, ite_false, mul_one]
      linarith
    have h1 := (hψS 1 le_rfl (by omega)).2
    linarith
  have hsupI : ∀ u ∈ Ico (T.t k) ts, |T'.ψ u| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1),
      2 * T'.psi0Sched j :=
    chain_closed_aux_of_weak hlt fun s' hs' ↦ (hweak s' hs').2.2.2.2.2
  have hsupts : |T'.ψ ts| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j :=
    chain_closed_aux_le_of_Ico (f := fun u ↦ |T'.ψ u|) hlt
      (continuous_abs.continuousAt.comp_continuousWithinAt (cw0 hψc)) hsupI
  have hsup : ∀ u ∈ Icc (T.t k) ts, |T'.ψ u| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1),
      2 * T'.psi0Sched j :=
    chain_closed_aux_Icc_of_Ico hsupI hsupts
  have hmargin : ∀ u ∈ Icc (T.t k) ts, |T'.ψ u| < 1 := fun u hu ↦ (hsup u hu).trans_lt hB1
  have htilt0 : ∀ u ∈ Icc (T.t k) ts, T'.tauTilt 0 u = T'.ψ u := fun u hu ↦ by
    have hm := hmargin u hu
    exact chain_closed_aux_base_tilt T' u ⟨by linarith [(abs_lt.1 hm).1, Real.pi_gt_three],
        by linarith [(abs_lt.1 hm).2, Real.pi_gt_three]⟩
  have hL : ∀ m, 1 ≤ m → m ≤ k → T'.IntervalL m (T'.tIn m) ts := fun m hm hmk ↦
    chain_closed_aux_L_at T' m (htIn_le m (by omega)) hlt (hle_tk m hmk)
      (fun s' hs' ↦ ((hweak s' hs').2.2.1 m hm hmk).1) (hconts m hm hmk).1 (hconts m hm hmk).2.1
      (hconts m hm hmk).2.2.2.1 (hconts m hm hmk).2.2.2.2.2.2
  have hApos : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.t k) ts, 0 < T'.Agrad m u := fun m hm hmk u hu ↦ by
    have h :=
      ((hL m hm hmk).A_window u ⟨(htIn_le m (by omega)).trans hu.1, hu.2⟩
          ((hle_tk m hmk).trans hu.1)).1
    have hfl := hS'.1.Aflat_pos m hmk
    linarith
  have hzcne : ∀ m, m ≤ k → ∀ u ∈ Icc (T.t k) ts, T'.zc m u ≠ 0 := by
    intro m hmk u hu
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; exact hzc0ne u
    · refine TowerEstimates.TowerData.angle_rates_aux_zc_ne T' m u fun hz ↦ ?_
      have hA := hApos m hpos hmk u hu
      have : T'.Agrad m u = 0 := by
        change |T'.Theta m u| * ‖T'.xi m u‖ = 0
        have : T'.xi m u = 0 := by change T'.N m • T'.xiN m u = 0; rw [hz, smul_zero]
        rw [this, norm_zero, mul_zero]
      linarith
  have hzcc : ∀ m, m ≤ k → ContinuousWithinAt (T'.zc m) (Icc (T.t k) ts) ts := fun m hmk ↦ by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; exact cw0 hzc0
    · exact (hconts m hpos hmk).2.2.2.2.1
  have hpi1 : (0.312 : ℝ) * 0.0069 < Real.pi := by linarith [Real.pi_gt_three]
  have hδ : ∀ m, m + 1 ≤ k → ContinuousWithinAt (T'.delta m) (Icc (T.t k) ts) ts ∧
      T'.delta m ts ∈ Icc (0.1538 * T'.psi0 (m + 1)) (0.312 * T'.psi0 (m + 1)) := by
    intro m hmk
    obtain ⟨hp, hle⟩ := hψpos (m + 1) (by omega) hmk
    have hwin' : ∀ u ∈ Ico (T.t k) ts,
        Complex.arg (T'.zc m u * (starRingEnd ℂ) (T'.zc (m + 1) u)) ∈
          Icc (0.1538 * T'.psi0 (m + 1)) (0.312 * T'.psi0 (m + 1)) := by
      intro u hu
      have hguard : T'.t (m + 1) ≤ u := (hle_tk (m + 1) hmk).trans hu.1
      have huI : u ∈ Icc (T'.tIn m) u := ⟨(htIn_le m (by omega)).trans hu.1, le_rfl⟩
      rcases Nat.lt_or_ge (m + 1) k with hlt' | hge
      · exact ((hweak u hu).1 m (by omega)).angle u huI hguard
      · exact ((hweak u hu).2.1 m (by omega)).angle u huI hguard
    have hw : ContinuousWithinAt (fun u ↦ T'.zc m u * (starRingEnd ℂ) (T'.zc (m + 1) u))
        (Icc (T.t k) ts) ts :=
      (hzcc m (by omega)).mul
        (Complex.continuous_conj.continuousAt.comp_continuousWithinAt (hzcc (m + 1) hmk))
    have hne : ∀ u ∈ Icc (T.t k) ts, T'.zc m u * (starRingEnd ℂ) (T'.zc (m + 1) u) ≠ 0 := fun u hu ↦
      mul_ne_zero (hzcne m (by omega) u hu) ((map_ne_zero _).2 (hzcne (m + 1) hmk u hu))
    obtain ⟨-, hc, hv⟩ := chain_closed_aux_arg hlt hw hne
      (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_gt_three])
      (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_gt_three]) hwin'
    exact ⟨hc, hv⟩
  have hτ : ∀ m, 1 ≤ m → m + 1 ≤ k → ContinuousWithinAt (T'.tauTilt m) (Icc (T.t k) ts) ts ∧
      T'.tauTilt m ts ∈ Icc 0 (0.312 * T'.psi0 (m + 1)) := by
    intro m hm hmk
    obtain ⟨hp, hle⟩ := hψpos (m + 1) (by omega) hmk
    have hwin' : ∀ u ∈ Ico (T.t k) ts, Complex.arg (T'.zc m u * (starRingEnd ℂ) Complex.I) ∈
        Icc 0 (0.312 * T'.psi0 (m + 1)) := by
      intro u hu
      exact (((hweak u hu).2.2.1 m hm (by omega)).2 hmk).tilt u
          ⟨(hmonoT (m + 1) k hmk le_rfl).trans hu.1, le_rfl⟩
    have hw : ContinuousWithinAt (fun u ↦ T'.zc m u * (starRingEnd ℂ) Complex.I)
        (Icc (T.t k) ts) ts :=
      (hzcc m (by omega)).mul continuousWithinAt_const
    have hne : ∀ u ∈ Icc (T.t k) ts, T'.zc m u * (starRingEnd ℂ) Complex.I ≠ 0 := fun u hu ↦
      mul_ne_zero (hzcne m (by omega) u hu) (by simp [Complex.I_ne_zero])
    obtain ⟨-, hc, hv⟩ := chain_closed_aux_arg hlt hw hne (by simp [Real.pi_pos])
      (by rw [abs_of_nonneg (by positivity)]; nlinarith [Real.pi_gt_three]) hwin'
    exact ⟨hc, hv⟩
  have hcore : ∀ m, m + 1 ≤ k → (∀ s' ∈ Ico (T.t k) ts, T'.WindowsBcore m (T'.tIn m) s') →
      T'.WindowsBcore m (T'.tIn m) ts := by
    intro m hmk hw
    obtain ⟨hp, -⟩ := hψpos (m + 1) (by omega) hmk
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      refine chain_closed_aux_core_at T' 0 (htIn_le 0 (by omega)) hlt (hle_tk 1 hmk)
          (hle_tk 0 (by omega))
        (htIn_le 0 (by omega)) hp.le hw (cw0 hc0) (cw0 hA0) (hδ 0 hmk).1 (fun hIco ↦ ?_)
          (fun h ↦ absurd h (by omega))
      rw [htilt0 ts ⟨hlt.le, le_rfl⟩]
      exact chain_closed_aux_le_of_Ico (f := T'.ψ) hlt (cw0 hψc) fun u hu ↦ by
        rw [← htilt0 u (Ico_subset_Icc_self hu)]; exact hIco u hu
    · exact chain_closed_aux_core_at T' m (htIn_le m (by omega)) hlt (hle_tk (m + 1) hmk)
          (hle_tk m (by omega))
        (htIn_le m (by omega)) hp.le hw (hconts m hpos (by omega)).2.2.1
          (hconts m hpos (by omega)).1 (hδ m hmk).1
        (fun _ ↦ (hτ m hpos hmk).2.2) (fun _ ↦ (hconts m hpos (by omega)).2.2.2.2.2.2)
  refine ⟨fun m hm2 ↦ ?_, fun m hm1 ↦ hcore m (by omega) fun s' hs' ↦ (hweak s' hs').2.1 m hm1,
    fun m hm hmk ↦ ⟨hL m hm hmk, fun hmk' ↦ ?_⟩, ?_, ?_, hsup⟩
  · have hc := hcore m (by omega) fun s' hs' ↦ ((hweak s' hs').1 m hm2).toWindowsBcore
    refine ⟨hc, ?_⟩
    have hpt : ∀ u ∈ Ico (T'.tIn m) ts, T'.t (m + 2) ≤ u →
        0.49 * T'.rho (m + 1) ^ (1 / 3 : ℝ) ≤ T'.delta m u / T'.delta (m + 1) u :=
      chain_closed_aux_of_weak hlt fun s' hs' ↦ ((hweak s' hs').1 m hm2).ratio
    refine chain_closed_aux_Icc_of_Ico hpt fun _ ↦ ?_
    have hne : T'.delta (m + 1) ts ≠ 0 := by
      have h := (hδ (m + 1) hm2).2.1
      have hp := (hψpos (m + 2) (by omega) hm2).1
      nlinarith
    exact chain_closed_aux_ge_of_Ico (f := fun u ↦ T'.delta m u / T'.delta (m + 1) u) hlt
      ((hδ m (by omega)).1.div (hδ (m + 1) hm2).1 hne)
      fun u hu ↦ hpt u ⟨(htIn_le m (by omega)).trans hu.1, hu.2⟩ ((hle_tk (m + 2) hm2).trans hu.1)
  · have hlo : T.t (m + 1) ≤ T.t k := hmonoT (m + 1) k hmk' le_rfl
    exact chain_closed_aux_ab_at T' m hlo hlt (fun s' hs' ↦ ((hweak s' hs').2.2.1 m hm hmk).2 hmk')
        (hτ m hm hmk').1
  · have hpt : ∀ u ∈ Ico (T.t k) ts, -(1e-6 * T.sigmaFlat k) ≤ T'.Omega k u :=
      chain_closed_aux_of_weak hlt fun s' hs' ↦ (hweak s' hs').2.2.2.1
    exact chain_closed_aux_Icc_of_Ico hpt
        (chain_closed_aux_ge_of_Ico (f := T'.Omega k) hlt (hconts k hk1 le_rfl).2.1 hpt)
  · have hpt : ∀ u ∈ Ico (T.t k) ts, Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k u / T'.Aflat k ∧
        T'.Agrad k u / T'.Aflat k ≤ Real.exp 0.123 :=
      chain_closed_aux_of_weak hlt fun s' hs' ↦ (hweak s' hs').2.2.2.2.1
    exact chain_closed_aux_Icc_of_Ico hpt (chain_closed_aux_mem_Icc_of_Ico (f := fun u ↦
        T'.Agrad k u / T'.Aflat k) hlt
      ((hconts k hk1 le_rfl).1.div_const _) hpt)

/-- The continuity facts of a partial run used in the open half: readings, amplitudes and
propagators are continuous on the stage. -/
theorem chain_open_aux_continuity {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : ControlMember flatScheme) (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hslit : ∀ m, m + 1 ≤ k → T'.zc m ts * (starRingEnd ℂ) (T'.zc (m + 1) ts) ∈ Complex.slitPlane ∧
      T'.zc m ts * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane)
    (ht0 : 0 ≤ T.t k) (htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k) :
    (∀ m, m ≤ k →
      ContinuousOn (T'.Omega m) (Icc (T.t k) t₁) ∧ ContinuousOn (T'.Agrad m) (Icc (T.t k) t₁) ∧
      ContinuousOn (fun u ↦ ‖T'.xi m u‖) (Icc (T.t k) t₁)) ∧
    (∀ m, m + 1 ≤ k → ContinuousWithinAt (T'.tauTilt m) (Icc ts t₁) ts ∧
      ContinuousWithinAt (T'.delta m) (Icc ts t₁) ts) ∧
    ContinuousOn T'.ψ (Icc (T.t k) t₁) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁)) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → ContinuousOn (T'.growth m) (Icc (T.t k) t₁) ∧
      ContinuousOn (T'.whatD m) (Icc (T.t k) t₁)) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2)
        (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁)) := by
  obtain ⟨_, -, -, hkt₁, -, -, -, -, -, hsmooth, -, hkc, -, hkin⟩ := id hrun
  have hsub : Icc (T.t k) t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc ht0 le_rfl
  have hψc : ContinuousOn T'.ψ (Icc (T.t k) t₁) := hsmooth.continuousOn.mono hsub
  have hxiN : ∀ m, m ≤ k → ContinuousOn (T'.xiN m) (Icc (T.t k) t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have heq : T'.xiN 0 = fun s ↦ frameE2 (T'.ψ s) := by funext s; simp [TowerData.xiN]
      rw [heq]
      unfold frameE2
      exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
        ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
    · obtain ⟨R, hR, -⟩ := hkin m hpos (by omega)
      have hsubm : Icc (T.t k) t₁ ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc (htin m (by omega)) le_rfl
      have hXc : ContinuousOn R.Xt (Icc (T'.tIn m) t₁) :=
        fun s hs ↦ (R.phase.solves s hs).continuousWithinAt
      have hlin : ContinuousOn (fun s ↦ Analysis.Poly.linVec (R.Xt s)) (Icc (T'.tIn m) t₁) := by
        have h1 : Continuous (fun G : Analysis.Poly (T'.P m).M ↦ Analysis.Poly.linVec G) :=
          Evolution.reg_uFrPres_pkg_aux_linVec_cont (T'.P m).M
        exact h1.comp_continuousOn hXc
      refine (hlin.mono hsubm).congr fun s hs ↦ ?_
      have hX : Analysis.Poly.eval (R.Xt s) = T'.X m s := by funext x; exact hR.X_eq s (hsubm hs) x
      have hm0 : m ≠ 0 := by omega
      rw [TowerData.xiN, ite_eq_right hm0, ← hX,
          ← TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
  have hGW : ∀ m, 1 ≤ m → m ≤ k + 1 → ContinuousOn (T'.growth m) (Icc (T.t k) t₁) ∧
      ContinuousOn (T'.whatD m) (Icc (T.t k) t₁) := by
    intro m hm1 hm
    obtain ⟨-, hRc, -⟩ := hkc m hm1 hm
    have htin' : T'.tIn m ≤ T.t k := htin m (by omega)
    have hmaps : MapsTo (fun t : ℝ ↦ (t, T'.tIn m)) (Icc (T.t k) t₁)
        (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) :=
      fun t ht ↦ ⟨⟨htin'.trans ht.1, ht.2⟩, ⟨le_rfl, htin'.trans (ht.1.trans ht.2)⟩⟩
    have hsl : ContinuousOn (fun t ↦ T'.Rhat m t (T'.tIn m)) (Icc (T.t k) t₁) :=
      hRc.comp (continuousOn_id.prodMk continuousOn_const) hmaps
    have hv : ContinuousOn (fun t ↦ T'.Rhat m t (T'.tIn m) (e 0)) (Icc (T.t k) t₁) :=
      (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous.comp_continuousOn hsl
    exact ⟨(continuous_apply 0).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hv),
      (continuous_apply 1).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hv)⟩
  have hramp : ∀ m, ContinuousOn (T'.ramp m) (Icc (T.t k) t₁) := fun m ↦
    (Pr.hw.smooth.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hTheta : ∀ m, m ≤ k → ContinuousOn (T'.Theta m) (Icc (T.t k) t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; have : T'.Theta 0 = fun _ ↦ T'.base.Theta0 := by funext s; simp [TowerData.Theta]
      rw [this]; exact continuousOn_const
    · have heq : T'.Theta m = fun s ↦
          TowerData.sgnAmp * (T'.ramp m s * (T'.P m).thetaSeed * T'.growth m s) := by
        funext s; simp [TowerData.Theta, Nat.pos_iff_ne_zero.1 hpos]
      rw [heq]
      exact continuousOn_const.mul
          ((((hramp m).mul continuousOn_const)).mul (hGW m hpos (by omega)).1)
  have hOm0 : ContinuousOn T'.Om0 (Icc (T.t k) t₁) := by
    have hfun : T'.Om0 = fun t' ↦ κ * T'.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T'.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T'.ψ τ)) (uIcc 0 t₁) volume := by
      rw [uIcc_of_le (ht0.trans hkt₁)]
      exact (Real.continuous_sin.comp_continuousOn hsmooth.continuousOn).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le (ht0.trans hkt₁)] at hprim
    exact (continuousOn_const.mul hprim).mono hsub
  have hOmega : ∀ m, m ≤ k → ContinuousOn (T'.Omega m) (Icc (T.t k) t₁) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; have : T'.Omega 0 = T'.Om0 := by funext s; simp [TowerData.Omega]
      rw [this]; exact hOm0
    · have heq : T'.Omega m = fun s ↦
          TowerData.sgnAmp * (T'.nu m * (T'.ramp m s * (T'.P m).thetaSeed * T'.whatD m s)) := by
        funext s; simp [TowerData.Omega, Nat.pos_iff_ne_zero.1 hpos]
      rw [heq]
      exact continuousOn_const.mul
          (continuousOn_const.mul ((((hramp m).mul continuousOn_const)).mul
            (hGW m hpos (by omega)).2))
  have hxi : ∀ m, m ≤ k → ContinuousOn (fun u ↦ ‖T'.xi m u‖) (Icc (T.t k) t₁) := fun m hm ↦ by
    change ContinuousOn (fun u ↦ ‖T'.N m • T'.xiN m u‖) (Icc (T.t k) t₁)
    exact ((hxiN m hm).const_smul (T'.N m)).norm
  refine ⟨fun m hm ↦ ⟨hOmega m hm, ?_, hxi m hm⟩, fun m hm ↦ ?_, hψc, fun m hm1 hm ↦
      (hkc m hm1 (by omega)).1, hGW,
    fun m hm1 hm ↦ (hkc m hm1 (by omega)).2.1⟩
  · change ContinuousOn (fun u ↦ |T'.Theta m u| * ‖T'.xi m u‖) (Icc (T.t k) t₁)
    exact ContinuousOn.mul (continuous_abs.comp_continuousOn (hTheta m hm)) (hxi m hm)
  · have hsub' : Icc ts t₁ ⊆ Icc (T.t k) t₁ := Icc_subset_Icc hts.1 le_rfl
    have hts' : ts ∈ Icc ts t₁ := ⟨le_rfl, hts.2⟩
    have hzc : ∀ j, j ≤ k → ContinuousWithinAt (T'.zc j) (Icc ts t₁) ts := fun j hj ↦
      (TowerEstimates.TowerData.angle_continuity_aux_zc T' j _ ((hxiN j hj).mono hsub')) ts hts'
    obtain ⟨hs1, hs2⟩ := hslit m hm
    have hg1 : ContinuousWithinAt (fun u ↦ T'.zc m u * (starRingEnd ℂ) Complex.I) (Icc ts t₁) ts :=
      ContinuousWithinAt.mul (hzc m (by omega)) continuousWithinAt_const
    have hg2 : ContinuousWithinAt (fun u ↦ T'.zc m u * (starRingEnd ℂ) (T'.zc (m + 1) u))
        (Icc ts t₁) ts :=
      ContinuousWithinAt.mul (hzc m (by omega))
        ((Complex.continuous_conj.continuousAt).comp_continuousWithinAt (hzc (m + 1) hm))
    constructor
    · change ContinuousWithinAt (fun u ↦
          Complex.arg (T'.zc m u * (starRingEnd ℂ) Complex.I)) (Icc ts t₁) ts
      exact (Complex.continuousAt_arg hs2).comp_continuousWithinAt (f := fun u ↦
          T'.zc m u * (starRingEnd ℂ) Complex.I) hg1
    · change ContinuousWithinAt (fun u ↦
          Complex.arg (T'.zc m u * (starRingEnd ℂ) (T'.zc (m + 1) u))) (Icc ts t₁) ts
      exact (Complex.continuousAt_arg hs1).comp_continuousWithinAt
        (f := fun u ↦ T'.zc m u * (starRingEnd ℂ) (T'.zc (m + 1) u)) hg2

/-- An eventual property within `[ts, t₁]` at `ts` holds on `[ts, ts + ε]` for some `ε > 0`. -/
private theorem chain_open_aux_monotone_aux_eps {P : ℝ → Prop} {ts t₁ : ℝ}
    (h : ∀ᶠ s in 𝓝[Icc ts t₁] ts, P s) : ∃ ε > 0, ∀ s ∈ Icc ts (ts + ε), s ≤ t₁ → P s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨ε / 2, by positivity, fun s hs hst ↦ hsub ⟨?_, hs.1, hst⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
  linarith [hs.2]

/-- An eventual property within `[ts, t₁]` at `ts` holds on `[ts, ts + ε)` for some `ε > 0`. -/
theorem chain_open_aux_monotone_aux_eps' {P : ℝ → Prop} {ts t₁ : ℝ}
    (h : ∀ᶠ s in 𝓝[Icc ts t₁] ts, P s) : ∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → P s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨ε, hε, fun s hs hst ↦ hsub ⟨?_, hs.1, hst⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
  linarith [hs.2]

/-- An eventual property at `ts` holds eventually on whole intervals `[ts, s]`. -/
theorem chain_open_aux_monotone_aux_Icc {Q : ℝ → Prop} {ts t₁ : ℝ}
    (h : ∀ᶠ u in 𝓝[Icc ts t₁] ts, Q u) : ∀ᶠ s in 𝓝[Icc ts t₁] ts, ∀ u ∈ Icc ts s, Q u := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  have hmem : Metric.ball ts ε ∩ Icc ts t₁ ∈ 𝓝[Icc ts t₁] ts :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ts hε)) self_mem_nhdsWithin
  filter_upwards [hmem] with s hs u hu
  refine hsub ⟨?_, hu.1, hu.2.trans hs.2.2⟩
  have h1 : dist s ts < ε := hs.1
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.2.1])] at h1
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
  linarith [hu.2]

/-- Finitely many eventual properties hold eventually together. -/
theorem chain_open_aux_monotone_aux_fin {l : Filter ℝ} {N : ℕ} {P : ℕ → ℝ → Prop}
    (h : ∀ m, m < N → ∀ᶠ s in l, P m s) : ∀ᶠ s in l, ∀ m, m < N → P m s := by
  induction N with
  | zero => exact Filter.Eventually.of_forall fun s m hm ↦ absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    have h1 := ih fun m hm ↦ h m (by omega)
    have h2 := h n (by omega)
    filter_upwards [h1, h2] with s hs1 hs2 m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm' | hm'
    · exact hs1 m hm'
    · rw [hm']; exact hs2

/-- A strict upper bound at `ts` holds near `ts` by continuity. -/
theorem chain_open_aux_monotone_aux_lt {f : ℝ → ℝ} {S : Set ℝ} {ts b : ℝ}
    (hf : ContinuousWithinAt f S ts)
    (h : f ts < b) : ∀ᶠ s in 𝓝[S] ts, f s < b :=
  Filter.Tendsto.eventually_lt_const h hf

/-- A strict lower bound at `ts` holds near `ts` by continuity. -/
theorem chain_open_aux_monotone_aux_gt {f : ℝ → ℝ} {S : Set ℝ} {ts b : ℝ}
    (hf : ContinuousWithinAt f S ts)
    (h : b < f ts) : ∀ᶠ s in 𝓝[S] ts, b < f s :=
  Filter.Tendsto.eventually_const_lt h hf

/-- Continuity on `[a, t₁]` gives continuity within `[ts, t₁]` at `ts`. -/
theorem chain_open_aux_monotone_aux_cwa {f : ℝ → ℝ} {a ts t₁ : ℝ} (hf : ContinuousOn f (Icc a t₁))
    (hats : a ≤ ts) (hts : ts ≤ t₁) : ContinuousWithinAt f (Icc ts t₁) ts :=
  (hf ts ⟨hats, hts⟩).mono (Icc_subset_Icc_left hats)

/-- After its ramp, the vorticity amplitude of a layer has derivative `κ ξ_0 Theta`. -/
private theorem chain_open_aux_monotone_aux_ode {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (m : ℕ) (hm : 1 ≤ m)
    (hκ : 0 < κ) (hA4 : 0 < T.Aflat4 m) (τ' : ℝ) (R : RecipeKin κ (T.P m).M (T.bg m τ'))
    (hK : T.IsKinOn m τ' R)
    (hN : 0 < T.N (m - 1)) :
    ∀ t' ∈ Ioo (T.tIn m + (T.N (m - 1))⁻¹) τ',
      HasDerivAt (T.Omega m) (κ * (T.xi m t') 0 * T.Theta m t') t' :=
  fun t' ht' ↦
    (TowerEstimates.TowerData.reduced_amplitude_hasDerivAt T m hm hκ hA4 τ' R hK hN t' ht').2

/-- The clocks of the landed layers do not decrease just after `ts` when their tilts are positive.
-/
theorem chain_open_aux_monotone {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hclass : TowerEstimates.TowerData.ClassFacts T' k ts)
    (hτpos : ∀ m, m + 1 ≤ k → 0 < T'.tauTilt m ts) :
    ∃ ε > 0, ∀ u ∈ Icc ts (ts + ε), u ≤ t₁ → ∀ m, m + 1 ≤ k → T'.clock m ts ≤ T'.clock m u := by
  obtain ⟨C, H, -⟩ := rinputs_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' ts
      hts hrec hclass
  have hκ : 0 < κ := H.prelim_aux_kpos
  have hSR := H.state.1
  obtain ⟨ht, hle, htk, -⟩ := H.prelim_aux_times
  obtain ⟨-, -, -, -, -, -, -, -, -, hsmooth, -, -, -, hkin⟩ := id hrun
  have htk' : T'.t k = T.t k := ht k le_rfl
  have ht0 : 0 ≤ T.t k := by
    rw [← htk', ← hSR.t_zero]; exact hle 0 k (Nat.zero_le _) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k := fun m hm ↦ by
    change T'.t (m - 1) ≤ T.t k
    rw [← htk']; exact hle (m - 1) k (by omega) le_rfl
  obtain ⟨hang, hnz⟩ := H.angles
  have htsI : ts ∈ Icc (T'.t k) ts := ⟨htk, le_rfl⟩
  have hz : ∀ m, m ≤ k → T'.xiN m ts ≠ 0 := fun m hm ↦ (hnz m hm ts htsI).1
  have hzc : ∀ m, m ≤ k → T'.zc m ts ≠ 0 := by
    intro m hm h
    apply hz m hm
    unfold TowerData.zc at h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Fin.isValue, Complex.zero_re, Complex.zero_im] at h0 h1
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hψ := H.durations.2.2.2.2.1
  have hslit : ∀ m, m + 1 ≤ k → T'.zc m ts * (starRingEnd ℂ) (T'.zc (m + 1) ts) ∈
      Complex.slitPlane ∧
      T'.zc m ts * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane := by
    intro m hm
    obtain ⟨hψ0, hψ1⟩ := hψ (m + 1) (by omega) hm
    obtain ⟨-, hδhi, -, -, -, hτhi, -⟩ := hang m hm ts htsI
    constructor
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by rw [map_ne_zero]; exact hzc (m + 1) hm)⟩
      change T'.delta m ts ≠ Real.pi
      intro h; rw [h] at hδhi; nlinarith [Real.pi_gt_three]
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by simp)⟩
      change T'.tauTilt m ts ≠ Real.pi
      intro h; rw [h] at hτhi; nlinarith [Real.pi_gt_three]
  obtain ⟨hc1, hc2, -, -, hGW, -⟩ :=
    chain_open_aux_continuity T k βnext c T' t₁ hrun ts hts hslit ht0 htin
  apply chain_open_aux_monotone_aux_eps
  suffices hfin : ∀ᶠ u in 𝓝[Icc ts t₁] ts, ∀ m, m < k → T'.clock m ts ≤ T'.clock m u by grind
  apply chain_open_aux_monotone_aux_fin
  intro m hmk
  have hm : m + 1 ≤ k := hmk
  have hψm := hψ (m + 1) (by omega) hm
  obtain ⟨-, -, -, -, -, hτhi, -⟩ := hang m hm ts htsI
  have hτlt : T'.tauTilt m ts < 0.312 * T'.psi0 (m + 1) := by nlinarith [hψm.1]
  have htm : T'.t m ≤ ts := (hle m k (by omega) le_rfl).trans htk
  obtain ⟨hΘneg, -, -⟩ := H.feed m (by omega) ts ⟨htm, le_rfl⟩
  obtain ⟨-, hAhi, -⟩ := (H.orr m (by omega)).1 ts htsI
  have hAflat : 0 < T'.Aflat m := hSR.Aflat_pos m (by omega)
  have hAlt : T'.Agrad m ts < Real.exp 0.123 * T'.Aflat m := by
    have h1 := (div_le_iff₀ hAflat).1 hAhi
    have he : Real.exp (0.008 * (1 + 1e-5) + 1e-6) < Real.exp 0.123 :=
      Real.exp_lt_exp.2 (by norm_num)
    nlinarith
  have hxi_pos : 0 < ‖T'.xi m ts‖ := by
    refine norm_pos_iff.2 ?_
    unfold TowerData.xi
    exact smul_ne_zero (TowerEstimates.TowerData.amp_ode_aux_N_pos T' m).ne' (hz m (by omega))
  have hΩc : ContinuousWithinAt (T'.Omega m) (Icc ts t₁) ts :=
    chain_open_aux_monotone_aux_cwa (hc1 m (by omega)).1 hts.1 hts.2
  have hAc : ContinuousWithinAt (T'.Agrad m) (Icc ts t₁) ts :=
    chain_open_aux_monotone_aux_cwa (hc1 m (by omega)).2.1 hts.1 hts.2
  have hxic : ContinuousWithinAt (fun u ↦ ‖T'.xi m u‖) (Icc ts t₁) ts :=
    chain_open_aux_monotone_aux_cwa (hc1 m (by omega)).2.2 hts.1 hts.2
  have hτc : ContinuousWithinAt (T'.tauTilt m) (Icc ts t₁) ts := (hc2 m hm).1
  have hΘc : ContinuousWithinAt (T'.Theta m) (Icc ts t₁) ts := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have heq : T'.Theta 0 = fun _ ↦ T'.base.Theta0 := by funext s; simp [TowerData.Theta]
      rw [heq]; exact continuousWithinAt_const
    · have heq : T'.Theta m = fun s ↦
          TowerData.sgnAmp * (T'.ramp m s * (T'.P m).thetaSeed * T'.growth m s) := by
        funext s; simp [TowerData.Theta, Nat.pos_iff_ne_zero.1 hpos]
      have hramp : Continuous (T'.ramp m) :=
        Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have hG : ContinuousWithinAt (T'.growth m) (Icc ts t₁) ts :=
        chain_open_aux_monotone_aux_cwa (hGW m hpos (by omega)).1 hts.1 hts.2
      rw [heq]
      exact continuousWithinAt_const.mul
          ((hramp.continuousWithinAt.mul continuousWithinAt_const).mul hG)
  have ev1 := chain_open_aux_monotone_aux_gt hxic hxi_pos
  have ev2 := chain_open_aux_monotone_aux_lt hΘc hΘneg
  have ev3 := chain_open_aux_monotone_aux_lt hAc hAlt
  have ev4 := chain_open_aux_monotone_aux_gt hτc (hτpos m hm)
  have ev5 := chain_open_aux_monotone_aux_lt hτc hτlt
  have evI := chain_open_aux_monotone_aux_Icc ((ev1.and ev2).and ((ev3.and ev4).and ev5))
  filter_upwards [evI, self_mem_nhdsWithin] with u hu huI
  have hN : 0 < T'.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T' m
  have hcontΩ : ContinuousOn (T'.Omega m) (Icc ts u) :=
    (hc1 m (by omega)).1.mono (Icc_subset_Icc hts.1 huI.2)
  have hode : ∀ v ∈ Ioo ts u, HasDerivAt (T'.Omega m) (κ * (T'.xi m v) 0 * T'.Theta m v) v := by
    intro v hv
    have hvt₁ : v < t₁ := lt_of_lt_of_le hv.2 huI.2
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hψc0 : ContinuousOn T'.ψ (Icc 0 t₁) := hsmooth.continuousOn
      have hsinc : ContinuousOn (fun τ ↦ Real.sin (T'.ψ τ)) (Icc 0 t₁) :=
        Real.continuous_sin.comp_continuousOn hψc0
      have hΩdef : T'.Omega 0 = fun s ↦ κ * T'.base.A0 * ∫ τ in (0 : ℝ)..s, Real.sin (T'.ψ τ) := by
        rfl
      have hv0 : 0 < v := lt_of_le_of_lt (ht0.trans hts.1) hv.1
      have hint : IntervalIntegrable (fun τ ↦ Real.sin (T'.ψ τ)) MeasureTheory.volume 0 v :=
        (hsinc.mono (Icc_subset_Icc_right hvt₁.le)).intervalIntegrable_of_Icc hv0.le
      have hF : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (T'.ψ τ))
          (Real.sin (T'.ψ v)) v := by
        apply intervalIntegral.integral_hasDerivAt_right hint
        · exact (hsinc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ⟨hv0, hvt₁⟩
        · exact hsinc.continuousAt (Icc_mem_nhds hv0 hvt₁)
      obtain ⟨-, hΘ0, -, hx0⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T' v
      have hN0 := T'.base.N0_pos
      have hval : κ * (T'.xi 0 v) 0 * T'.Theta 0 v = κ * T'.base.A0 * Real.sin (T'.ψ v) := by
        rw [hx0, hΘ0]; field_simp
      rw [hΩdef, hval]
      exact hF.const_mul (κ * T'.base.A0)
    · obtain ⟨R, hK, -⟩ := hkin m hpos (by omega)
      have hA4 : 0 < T'.Aflat4 m := by
        have h1 := (H.bg_aflat_sigma_bounds m hpos (by omega)).1
        nlinarith [hSR.Aflat_pos (m - 1) (by omega)]
      refine chain_open_aux_monotone_aux_ode T' m hpos hκ hA4 t₁ R hK
        (TowerEstimates.TowerData.amp_ode_aux_N_pos T' (m - 1)) v ⟨?_, hvt₁⟩
      have := hSR.ramp_end m hpos (by omega)
      linarith [hv.1]
  have hres := TowerEstimates.TowerData.torque_increment T' m ts u hκ hψm.1.le hN hcontΩ hode
    (fun v hv ↦ by
      obtain ⟨⟨hx, -⟩, ⟨-, hτ0'⟩, hτ1'⟩ := hu v ⟨hv.1.le, hv.2.le⟩
      have hxiN : T'.xiN m v ≠ 0 := by
        intro h; apply (norm_pos_iff.1 hx); unfold TowerData.xi; rw [h, smul_zero]
      refine ⟨hxiN, TowerEstimates.TowerData.RInputs.prelim_aux_phi T' m v hxiN ?_⟩
      rw [abs_of_pos hτ0']; nlinarith [Real.pi_gt_three, hψm.2])
    (fun v hv ↦ (hu v ⟨hv.1.le, hv.2.le⟩).1.2)
    (fun v hv ↦ (hu v ⟨hv.1.le, hv.2.le⟩).2.1.1.le)
    (fun v hv ↦ ⟨(hu v ⟨hv.1.le, hv.2.le⟩).2.1.2.le, (hu v ⟨hv.1.le, hv.2.le⟩).2.2.le⟩)
  have h0 := (hres u ⟨huI.1, le_rfl⟩).1
  obtain ⟨-, hσS2⟩ := H.past.2.1 m hm
  unfold TowerData.clock
  exact div_le_div_of_nonneg_right (by linarith) hσS2.le

/-- A property on `[ts, ts + ε]` holds eventually within `[ts, t₁]` at `ts`. -/
theorem chain_open_aux_ev {P : ℝ → Prop} {ts t₁ : ℝ}
    (h : ∃ ε > 0, ∀ u ∈ Icc ts (ts + ε), u ≤ t₁ → P u) : ∀ᶠ u in 𝓝[Icc ts t₁] ts, P u := by
  obtain ⟨ε, hε, hP⟩ := h
  have hmem : Icc ts (ts + ε) ∈ 𝓝[Icc ts t₁] ts :=
    nhdsWithin_mono ts Icc_subset_Ici_self (Icc_mem_nhdsGE (by linarith))
  filter_upwards [hmem, self_mem_nhdsWithin] with u hu hu'
  exact hP u hu hu'.2

/-- A fact on `[lo, ts]` and on `[ts, s]` holds on `[lo, s]`. -/
theorem chain_open_aux_split {Q : ℝ → Prop} {lo ts s : ℝ} (h1 : ∀ u ∈ Icc lo ts, Q u)
    (h2 : ∀ u ∈ Icc ts s, Q u) : ∀ u ∈ Icc lo s, Q u := fun u hu ↦
  (le_or_gt u ts).elim (fun h ↦ h1 u ⟨hu.1, h⟩) (fun h ↦ h2 u ⟨h.le, hu.2⟩)

/-- Propagators that factor through their one-time values are the identity on the diagonal and
satisfy the cocycle law. -/
theorem chain_open_aux_cocycle {Φ : ℝ → ℝ → (R2 →L[ℝ] R2)} {J : Set ℝ} {t₀ : ℝ}
    (h : ∀ s ∈ J, ∀ t' ∈ J, IsUnit (Φ s t₀) ∧ Φ t' s = (Φ t' t₀).comp (Ring.inverse (Φ s t₀))) :
    (∀ s ∈ J, Φ s s = 1) ∧ ∀ r ∈ J, ∀ s ∈ J, ∀ t' ∈ J, (Φ t' s).comp (Φ s r) = Φ t' r := by
  refine ⟨fun s hs ↦ ?_, fun r hr s hs t' ht' ↦ ?_⟩
  · obtain ⟨hu, he⟩ := h s hs s hs
    rw [he, ← ContinuousLinearMap.mul_def]
    exact Ring.mul_inverse_cancel _ hu
  · obtain ⟨hus, he1⟩ := h s hs t' ht'
    obtain ⟨-, he2⟩ := h r hr s hs
    obtain ⟨-, he3⟩ := h r hr t' ht'
    rw [he1, he2, he3, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, mul_assoc, ← mul_assoc (Ring.inverse _),
        Ring.inverse_mul_cancel _ hus, one_mul]
    exact ContinuousLinearMap.mul_def _ _

/-- Gluing propagator bounds across `ts`: old bounds `B` up to `ts` and new bounds `1.2` near `ts`
give `M ≥ 1.2 B` on the whole square. -/
theorem chain_open_aux_square {Φ : ℝ → ℝ → (R2 →L[ℝ] R2)} {a ts s B M : ℝ}
    (hco : ∀ r ∈ Icc a s, ∀ s' ∈ Icc a s, ∀ t' ∈ Icc a s, (Φ t' s').comp (Φ s' r) = Φ t' r)
    (hts : ts ∈ Icc a s) (hold : ∀ u ∈ Icc a ts, ∀ v ∈ Icc a ts, ‖Φ u v‖ ≤ B) (hB : 0 ≤ B)
    (hBM : 1.2 * B ≤ M) (hM : 1.44 ≤ M) (hnew : ∀ u ∈ Icc ts s, ‖Φ u ts‖ ≤ 1.2 ∧ ‖Φ ts u‖ ≤ 1.2) :
    ∀ u ∈ Icc a s, ∀ v ∈ Icc a s, ‖Φ u v‖ ≤ M := by
  intro u hu v hv
  have htsa : ts ∈ Icc a ts := ⟨hts.1, le_rfl⟩
  rcases le_or_gt u ts with hu' | hu'
  · rcases le_or_gt v ts with hv' | hv'
    · exact (hold u ⟨hu.1, hu'⟩ v ⟨hv.1, hv'⟩).trans (by linarith)
    · rw [← hco v hv ts hts u hu]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖Φ u ts‖ * ‖Φ ts v‖ ≤ B * 1.2 :=
            mul_le_mul (hold u ⟨hu.1, hu'⟩ ts htsa) (hnew v ⟨hv'.le, hv.2⟩).2 (norm_nonneg _) hB
        _ ≤ M := by linarith
  · rcases le_or_gt v ts with hv' | hv'
    · rw [← hco v hv ts hts u hu]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖Φ u ts‖ * ‖Φ ts v‖ ≤ 1.2 * B :=
            mul_le_mul (hnew u ⟨hu'.le, hu.2⟩).1 (hold ts htsa v ⟨hv.1, hv'⟩)
              (norm_nonneg _) (by norm_num)
        _ ≤ M := hBM
    · rw [← hco v hv ts hts u hu]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖Φ u ts‖ * ‖Φ ts v‖ ≤ 1.2 * 1.2 :=
            mul_le_mul (hnew u ⟨hu'.le, hu.2⟩).1 (hnew v ⟨hv'.le, hv.2⟩).2
              (norm_nonneg _) (by norm_num)
        _ ≤ M := by linarith

/-- Gluing the bound `‖Φ u s‖ G s ≤ 1.1 C G u` across `ts` with small new factors near `ts`. -/
theorem chain_open_aux_corner {Φ : ℝ → ℝ → (R2 →L[ℝ] R2)} {G : ℝ → ℝ} {a ts s C : ℝ}
    (hco : ∀ r ∈ Icc a s, ∀ s' ∈ Icc a s, ∀ t' ∈ Icc a s, (Φ t' s').comp (Φ s' r) = Φ t' r)
    (hid : Φ ts ts = 1) (hts : ts ∈ Icc a s) (hG : 0 < G ts)
    (hold : ∀ s' ∈ Icc a ts, ∀ u ∈ Icc s' ts, ‖Φ u s'‖ * G s' ≤ 1.05 * C * G u)
    (hcar : ∀ s' ∈ Icc a ts, ∀ u ∈ Icc s' ts, ‖Φ u s'‖ * G s' ≤ 1.1 * C * G u)
    (hnew : ∀ u ∈ Icc ts s, ‖Φ u ts‖ ≤ 1.01 ∧ ‖Φ ts u‖ ≤ 1.01 ∧
      G u ≤ 1.01 * G ts ∧ G ts ≤ 1.01 * G u) :
    ∀ s' ∈ Icc a s, ∀ u ∈ Icc s' s, ‖Φ u s'‖ * G s' ≤ 1.1 * C * G u := by
  have hC : 1 ≤ 1.05 * C := by
    have h := hold ts ⟨hts.1, le_rfl⟩ ts ⟨le_rfl, le_rfl⟩
    rw [hid, norm_one, one_mul] at h
    nlinarith
  have hC0 : 0 ≤ C := by linarith
  intro s' hs' u hu
  rcases le_or_gt u ts with hu' | hu'
  · exact hcar s' ⟨hs'.1, hu.1.trans hu'⟩ u ⟨hu.1, hu'⟩
  have huI : u ∈ Icc ts s := ⟨hu'.le, hu.2⟩
  have huJ : u ∈ Icc a s := ⟨hts.1.trans hu'.le, hu.2⟩
  obtain ⟨hn1, -, -, hg2⟩ := hnew u huI
  have hGu : 0 < G u := by nlinarith
  have hk1 := mul_le_mul_of_nonneg_left hg2 hC0
  have hk2 := mul_nonneg (sub_nonneg.2 hC) hGu.le
  rcases le_or_gt s' ts with hs'' | hs''
  · rcases le_or_gt 0 (G s') with hGs | hGs
    · rw [← hco s' hs' ts hts u huJ]
      have h1 := hold s' ⟨hs'.1, hs''⟩ ts ⟨hs'', le_rfl⟩
      calc ‖(Φ u ts).comp (Φ ts s')‖ * G s' ≤ ‖Φ u ts‖ * ‖Φ ts s'‖ * G s' :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hGs
        _ = ‖Φ u ts‖ * (‖Φ ts s'‖ * G s') := by ring
        _ ≤ 1.01 * (1.05 * C * G ts) :=
            mul_le_mul hn1 h1 (mul_nonneg (norm_nonneg _) hGs) (by norm_num)
        _ ≤ 1.1 * C * G u := by nlinarith
    · nlinarith [norm_nonneg (Φ u s'), mul_nonneg hC0 hGu.le]
  · have hs'I : s' ∈ Icc ts s := ⟨hs''.le, hs'.2⟩
    obtain ⟨-, hn2, hg3, hg4⟩ := hnew s' hs'I
    have hGs' : 0 ≤ G s' := by nlinarith
    rw [← hco s' hs' ts hts u huJ]
    calc ‖(Φ u ts).comp (Φ ts s')‖ * G s' ≤ ‖Φ u ts‖ * ‖Φ ts s'‖ * G s' :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hGs'
      _ ≤ 1.01 * 1.01 * (1.01 * G ts) :=
          mul_le_mul (mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)) hg3 hGs' (by norm_num)
      _ ≤ 1.1 * C * G u := by nlinarith

end Tower
end BoussinesqBlowup
