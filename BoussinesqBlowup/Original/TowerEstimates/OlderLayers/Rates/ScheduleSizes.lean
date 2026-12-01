/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Layer.RecipeKinExists
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.CovectorRates

/-!
# Rates along a partial run and the schedule sizes

Differentiates the amplitudes, wave vectors and angles of the tower along a partial run
(`amp_ode`, `xiN_transport`, `angle_rates`, `logAgrad_hasDeriv`), with the fan bookkeeping
`fan_bookkeeping` and the traceless site gradients `site_gradients_traceless`. A reduced state
follows a schedule (`schedule_prefix`, `aflat_chain`), whose sizes are proved in `schedule_sizes`.
It ends with the turning rates of consecutive unit covectors (`consec_rate_identity`,
`consec_classM_bounds`).
-/

public section

noncomputable section
open Real Set MeasureTheory Finset
namespace BoussinesqBlowup
namespace TowerEstimates
open Layer Tower

/-- For two vectors with angles in `(0, π)`, the relative angle `arg (v w̄)` is the difference of
the angles, and `det(ŵ, v̂)` and `v̂ · ŵ` are its sine and cosine. -/
theorem relAngle_eq_sub (v w : R2) (hv : v ≠ 0) (hw : w ≠ 0)
    (hφ : Complex.arg ⟨v 0, v 1⟩ ∈ Ioo 0 Real.pi) (hφ' : Complex.arg ⟨w 0, w 1⟩ ∈ Ioo 0 Real.pi) :
    Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) ⟨w 0, w 1⟩) = Complex.arg ⟨v 0, v 1⟩ -
      Complex.arg ⟨w 0, w 1⟩ ∧
    det2 (unitVec w) (unitVec v) = Real.sin (Complex.arg ⟨v 0, v 1⟩ - Complex.arg ⟨w 0, w 1⟩) ∧
    inner ℝ (unitVec v) (unitVec w) =
      Real.cos (Complex.arg ⟨v 0, v 1⟩ - Complex.arg ⟨w 0, w 1⟩) := by
  have hz0 := lab_angle_of_tilt_aux_ne v hv
  have hw0 := lab_angle_of_tilt_aux_ne w hw
  obtain ⟨hv0, hv1⟩ := relAngle_eq_sub_aux_unit v hv
  obtain ⟨hw0', hw1'⟩ := relAngle_eq_sub_aux_unit w hw
  set z : ℂ := ⟨v 0, v 1⟩
  set y : ℂ := ⟨w 0, w 1⟩
  refine ⟨?_, ?_, ?_⟩
  · have hconj : Complex.arg ((starRingEnd ℂ) y) = -Complex.arg y := by
      rw [Complex.arg_conj, ite_eq_right (ne_of_lt hφ'.2)]
    have hc0 : (starRingEnd ℂ) y ≠ 0 := (map_ne_zero _).2 hw0
    have h := (Complex.arg_mul_eq_add_arg_iff hz0 hc0).2
      ⟨by rw [hconj]; linarith [hφ.1, hφ'.2], by rw [hconj]; linarith [hφ.2, hφ'.1]⟩
    rw [h, hconj]; ring
  · unfold det2
    rw [hv0, hv1, hw0', hw1', Real.sin_sub]; ring
  · rw [inner_coord, hv0, hv1, hw0', hw1', Real.cos_sub]

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- What a partial run pins down: agreement with the tower up to `k`, the steering constant of the
child, the time order, smoothness of the stirrer angle with derivatives at the ends, the amplitude
at the manoeuvre, and kinematic recipes for the layers. -/
theorem isPartialRun_pins (T₀ T : Tower.TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (h : Tower.IsPartialRun T₀ T k c βnext t₁) :
    T₀.AgreesUpTo T k ∧ (T.P (k + 1)).steer = T₀.steerSched (k + 1) ∧ T₀.t k ≤ t₁ ∧
      T₀.t k < T.manStart (k + 1) ∧
      (ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T.ψ (Icc 0 t₁) ∧ DifferentiableAt ℝ T.ψ (T₀.t k) ∧
        DifferentiableAt ℝ T.ψ t₁) ∧
      (T.manStart (k + 1) ≤ t₁ → (T.P (k + 1)).aPrev = T.frakAman k) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → ∃ R : RecipeKin κ (T.P m).M (T.bg m t₁), T.IsKinOn m t₁ R) := by
  obtain ⟨hagree, -, hsteer, htk, hms, -, -, -, -, hsmooth, hends, -, hman, hkin⟩ := h
  exact ⟨hagree, hsteer, htk, hms, ⟨hsmooth, hends.1, hends.2.1⟩, fun h ↦ (hman h).1,
    fun m hm1 hm ↦ let ⟨R, hR, _⟩ := hkin m hm1 hm; ⟨R, hR⟩⟩

/-- The stored unit-frequency wave vector of a layer is that of its recipe. -/
theorem xiN_eq_recipe (T : Tower.TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) :
    ∀ t' ∈ Icc (T.tIn m) τ', T.xiN m t' = Layer.xiN R.Xt t' := by
  intro t' ht'
  have hm0 : m ≠ 0 := by omega
  have hX : Analysis.Poly.eval (R.Xt t') = T.X m t' := by
    funext x; exact hK.X_eq t' ht' x
  rw [Tower.TowerData.xiN, ite_eq_right hm0, Layer.xiN, reduced_amplitude_exact_aux_linVec, hX]

/-- With a well-formed background, the wave vectors `xiN m` and `xi m` of a layer are dual
transported by the site gradient `Dlt m`, and `xiN m` never vanishes. -/
theorem xiN_transport (T : Tower.TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) (hwf : (T.bg m τ').WellFormed) :
    IsDualTransported (fun u ↦ T.Dlt m u) (Icc (T.tIn m) τ') (T.xiN m) ∧
    IsDualTransported (fun u ↦ T.Dlt m u) (Icc (T.tIn m) τ') (T.xi m) ∧
    ∀ u ∈ Icc (T.tIn m) τ', T.xiN m u ≠ 0 := by
  have hM : 1 ≤ (T.P m).M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := (T.P m).β_pos; positivity)
  have hIcc : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
  have heq := xiN_eq_recipe T m hm τ' R hK
  have hD : ∀ u ∈ Icc (T.tIn m) τ', (T.bg m τ').D u = T.Dlt m u := by
    intro u hu
    simp only [Tower.TowerData.Dlt, Background.D, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have h1 : IsDualTransported (fun u ↦ T.Dlt m u) (Icc (T.tIn m) τ') (T.xiN m) := by
    intro u hu
    have h := Layer.hasDerivWithinAt_xiN (T.bg m τ') hwf (T.P m).M hM R.Xt R.phase u (hIcc ▸ hu)
    rw [hIcc, hD u hu, ← heq u hu] at h
    exact h.congr_of_mem (fun y hy ↦ heq y hy) hu
  refine ⟨h1, ?_, ?_⟩
  · intro u hu
    have h := (h1 u hu).const_smul (T.N m)
    have hfun : (T.N m • T.xiN m) = T.xi m := by funext y; rfl
    rw [hfun] at h
    refine h.congr_deriv ?_
    simp only [Tower.TowerData.xi, map_smul, smul_neg]
  · intro u hu
    rw [heq u hu]
    exact Layer.xiN_ne_zero_of_transported (T.bg m τ') hwf (T.P m).M hM R.Xt R.phase u (hIcc ▸ hu)

/-- The base wave vector turns with the stirrer: its derivative is `ψ' (xiN 0)^⊥`, which is the dual
transport by `ψ' J`, and it has unit length. -/
theorem xiN_base_hasDeriv (T : Tower.TowerData κ Pr) {S : Set ℝ} {t' ψ' : ℝ}
    (hψ : HasDerivWithinAt T.ψ ψ' S t') :
    HasDerivWithinAt (T.xiN 0) (ψ' • perp (T.xiN 0 t')) S t' ∧
      ψ' • perp (T.xiN 0 t') = -(ContinuousLinearMap.adjoint (ψ' • Jop) (T.xiN 0 t')) ∧
      ‖T.xiN 0 t'‖ = 1 := by
  have hfun : T.xiN 0 = fun s ↦ (-(Real.sin (T.ψ s))) • e 0 + (Real.cos (T.ψ s)) • e 1 := by rfl
  have h0 : T.xiN 0 t' = frameE2 (T.ψ t') := by simp [Tower.TowerData.xiN]
  refine ⟨?_, ?_, ?_⟩
  · have hd : HasDerivWithinAt (fun s ↦ (-(Real.sin (T.ψ s))) • e 0 + (Real.cos (T.ψ s)) • e 1)
        ((-(Real.cos (T.ψ t') * ψ')) • e 0 + (-(Real.sin (T.ψ t')) * ψ') • e 1) S t' :=
      (hψ.sin.neg.smul_const (e 0)).add (hψ.cos.smul_const (e 1))
    rw [hfun]
    refine hd.congr_deriv ?_
    ext i
    fin_cases i <;> simp [perp, e] <;> ring
  · rw [h0]
    ext i
    fin_cases i <;>
      simp [Tower.frame2D_facts_aux_adjoint_coord, classM_rates_J_aux, perp, frameE2, e]
  · rw [h0]; exact siteJets_base_aux_norm_frameE2 _

/-- Every frequency of a tower is positive. -/
theorem amp_ode_aux_N_pos (T : Tower.TowerData κ Pr) (j : ℕ) : 0 < T.N j := by
  unfold Tower.TowerData.N
  split
  · exact T.base.N0_pos
  · exact Real.exp_pos _

/-- The amplitudes of layer `m` and its kinematic coefficients are continuous, and after the ramp
they solve `Θ' = -(ξ^⊥ · G) Ω / |ξ|^2` and `Ω' = κ ξ₀ Θ`. -/
theorem amp_ode (T : Tower.TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (hκ : 0 < κ)
    (hA4 : 0 < T.Aflat4 m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) (hwf : (T.bg m τ').WellFormed) :
    ContinuousOn (T.Theta m) (Icc (T.tIn m) τ') ∧ ContinuousOn (T.Omega m) (Icc (T.tIn m) τ') ∧
    ContinuousOn R.a (Icc (T.tIn m) τ') ∧ ContinuousOn R.b (Icc (T.tIn m) τ') ∧
    ∀ t' ∈ Ioo (T.tIn m + (T.N (m - 1))⁻¹) τ',
      HasDerivAt (T.Theta m) (-(inner ℝ (perp (T.xi m t')) (T.Glt m t')) /
        ‖T.xi m t'‖ ^ 2 * T.Omega m t') t' ∧
      HasDerivAt (T.Omega m) (κ * (T.xi m t') 0 * T.Theta m t') t' := by
  have hm0 : m ≠ 0 := by omega
  have hIcc : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
  have hτ : T.tIn m < τ' := hwf.tIn_lt
  have hsJ : T.tIn m ∈ Icc (T.tIn m) τ' := ⟨le_rfl, hτ.le⟩
  have hRhat : ∀ (v : R2) (i : Fin 2),
      ContinuousOn (fun t' ↦ T.Rhat m t' (T.tIn m) v i) (Icc (T.tIn m) τ') := by
    intro v i
    have hc : ContinuousOn (fun t' ↦ R.Rhat t' (T.tIn m)) (Icc (T.tIn m) τ') := fun t' ht' ↦
      (R.prop.eqn (T.tIn m) (hIcc ▸ hsJ) t' (hIcc ▸ ht')).continuousWithinAt
    have hc2 : ContinuousOn (fun t' ↦ R.Rhat t' (T.tIn m) v i) (Icc (T.tIn m) τ') :=
      (PiLp.continuous_apply 2 _ i).comp_continuousOn (hc.clm_apply continuousOn_const)
    exact hc2.congr fun t' ht' ↦ by simp only [hK.Rhat_eq (T.tIn m) hsJ t' ht']
  have hramp : Continuous (T.ramp m) := by
    unfold Tower.TowerData.ramp
    exact Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hΘ : ContinuousOn (T.Theta m) (Icc (T.tIn m) τ') := by
    have hfun : T.Theta m = fun t' ↦
        Tower.TowerData.sgnAmp * (T.ramp m t' * (T.P m).thetaSeed * T.growth m t') := by
      funext t'; simp only [Tower.TowerData.Theta, ite_eq_right hm0]
    rw [hfun]
    exact continuousOn_const.mul ((hramp.continuousOn.mul continuousOn_const).mul (hRhat (e 0) 0))
  have hΩ : ContinuousOn (T.Omega m) (Icc (T.tIn m) τ') := by
    have hfun : T.Omega m =
        fun t' ↦ Tower.TowerData.sgnAmp *
          (T.nu m * (T.ramp m t' * (T.P m).thetaSeed * T.whatD m t')) := by
      funext t'; simp only [Tower.TowerData.Omega, ite_eq_right hm0]
    rw [hfun]
    exact continuousOn_const.mul (continuousOn_const.mul
      ((hramp.continuousOn.mul continuousOn_const).mul (hRhat (e 0) 1)))
  have hM : 1 ≤ (T.P m).M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := (T.P m).β_pos; positivity)
  have hxic : ContinuousOn (fun t ↦ Layer.xiN R.Xt t) (Icc (T.tIn m) τ') := by
    have h := Layer.xiN_continuousOn_of_transported (T.bg m τ') hwf (T.P m).M R.Xt R.phase
    rw [hIcc] at h; exact h
  have hb : ContinuousOn R.b (Icc (T.tIn m) τ') := by
    have hfun : R.b = fun t ↦ Layer.xiN R.Xt t 0 := rfl
    rw [hfun]; exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn hxic
  have ha : ContinuousOn R.a (Icc (T.tIn m) τ') := by
    have hfun : R.a = fun t ↦ Layer.aCoef (T.bg m τ') R.Xt t := rfl
    rw [hfun]
    have hG : ContinuousOn (fun t ↦ (T.bg m τ').G t) (Icc (T.tIn m) τ') := by
      have h := Layer.background_G_continuousOn (T.bg m τ') hwf
      rw [hIcc] at h; exact h
    have hnum : ContinuousOn (fun t ↦ -(inner ℝ (perp (Layer.xiN R.Xt t)) ((T.bg m τ').G t)))
        (Icc (T.tIn m) τ') :=
      ((Tower.frame2D_facts_aux_perp_continuous.comp_continuousOn hxic).inner hG).neg
    by_cases hA : (T.bg m τ').Aflat = 0
    · have : (fun t ↦ Layer.aCoef (T.bg m τ') R.Xt t) = fun _ ↦ 0 := by
        funext t; unfold Layer.aCoef; rw [hA, mul_zero, div_zero]
      rw [this]; exact continuousOn_const
    · refine hnum.div ((hxic.norm.pow 2).mul continuousOn_const) ?_
      intro t ht
      exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2
        (Layer.xiN_ne_zero_of_transported (T.bg m τ') hwf (T.P m).M hM R.Xt
          R.phase t (hIcc ▸ ht)))) hA
  refine ⟨hΘ, hΩ, ha, hb, ?_⟩
  have hxi : ∀ t' ∈ Icc (T.tIn m) τ', T.xi m t' ≠ 0 := by
    intro t' ht'
    have h := (xiN_transport T m hm τ' R hK hwf).2.2 t' ht'
    simp only [Tower.TowerData.xi]
    exact smul_ne_zero (amp_ode_aux_N_pos T m).ne' h
  exact reduced_amplitude_exact T m hm hκ hA4 τ' R hK (amp_ode_aux_N_pos T (m - 1)) hxi

/-- The reduced quantities of a layer realised by a recipe are continuous on its life: wave vectors,
their norm, the gradient amplitude, `Θ`, `Ω` and the flow. -/
theorem reduced_continuity (T : Tower.TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (hκ : 0 < κ)
    (hA4 : 0 < T.Aflat4 m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) (hwf : (T.bg m τ').WellFormed) :
    ContinuousOn (T.xiN m) (Icc (T.tIn m) τ') ∧
    ContinuousOn (fun u ↦ ‖T.xi m u‖) (Icc (T.tIn m) τ') ∧
    ContinuousOn (T.Agrad m) (Icc (T.tIn m) τ') ∧ ContinuousOn (T.Theta m) (Icc (T.tIn m) τ') ∧
    ContinuousOn (T.Omega m) (Icc (T.tIn m) τ') ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T.Phi m p.1 p.2) (Icc (T.tIn m) τ' ×ˢ Icc (T.tIn m) τ') := by
  have hIcc : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
  obtain ⟨hT, -, -⟩ := xiN_transport T m hm τ' R hK hwf
  obtain ⟨hΘ, hΩ, -⟩ := amp_ode T m hm hκ hA4 τ' R hK hwf
  have hξ : ContinuousOn (T.xiN m) (Icc (T.tIn m) τ') := fun u hu ↦ (hT u hu).continuousWithinAt
  have hnorm : ContinuousOn (fun u ↦ ‖T.xi m u‖) (Icc (T.tIn m) τ') := by
    have h : ContinuousOn (T.xi m) (Icc (T.tIn m) τ') := by
      have hfun : T.xi m = fun u ↦ T.N m • T.xiN m u := rfl
      rw [hfun]; exact (continuousOn_const (c := T.N m)).smul hξ
    exact h.norm
  have hA : ContinuousOn (T.Agrad m) (Icc (T.tIn m) τ') := by
    have hfun : T.Agrad m = fun u ↦ |T.Theta m u| * ‖T.xi m u‖ := rfl
    rw [hfun]
    exact (continuous_abs.comp_continuousOn hΘ).mul hnorm
  refine ⟨hξ, hnorm, hA, hΘ, hΩ, ?_⟩
  have hD : ContinuousOn (fun t ↦ (T.bg m τ').D t) (Icc (T.tIn m) τ') := by
    have h := Layer.continuousOn_D (T.bg m τ') hwf
    rw [hIcc] at h; exact h
  have hflow : IsLinPropagator (fun t ↦ (T.bg m τ').D t) (Icc (T.tIn m) τ') R.Phi := by
    have h := R.flow; rw [hIcc] at h; exact h
  have hj := Layer.linPropagator_jointly_continuous _ _ _ hD R.Phi hflow
  refine hj.congr fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := Set.mem_prod.1 hp
  simp only [hK.Phi_eq p.2 h2 p.1 h1]

/-- `arg z = arg (z w̄) + arg w` when the right side lies in `(-π, π]`. -/
theorem fan_bookkeeping_aux_arg (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hmem : Complex.arg (z * (starRingEnd ℂ) w) + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg z = Complex.arg (z * (starRingEnd ℂ) w) + Complex.arg w := by
  have hcw0 : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hw
  have hzw : z * (starRingEnd ℂ) w ≠ 0 := mul_ne_zero hz hcw0
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
  have hn' : (Complex.normSq w : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcw : (starRingEnd ℂ) w * w = (Complex.normSq w : ℂ) := by rw [mul_comm, Complex.mul_conj]
  have hid : z * (starRingEnd ℂ) w * w * (((Complex.normSq w)⁻¹ : ℝ) : ℂ) = z := by
    rw [mul_assoc z, hcw]; push_cast; field_simp
  calc Complex.arg z = Complex.arg
        (z * (starRingEnd ℂ) w * w * (((Complex.normSq w)⁻¹ : ℝ) : ℂ)) := by rw [hid]
    _ = Complex.arg (z * (starRingEnd ℂ) w * w) := Complex.arg_mul_real (inv_pos.2 hn) _
    _ = Complex.arg (z * (starRingEnd ℂ) w) + Complex.arg w :=
      (Complex.arg_mul_eq_add_arg_iff hzw hw).2 hmem

/-- The angle bookkeeping of the fan. If the newest tilt is at most `0.02`, the relative angles are
positive and bounded by `d j`, and the tails of the `d j` sum to at most `0.02`, then every angle
lies in `(0, π)`, is `τ + π/2`, and differs from the newest by the sum of the relative angles in
between. -/
theorem fan_bookkeeping (T : Tower.TowerData κ Pr) (k : ℕ) (u : ℝ) (d : ℕ → ℝ)
    (h0 : ∀ i, i ≤ k → T.xiN i u ≠ 0)
    (hτk : |T.tauTilt k u| ≤ 0.02) (hδ : ∀ j, j < k → 0 < T.delta j u ∧ T.delta j u ≤ d j)
    (hsum : ∀ m, m ≤ k → ∑ j ∈ Finset.Ico m k, d j ≤ 0.02) :
    ∀ m, m ≤ k → T.phiAng m u ∈ Ioo 0 Real.pi ∧
      T.phiAng m u = T.phiAng k u + ∑ j ∈ Finset.Ico m k, T.delta j u ∧
      T.tauTilt m u = T.tauTilt k u + ∑ j ∈ Finset.Ico m k, T.delta j u ∧
      T.phiAng m u = T.tauTilt m u + Real.pi / 2 := by
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hz : ∀ i, i ≤ k → T.zc i u ≠ 0 := fun i hi ↦ lab_angle_of_tilt_aux_ne (T.xiN i u) (h0 i hi)
  have hφk : T.phiAng k u = T.tauTilt k u + Real.pi / 2 :=
    (lab_angle_of_tilt (T.xiN k u) (h0 k le_rfl)
      (by change |T.tauTilt k u| < Real.pi / 2; linarith)).1
  obtain ⟨hτk1, hτk2⟩ := abs_le.1 hτk
  have hS_le : ∀ m, m ≤ k → ∑ j ∈ Finset.Ico m k, T.delta j u ≤ 0.02 := fun m hm ↦
    (Finset.sum_le_sum fun j hj ↦ (hδ j (Finset.mem_Ico.1 hj).2).2).trans (hsum m hm)
  have hS_nn : ∀ m, 0 ≤ ∑ j ∈ Finset.Ico m k, T.delta j u := fun m ↦
    Finset.sum_nonneg fun j hj ↦ (hδ j (Finset.mem_Ico.1 hj).2).1.le
  have main : ∀ n m, m + n = k →
      T.phiAng m u = T.phiAng k u + ∑ j ∈ Finset.Ico m k, T.delta j u ∧
      T.phiAng m u ∈ Ioo 0 Real.pi := by
    intro n
    induction n with
    | zero =>
      intro m hmk
      rw [add_zero] at hmk
      subst hmk
      refine ⟨by simp, ?_, ?_⟩ <;> · rw [hφk]; linarith
    | succ n ih =>
      intro m hmk
      have hmk' : m < k := by omega
      obtain ⟨ih1, _⟩ := ih (m + 1) (by omega)
      have hδm := hδ m hmk'
      have hsplit : ∑ j ∈ Finset.Ico m k, T.delta j u =
          T.delta m u + ∑ j ∈ Finset.Ico (m + 1) k, T.delta j u :=
        Finset.sum_eq_sum_Ico_succ_bot hmk' _
      have hle := hS_le m hmk'.le
      have hmem : T.delta m u + T.phiAng (m + 1) u ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor <;> linarith only [ih1, hφk, hsplit, hle, hS_nn m, hτk1, hτk2, hπ]
      have harg : T.phiAng m u = T.delta m u + T.phiAng (m + 1) u :=
        fan_bookkeeping_aux_arg (T.zc m u) (T.zc (m + 1) u) (hz m hmk'.le)
          (hz (m + 1) (by omega)) hmem
      have heq : T.phiAng m u = T.phiAng k u + ∑ j ∈ Finset.Ico m k, T.delta j u := by linarith
      refine ⟨heq, ?_, ?_⟩
      · rw [heq, hφk]; linarith [hS_nn m]
      · rw [heq, hφk]; linarith
  intro m hm
  obtain ⟨h1, h2⟩ := main (k - m) m (by omega)
  have hgt : -(Real.pi / 2) < T.phiAng m u := by linarith [h2.1, Real.pi_pos]
  have hτm : T.tauTilt m u = T.phiAng m u - Real.pi / 2 :=
    (tilt_geometry (T.xiN m u) (h0 m hm)).2.2 hgt
  refine ⟨h2, h1, ?_, by linarith⟩
  rw [hτm, h1, hφk]; ring

/-- The complex wave vector `zc m` is nonzero where `xiN m` is. -/
theorem angle_rates_aux_zc_ne (T : Tower.TowerData κ Pr) (m : ℕ) (u : ℝ) (h0 : T.xiN m u ≠ 0) :
    T.zc m u ≠ 0 := by
  intro hz
  apply h0
  have h := Complex.ext_iff.1 hz
  simp only [Tower.TowerData.zc, Complex.zero_re, Complex.zero_im] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- Rates of the relative angle `δ_m` and of the tilt `τ_m` for wave vectors transported by `B` and
`B'`: `δ_m' = -ξ̂ · B ξ̂^⊥ + ξ̂' · B' ξ̂'^⊥` and `τ_m' = -ξ̂ · B ξ̂^⊥`. -/
theorem angle_rates (T : Tower.TowerData κ Pr) (m : ℕ) {S : Set ℝ} {u : ℝ} {B B' : R2 →L[ℝ] R2}
    (h : HasDerivWithinAt (T.xiN m) (-(ContinuousLinearMap.adjoint B (T.xiN m u))) S u)
    (h' : HasDerivWithinAt (T.xiN (m + 1))
      (-(ContinuousLinearMap.adjoint B' (T.xiN (m + 1) u))) S u)
    (h0 : T.xiN m u ≠ 0) (h0' : T.xiN (m + 1) u ≠ 0) :
    (T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u) ∈ Complex.slitPlane →
      HasDerivWithinAt (T.delta m)
        (-inner ℝ (unitVec (T.xiN m u)) (B (perp (unitVec (T.xiN m u)))) +
          inner ℝ (unitVec (T.xiN (m + 1) u)) (B' (perp (unitVec (T.xiN (m + 1) u))))) S u) ∧
    (T.zc m u * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane →
      HasDerivWithinAt (T.tauTilt m)
        (-inner ℝ (unitVec (T.xiN m u)) (B (perp (unitVec (T.xiN m u))))) S u) := by
  have hz : HasDerivWithinAt (T.zc m)
      (⟨(-(ContinuousLinearMap.adjoint B (T.xiN m u))) 0,
        (-(ContinuousLinearMap.adjoint B (T.xiN m u))) 1⟩ : ℂ)
      S u := argRate_mk_hasDerivWithinAt h
  have hw : HasDerivWithinAt (T.zc (m + 1))
      (⟨(-(ContinuousLinearMap.adjoint B' (T.xiN (m + 1) u))) 0,
        (-(ContinuousLinearMap.adjoint B' (T.xiN (m + 1) u))) 1⟩ : ℂ) S
          u := argRate_mk_hasDerivWithinAt h'
  have hz0 := angle_rates_aux_zc_ne T m u h0
  have hw0 := angle_rates_aux_zc_ne T (m + 1) u h0'
  have him := (covector_rates h h0).2.1
  have him' := (covector_rates h' h0').2.1
  constructor
  · intro hs
    have hd := argRate_mul_conj_hasDerivWithinAt hz hw hs
    unfold Tower.TowerData.delta
    refine hd.congr_deriv ?_
    simp only [Tower.TowerData.zc] at him him' ⊢
    rw [him, him']
    ring
  · intro hs
    have hI : HasDerivWithinAt (fun _ : ℝ ↦ Complex.I) 0 S u := hasDerivWithinAt_const _ _ _
    have hd := argRate_mul_conj_hasDerivWithinAt hz hI hs
    unfold Tower.TowerData.tauTilt
    refine hd.congr_deriv ?_
    simp only [Tower.TowerData.zc] at him ⊢
    rw [him, zero_div, Complex.zero_im, sub_zero]

/-- Scaling by a positive number does not change the unit vector. -/
theorem logAgrad_hasDeriv_aux_unitVec_smul (c : ℝ) (hc : 0 < c) (v : R2) :
    unitVec (c • v) = unitVec v := by
  by_cases hv : v = 0
  · simp [unitVec, hv]
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    unfold unitVec
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1
    field_simp

/-- `log A_m = log |Θ_m| + log |ξ_m|` has derivative `Θ' / Θ - ξ̂ · B ξ̂` when `ξ` is transported by
`B`. -/
theorem logAgrad_hasDeriv (T : Tower.TowerData κ Pr) (m : ℕ) {S : Set ℝ} {u θ' : ℝ}
    {B : R2 →L[ℝ] R2}
    (hξ : HasDerivWithinAt (T.xiN m) (-(ContinuousLinearMap.adjoint B (T.xiN m u))) S u)
    (hΘ : HasDerivWithinAt (T.Theta m) θ' S u) (h0 : T.xiN m u ≠ 0) (hΘ0 : T.Theta m u ≠ 0)
    (hN : 0 < T.N m) :
    HasDerivWithinAt (fun s ↦ Real.log (T.Agrad m s))
      (θ' / T.Theta m u - inner ℝ (unitVec (T.xi m u)) (B (unitVec (T.xi m u)))) S u := by
  have hexp : ∀ s, T.Theta m s ≠ 0 → T.xiN m s ≠ 0 →
      Real.log (T.Agrad m s) = Real.log (T.Theta m s) +
        (Real.log (T.N m) + Real.log ‖T.xiN m s‖) := by
    intro s hs hx
    have hxn : ‖T.xiN m s‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h1 : T.Agrad m s = |T.Theta m s| * (T.N m * ‖T.xiN m s‖) := by
      simp only [Tower.TowerData.Agrad, Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hN.le]
    rw [h1, Real.log_mul (abs_ne_zero.2 hs) (mul_ne_zero hN.ne' hxn), Real.log_abs,
      Real.log_mul hN.ne' hxn]
  have hevΘ : ∀ᶠ s in nhdsWithin u S, T.Theta m s ≠ 0 := hΘ.continuousWithinAt.eventually_ne hΘ0
  have hevξ : ∀ᶠ s in nhdsWithin u S, T.xiN m s ≠ 0 := hξ.continuousWithinAt.eventually_ne h0
  have hev : (fun s ↦ Real.log (T.Agrad m s)) =ᶠ[nhdsWithin u S]
      fun s ↦ Real.log (T.Theta m s) + (Real.log (T.N m) + Real.log ‖T.xiN m s‖) := by
    filter_upwards [hevΘ, hevξ] with s hs hx using hexp s hs hx
  have hsum : HasDerivWithinAt (fun s ↦
      Real.log (T.Theta m s) + (Real.log (T.N m) + Real.log ‖T.xiN m s‖))
      (θ' / T.Theta m u + -inner ℝ (unitVec (T.xiN m u)) (B (unitVec (T.xiN m u)))) S u :=
    (hΘ.log hΘ0).add (((covector_rates hξ h0).1).const_add (Real.log (T.N m)))
  have h := hsum.congr_of_eventuallyEq hev (hexp u hΘ0 h0)
  refine h.congr_deriv ?_
  have hu : unitVec (T.xi m u) = unitVec (T.xiN m u) := logAgrad_hasDeriv_aux_unitVec_smul _ hN _
  rw [hu]; ring

/-- With a well-formed background, the site gradient of layer `n` is the derivative of the
background velocity at the origin, the velocity is smooth, the gradient has trace zero and is
continuous in time. -/
theorem site_gradients_traceless_aux (T : Tower.TowerData κ Pr) (n : ℕ) (τ' : ℝ)
    (hwf : (T.bg n τ').WellFormed) :
    (∀ u ∈ Icc (T.tIn n) τ', T.Dlt n u = fderiv ℝ (T.Ult n u) 0 ∧ ContDiff ℝ (⊤ : ℕ∞) (T.Ult n u) ∧
      tr2 (T.Dlt n u) = 0) ∧
    ContinuousOn (fun u ↦ T.Dlt n u) (Icc (T.tIn n) τ') := by
  have hIcc : Icc (T.bg n τ').tIn (T.bg n τ').τ = Icc (T.tIn n) τ' := rfl
  have hUeq : ∀ u ∈ Icc (T.tIn n) τ', (T.bg n τ').U u = T.Ult n u := fun u hu ↦ by
    funext x; change T.Ult n (min u τ') x = _; rw [min_eq_left hu.2]
  have hD : ∀ u ∈ Icc (T.tIn n) τ', (T.bg n τ').D u = T.Dlt n u := fun u hu ↦ by
    simp only [Tower.TowerData.Dlt, Background.D, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have hDm : ∀ u ∈ Icc (T.tIn n) τ', T.Dlt n u = fderiv ℝ (T.Ult n u) 0 := fun u hu ↦ by
    rw [← hD u hu]; change fderiv ℝ ((T.bg n τ').U u) 0 = _; rw [hUeq u hu]
  have hsm : ∀ u ∈ Icc (T.tIn n) τ', ContDiff ℝ (⊤ : ℕ∞) (T.Ult n u) := fun u hu ↦ by
    have h := Layer.contDiff_U (T.bg n τ') hwf u (hIcc ▸ hu)
    rwa [hUeq u hu] at h
  have htrdiv : ∀ (U : R2 → R2), DifferentiableAt ℝ U 0 → tr2 (fderiv ℝ U 0) = div2 U 0 := by
    intro U hU
    have hc : ∀ j : Fin 2, fderiv ℝ (fun y ↦ U y j) 0 =
        (EuclideanSpace.proj j).comp (fderiv ℝ U 0) := by
      intro j
      have : (fun y ↦ U y j) = (EuclideanSpace.proj j) ∘ U := rfl
      rw [this]; exact ((EuclideanSpace.proj j).hasFDerivAt.comp 0 hU.hasFDerivAt).fderiv
    unfold tr2 div2 pd
    rw [hc 0, hc 1]; rfl
  refine ⟨fun u hu ↦ ⟨hDm u hu, hsm u hu, ?_⟩, ?_⟩
  · rw [hDm u hu, htrdiv _ ((hsm u hu).differentiable (by simp) 0)]
    have h := hwf.divFree u (hIcc ▸ hu) 0
    rwa [hUeq u hu] at h
  · have hsmU : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × R2 ↦ (T.bg n τ').U z.1 z.2) (Icc (T.tIn n) τ' ×ˢ univ) := by
      have h := hwf.smoothU
      rw [hIcc] at h
      exact h
    have hj := (Kit.fderiv_slice_contDiffOn (T.bg n τ').U (T.tIn n) τ' hsmU).2
    have hmap : MapsTo (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc (T.tIn n) τ')
        (Icc (T.tIn n) τ' ×ˢ univ) :=
      fun u hu ↦ ⟨hu, mem_univ _⟩
    have hφ : Continuous (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) :=
      continuous_id.prodMk continuous_const
    have hc0 := hj.continuousOn.comp hφ.continuousOn hmap
    refine hc0.congr fun u hu ↦ ?_
    simp only [Function.comp_apply]
    exact (hD u hu).symm

/-- The site gradients are traceless and split by layers: `Dlt m` has trace zero, the derivative of
layer `m - 1`'s velocity at the origin is `Dlt m - Dlt (m - 1)` with trace zero, and both are
continuous in time. -/
theorem site_gradients_traceless (T : Tower.TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (hwf : (T.bg m τ').WellFormed) (hwf' : 2 ≤ m → (T.bg (m - 1) τ').WellFormed)
    (hmono : 2 ≤ m → T.tIn (m - 1) ≤ T.tIn m)
    (hbase : m = 1 → T.BaseOK ∧ ContinuousOn (deriv T.ψ) (Icc (T.tIn m) τ') ∧
      ∀ u ∈ Icc (T.tIn m) τ', DifferentiableAt ℝ (T.uL 0 u) 0) :
    (∀ u ∈ Icc (T.tIn m) τ', tr2 (T.Dlt m u) = 0) ∧
    (∀ u ∈ Icc (T.tIn m) τ', fderiv ℝ (T.uL (m - 1) u) 0 = T.Dlt m u - T.Dlt (m - 1) u ∧
      tr2 (fderiv ℝ (T.uL (m - 1) u) 0) = 0) ∧
    ContinuousOn (fun u ↦ fderiv ℝ (T.uL (m - 1) u) 0) (Icc (T.tIn m) τ') ∧
    ContinuousOn (fun u ↦ T.Dlt m u) (Icc (T.tIn m) τ') := by
  obtain ⟨hfm, hcm⟩ := site_gradients_traceless_aux T m τ' hwf
  have hsplit : ∀ u, T.Ult m u = fun x ↦ T.Ult (m - 1) u x + T.uL (m - 1) u x := by
    intro u; funext x
    simp only [Tower.TowerData.Ult]
    rw [show Finset.range m = Finset.range (m - 1 + 1) by rw [Nat.sub_add_cancel hm],
        Finset.sum_range_succ]
    abel
  have htr_sub : ∀ A B : R2 →L[ℝ] R2, tr2 (A - B) = tr2 A - tr2 B := by
    intro A B; simp only [tr2, sub_apply, PiLp.sub_apply]; ring
  have hold : (∀ u ∈ Icc (T.tIn m) τ', T.Dlt (m - 1) u = fderiv ℝ (T.Ult (m - 1) u) 0 ∧
      DifferentiableAt ℝ (T.Ult (m - 1) u) 0 ∧ tr2 (T.Dlt (m - 1) u) = 0) ∧
      ContinuousOn (fun u ↦ T.Dlt (m - 1) u) (Icc (T.tIn m) τ') := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have hm1 : m = 1 := by omega
      subst hm1
      obtain ⟨-, hψc, hdiff⟩ := hbase rfl
      have hU0 : ∀ u, T.Ult 0 u = T.uSt u := fun u ↦ by
        funext x; simp [Tower.TowerData.Ult]
      have hD0 : ∀ u, T.Dlt 0 u = deriv T.ψ u • Jop := fun u ↦ by
        have h : T.Dlt 0 u = fderiv ℝ (fun x ↦ T.Ult 0 (min u u) x) 0 := rfl
        rw [h, min_self]
        rw [show (fun x ↦ T.Ult 0 u x) = T.uSt u from by rw [hU0 u]]
        exact steering_site_gradient T u
      have htrJ : ∀ c : ℝ, tr2 (c • Jop) = 0 := fun c ↦ by
        simp [tr2, classM_rates_J_aux, (Tower.frame2D_facts_aux_perp_coord _).1,
          (Tower.frame2D_facts_aux_perp_coord _).2, e]
      refine ⟨fun u hu ↦ ⟨?_, ?_, ?_⟩, ?_⟩
      · change T.Dlt 0 u = fderiv ℝ (T.Ult 0 u) 0
        have h : T.Dlt 0 u = fderiv ℝ (fun x ↦ T.Ult 0 (min u u) x) 0 := rfl
        rw [h, min_self]
      · have hd1 := ((hfm u hu).2.1.differentiable (by simp) 0)
        have h : T.Ult 0 u = fun x ↦ T.Ult 1 u x - T.uL 0 u x := by funext x; rw [hsplit u]; simp
        change DifferentiableAt ℝ (T.Ult 0 u) 0
        rw [h]; exact hd1.sub (hdiff u hu)
      · change tr2 (T.Dlt 0 u) = 0
        rw [hD0]; exact htrJ _
      · change ContinuousOn (fun u ↦ T.Dlt 0 u) (Icc (T.tIn 1) τ')
        have : (fun u ↦ T.Dlt 0 u) = fun u ↦ deriv T.ψ u • Jop := funext hD0
        rw [this]; exact hψc.smul continuousOn_const
    · obtain ⟨hf', hc'⟩ := site_gradients_traceless_aux T (m - 1) τ' (hwf' h2)
      have hsub : Icc (T.tIn m) τ' ⊆ Icc (T.tIn (m - 1)) τ' := Icc_subset_Icc (hmono h2) le_rfl
      exact ⟨fun u hu ↦ ⟨(hf' u (hsub hu)).1, (hf' u (hsub hu)).2.1.differentiable (by simp) 0,
        (hf' u (hsub hu)).2.2⟩, hc'.mono hsub⟩
  obtain ⟨hof, hoc⟩ := hold
  have hgrad : ∀ u ∈ Icc (T.tIn m) τ', fderiv ℝ (T.uL (m - 1) u) 0 =
      T.Dlt m u - T.Dlt (m - 1) u := by
    intro u hu
    obtain ⟨hDm, hsmU, -⟩ := hfm u hu
    obtain ⟨hDo, hdo, -⟩ := hof u hu
    have hfun : T.uL (m - 1) u = fun x ↦ T.Ult m u x - T.Ult (m - 1) u x := by
      funext x; rw [hsplit u]; simp
    rw [hfun, hDm, hDo]
    exact fderiv_sub ((hsmU.differentiable (by simp)) 0) hdo
  refine ⟨fun u hu ↦ (hfm u hu).2.2, fun u hu ↦ ⟨hgrad u hu, ?_⟩, ?_, hcm⟩
  · rw [hgrad u hu, htr_sub, (hfm u hu).2.2, (hof u hu).2.2]; ring
  · exact (hcm.sub hoc).congr fun u hu ↦ hgrad u hu

/-- In a reduced state the flat amplitudes grow by at least `1e10` per layer, the `σ` are
increasing, and `∑_{i<j} σ_i ≤ (1 + 2e-5) σ_{j-1}`. -/
theorem aflat_chain (T : Tower.TowerData κ Pr) (k : ℕ) (hS : T.StateCore k) :
    (∀ i j, i ≤ j → j ≤ k → T.Aflat i * (1e10 : ℝ) ^ (j - i) ≤ T.Aflat j) ∧
    (∀ i j, i ≤ j → j ≤ k → T.sigmaFlat i ≤ T.sigmaFlat j) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → ∑ i ∈ Finset.range j, T.sigmaFlat i ≤
      (1 + 2e-5) * T.sigmaFlat (j - 1)) := by
  have hκ : 0 < κ := hS.kappa_pos
  have hpos := hS.Aflat_pos
  have hstep : ∀ i, 1 ≤ i → i ≤ k → T.Aflat (i - 1) * (1e10 : ℝ) ≤ T.Aflat i := by
    intro i hi hik
    have hρ := hS.S7_rho i hi hik
    unfold Tower.TowerData.rho at hρ
    have hp := hpos (i - 1) (by omega)
    rw [le_div_iff₀ hp] at hρ
    linarith
  have hchain : ∀ i j, i ≤ j → j ≤ k → T.Aflat i * (1e10 : ℝ) ^ (j - i) ≤ T.Aflat j := by
    intro i j hij hjk
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have h1 := ih (by omega)
      have h2 := hstep (j + 1) (by omega) hjk
      rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ, ← mul_assoc, Nat.add_sub_cancel] at *
      calc T.Aflat i * (1e10 : ℝ) ^ (j - i) * 1e10 ≤ T.Aflat j * 1e10 :=
            mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ ≤ T.Aflat (j + 1) := by simpa using h2
  have hmonoA : ∀ i j, i ≤ j → j ≤ k → T.Aflat i ≤ T.Aflat j := by
    intro i j hij hjk
    have h := hchain i j hij hjk
    have h1 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (j - i) := one_le_pow₀ (by norm_num)
    have hp := hpos i (by omega)
    nlinarith
  have hσmono : ∀ i j, i ≤ j → j ≤ k → T.sigmaFlat i ≤ T.sigmaFlat j := by
    intro i j hij hjk
    unfold Tower.TowerData.sigmaFlat
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hmonoA i j hij hjk) hκ.le)
  have hσstep : ∀ j, 1 ≤ j → j ≤ k → T.sigmaFlat (j - 1) ≤ 1e-5 * T.sigmaFlat j := by
    intro j hj hjk
    unfold Tower.TowerData.sigmaFlat
    have h := hstep j hj hjk
    rw [show (1e-5 : ℝ) = Real.sqrt (1e-10) by
      rw [show (1e-10 : ℝ) = 1e-5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    nlinarith [hκ]
  refine ⟨hchain, hσmono, ?_⟩
  intro j hj hjk
  induction j, hj using Nat.le_induction with
  | base =>
    have h0 : 0 ≤ T.sigmaFlat 0 := Real.sqrt_nonneg _
    simp; nlinarith
  | succ j hj ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have h1 := ih (by omega)
    have h2 := hσstep j hj (by omega)
    have h0 : 0 ≤ T.sigmaFlat j := Real.sqrt_nonneg _
    nlinarith

/-- The flat amplitude of the base is `A₀`. -/
theorem schedule_prefix_aux_aflat0 (T : Tower.TowerData κ Pr) : T.Aflat 0 = T.base.A0 := by
  have hn : ‖frameE2 (T.ψ (T.t 0))‖ = 1 := by
    have h2 : ‖frameE2 (T.ψ (T.t 0))‖ ^ 2 = 1 := by
      rw [BoussinesqBlowup.normSq_coord]
      simp [frameE2, e, Real.sin_sq_add_cos_sq]
    have h0 : 0 ≤ ‖frameE2 (T.ψ (T.t 0))‖ := norm_nonneg _
    nlinarith
  have hN := T.base.N0_pos
  have hA := T.base.A0_ge
  unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi
      Tower.TowerData.xiN
    Tower.TowerData.N Tower.BaseParams.Theta0
  simp only [ite_true, norm_smul, hn, Real.norm_eq_abs, abs_neg, mul_one]
  rw [abs_of_pos (div_pos (by linarith) hN), abs_of_pos hN]
  field_simp

/-- A reduced state follows a schedule up to stage `k`: there are sequences `𝔄` and `ρ` satisfying
the gap law that agree with the tower's and give its steering constants. -/
theorem schedule_prefix (T : Tower.TowerData κ Pr) (k : ℕ) (hS : T.StateCore k) :
    ∃ fA ρ : ℕ → ℝ, Tower.Schedule.GapLaw fA ρ ∧ (∀ n, n ≤ k → fA n = T.frakA n) ∧
      (∀ n, 1 ≤ n → n ≤ k → ρ n = T.rho n) ∧ ∀ m, m ≤ k + 1 → Tower.Schedule.steerR fA ρ m =
        T.steerSched m := by
  have hκ : 0 < κ := hS.kappa_pos
  have hpos := hS.Aflat_pos
  have hA0 : T.frakA 0 = κ * T.base.A0 := by
    unfold Tower.TowerData.frakA; rw [schedule_prefix_aux_aflat0]
  have hposF : ∀ n ≤ k, 0 < T.frakA n := fun n hn ↦ mul_pos hκ (hpos n hn)
  have h0 : (1e5 : ℝ) ≤ T.frakA 0 := by rw [hA0]; exact hS.S7_base
  have hmult : ∀ n, 1 ≤ n → n ≤ k → T.frakA n = T.frakA (n - 1) * T.rho n := by
    intro n hn hnk
    unfold Tower.TowerData.frakA Tower.TowerData.rho
    have hp := hpos (n - 1) (by omega)
    field_simp
  have hfloor : ∀ n, 1 ≤ n → n ≤ k → (1e10 : ℝ) ≤ T.rho n := hS.S7_rho
  have hrho1 : 1 ≤ k → (2.8e23 : ℝ) * (T.frakA 0 / 1e5) ^ 2 ≤ T.rho 1 := fun _ ↦ by
    rw [hA0]; exact hS.S7_rho1
  have hgap : ∀ n, 1 ≤ n → n + 1 ≤ k →
      Real.exp 67 * T.frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ T.rho (n + 1) := by
    intro n hn hnk
    have h := hS.S7_gap (n + 1) (by omega) hnk
    rw [Nat.add_sub_cancel] at h
    have hc : ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 := by push_cast; ring
    rw [hc] at h
    exact h
  obtain ⟨fA, ρ, hG, hfA, hρ⟩ :=
    Tower.Schedule.GapLaw.extend k T.frakA T.rho hposF h0 hmult hfloor hrho1 hgap
  refine ⟨fA, ρ, hG, hfA, fun n _ hn ↦ hρ n hn, fun m hm ↦ ?_⟩
  unfold Tower.TowerData.steerSched
  exact (Tower.Schedule.steerR_congr T.frakA fA T.rho ρ k hfA hρ m hm).1

/-- `(1e5)^{-1/3} ≤ 1 / 46.415`. -/
private theorem schedule_sizes_aux_num1 : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 46.415 := by
  have h2 : (46.415 : ℝ) ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ) := by cega
  rw [Real.rpow_neg (by norm_num)]
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 46.415) h2
  simpa using this

/-- `(1e10)^{-1/3} ≤ 4.65e-4`. -/
private theorem schedule_sizes_aux_num2 : (1e10 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4.65e-4 := by cega

/-- `(2.8e23)^{-1/2} ≤ 2e-12`. -/
private theorem schedule_sizes_aux_num3 : (2.8e23 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2e-12 := by cega

/-- `2.8e23 ≤ e^{67}`. -/
private theorem schedule_sizes_aux_exp67 : (2.8e23 : ℝ) ≤ Real.exp 67 := by cega

/-- Under the gap law each scheduled tilt size is positive and at most `0.006856`. -/
private theorem schedule_sizes_aux_psi0R (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ)
    (m : ℕ) (hm : 1 ≤ m) :
    0 < Schedule.psi0R fA (Schedule.steerR fA ρ) m ∧
    Schedule.psi0R fA (Schedule.steerR fA ρ) m ≤ 0.006856 := by
  obtain ⟨hA5, -, -, -, hsmall, -⟩ := Schedule.steer_small_facts_aux fA ρ h
  obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ h
  have hx : (1e5 : ℝ) ≤ fA (m - 1) := hA5 (m - 1)
  have hxpos : 0 < fA (m - 1) := by linarith
  unfold Schedule.psi0R
  refine ⟨mul_pos (hθpos m) (Real.rpow_pos_of_pos hxpos _), ?_⟩
  have hr0 : 0 ≤ fA (m - 1) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hxpos.le _
  by_cases hm2 : m ≤ 2
  · have hr1 : fA (m - 1) ^ (-(1 / 3 : ℝ)) ≤ 1 / 46.415 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)).trans schedule_sizes_aux_num1
    have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
    have hθ : Schedule.steerR fA ρ m ≤ 0.3182 := by
      unfold Schedule.steerR; rw [ite_eq_left hm2, div_le_iff₀ (by positivity)]
      nlinarith
    calc Schedule.steerR fA ρ m * fA (m - 1) ^ (-(1 / 3 : ℝ)) ≤ 0.3182 * (1 / 46.415) :=
          mul_le_mul hθ hr1 hr0 (by norm_num)
      _ ≤ 0.006856 := by norm_num
  · have hθ : Schedule.steerR fA ρ m ≤ 1e-3 := by
      have := hsmall (m - 1) (by omega)
      rwa [Nat.sub_add_cancel hm] at this
    have hr1 : fA (m - 1) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc Schedule.steerR fA ρ m * fA (m - 1) ^ (-(1 / 3 : ℝ)) ≤
          1e-3 * 1 := mul_le_mul hθ hr1 hr0 (by norm_num)
      _ ≤ 0.006856 := by norm_num

/-- Under the gap law every ratio `ρ m` is at least `2.8e23`. -/
private theorem schedule_sizes_aux_rho (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ)
    (m : ℕ) (hm : 1 ≤ m) :
    (2.8e23 : ℝ) ≤ ρ m := by
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · obtain rfl : m = 1 := by omega
    have h0 := h.frakA0
    have h1 : (1 : ℝ) ≤ (fA 0 / 1e5) ^ 2 := by nlinarith
    calc (2.8e23 : ℝ) ≤ 2.8e23 * (fA 0 / 1e5) ^ 2 := by nlinarith
      _ ≤ ρ 1 := h.rho1
  · have hg := h.gap (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at hg
    obtain ⟨hA5, -⟩ := Schedule.steer_small_facts_aux fA ρ h
    have h1 : (1 : ℝ) ≤ fA (m - 1) ^ (2.5 + 3.17 * (((m - 1 : ℕ) : ℝ) - 1)) := by
      apply Real.one_le_rpow (by linarith [hA5 (m - 1)])
      have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
      nlinarith
    calc (2.8e23 : ℝ) ≤ Real.exp 67 := schedule_sizes_aux_exp67
      _ ≤ Real.exp 67 * fA (m - 1) ^ (2.5 + 3.17 * (((m - 1 : ℕ) : ℝ) - 1)) :=
          le_mul_of_one_le_right (Real.exp_pos _).le h1
      _ ≤ ρ m := hg

/-- Under the gap law each scheduled tilt size is at most `4.65e-4` times the previous one. -/
private theorem schedule_sizes_aux_ratio (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ)
    (m : ℕ) (hm : 1 ≤ m) :
    Schedule.psi0R fA (Schedule.steerR fA ρ) (m + 1) ≤
      4.65e-4 * Schedule.psi0R fA (Schedule.steerR fA ρ) m := by
  obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ h
  obtain ⟨-, hmono, -⟩ := Schedule.steer_small fA ρ h
  have hθle : Schedule.steerR fA ρ (m + 1) ≤ Schedule.steerR fA ρ m := by
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · obtain rfl : m = 1 := by omega
      unfold Schedule.steerR; simp
    · have := hmono (m - 1) (by omega)
      rwa [show m - 1 + 2 = m + 1 by omega, Nat.sub_add_cancel hm] at this
  have hxpos : 0 < fA (m - 1) := h.frakA_pos _
  have hρ : (1e10 : ℝ) ≤ ρ m := h.rho_floor m hm
  have hρpos : 0 < ρ m := by linarith
  have hmult : fA m = fA (m - 1) * ρ m := h.mult m hm
  unfold Schedule.psi0R
  rw [Nat.add_sub_cancel, hmult, Real.mul_rpow hxpos.le hρpos.le]
  have hr : ρ m ^ (-(1 / 3 : ℝ)) ≤ 4.65e-4 :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hρ (by norm_num)).trans schedule_sizes_aux_num2
  have hr0 : 0 ≤ ρ m ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hρpos.le _
  have hx0 : 0 ≤ fA (m - 1) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hxpos.le _
  have := mul_le_mul hθle hr hr0 (hθpos m).le
  calc Schedule.steerR fA ρ (m + 1) * (fA (m - 1) ^ (-(1 / 3 : ℝ)) * ρ m ^ (-(1 / 3 : ℝ)))
      = (Schedule.steerR fA ρ (m + 1) * ρ m ^ (-(1 / 3 : ℝ))) * fA (m - 1) ^
        (-(1 / 3 : ℝ)) := by ring
    _ ≤ (Schedule.steerR fA ρ m * 4.65e-4) * fA (m - 1) ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right this hx0
    _ = 4.65e-4 * (Schedule.steerR fA ρ m * fA (m - 1) ^ (-(1 / 3 : ℝ))) := by ring

/-- Under the gap law the stage lengths after stage `n` sum to at most
`1.091 𝔄_n^{-1/2} + 3.93 s_{n+2}⁻¹ 𝔄_{n+1}^{-1/6}`. -/
private theorem schedule_sizes_aux_partial (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ) (n K : ℕ) :
    0 ≤ ∑ k' ∈ Finset.Ico (n + 1) K, Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ∧
    ∑ k' ∈ Finset.Ico (n + 1) K, Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ≤
      1.091 * fA n ^ (-(1 / 2 : ℝ)) + 3.93 * (Schedule.steerR fA ρ (n + 2))⁻¹ * fA (n + 1) ^
        (-(1 / 6 : ℝ)) := by
  obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ h
  have hnn : ∀ j, 0 ≤ Schedule.varsigmaR fA (Schedule.steerR fA ρ) j := by
    intro j; unfold Schedule.varsigmaR
    have := h.frakA_pos (j - 1); have := h.frakA_pos j; have := hθpos (j + 1)
    positivity
  obtain ⟨hs, hle⟩ := Schedule.Lm_le fA ρ h n
  refine ⟨Finset.sum_nonneg fun j _ ↦ hnn j, ?_⟩
  rw [Finset.sum_Ico_eq_sum_range]
  exact (hs.sum_le_tsum (Finset.range (K - (n + 1))) fun j _ ↦ hnn _).trans hle

/-- The core inequality of the schedule: `s_{n+1} 𝔄_n^{1/6}` times that sum of stage lengths is at
most `0.008227`. -/
private theorem schedule_sizes_aux_core (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ) (n : ℕ) :
    0 < Schedule.steerR fA ρ (n + 1) * fA n ^ (1 / 6 : ℝ) ∧
    Schedule.steerR fA ρ (n + 1) * fA n ^ (1 / 6 : ℝ) *
        (1.091 * fA n ^ (-(1 / 2 : ℝ)) + 3.93 * (Schedule.steerR fA ρ (n + 2))⁻¹ *
          fA (n + 1) ^ (-(1 / 6 : ℝ)))
      ≤ 0.008227 := by
  obtain ⟨hθpos, _⟩ := Schedule.Lm_le_pos_aux fA ρ h
  have hx : 0 < fA n := h.frakA_pos n
  have hy : 0 < fA (n + 1) := h.frakA_pos (n + 1)
  obtain ⟨-, hψ⟩ := schedule_sizes_aux_psi0R fA ρ h (n + 1) (by omega)
  have hrat := Schedule.varpi_ratio fA ρ h (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hrat
  refine ⟨mul_pos (hθpos _) (Real.rpow_pos_of_pos hx _), ?_⟩
  have h1 : Schedule.steerR fA ρ (n + 1) * fA n ^ (1 / 6 : ℝ) * (1.091 * fA n ^ (-(1 / 2 : ℝ))) =
      1.091 * Schedule.psi0R fA (Schedule.steerR fA ρ) (n + 1) := by
    unfold Schedule.psi0R
    rw [Nat.add_sub_cancel, show (-(1 / 3 : ℝ)) = 1 / 6 + -(1 / 2) by norm_num, Real.rpow_add hx]
    ring
  have h2 : Schedule.steerR fA ρ (n + 1) * fA n ^ (1 / 6 : ℝ) *
      (3.93 * (Schedule.steerR fA ρ (n + 2))⁻¹ * fA (n + 1) ^ (-(1 / 6 : ℝ))) =
      3.93 * (Schedule.varpiR fA (Schedule.steerR fA ρ) n /
        Schedule.varpiR fA (Schedule.steerR fA ρ) (n + 1)) := by
    unfold Schedule.varpiR
    rw [Real.rpow_neg hy.le, show n + 1 + 1 = n + 2 by omega]
    field_simp
  rw [mul_add, h1, h2]
  nlinarith

/-- `𝔄_{m-1}^{1/2} s_{m+1}⁻¹ 𝔄_m^{-1/6}` lies in `[0, 1/55.2]`. -/
private theorem schedule_sizes_aux_Q (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ)
    (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ Real.sqrt (fA (m - 1)) * ((Schedule.steerR fA ρ (m + 1))⁻¹ * fA m ^ (-(1 / 6 : ℝ))) ∧
    Real.sqrt (fA (m - 1)) * ((Schedule.steerR fA ρ (m + 1))⁻¹ * fA m ^ (-(1 / 6 : ℝ))) ≤
      1 / 55.2 := by
  obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ h
  have hx : 0 < fA (m - 1) := h.frakA_pos _
  have hy : 0 < fA m := h.frakA_pos _
  have hθ := hθpos (m + 1)
  refine ⟨by positivity, ?_⟩
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · obtain rfl : m = 1 := by omega
    have hε := Schedule.eps2_le (fA 0) (ρ 1) 2.76 h.frakA0 (by norm_num) le_rfl h.rho1
    have hρ1 : 0 < ρ 1 := lt_of_lt_of_le (by norm_num) (schedule_sizes_aux_rho fA ρ h 1 le_rfl)
    have hθ2 : Schedule.steerR fA ρ 2 = 0.45 / Real.sqrt 2 := by unfold Schedule.steerR; simp
    have hfA1 : fA 1 = fA 0 * ρ 1 := h.mult 1 le_rfl
    have hkey : Real.sqrt (fA (1 - 1)) * fA 1 ^ (-(1 / 6 : ℝ)) =
        fA 0 ^ (1 / 3 : ℝ) * ρ 1 ^ (-(1 / 6 : ℝ)) := by
      rw [Nat.sub_self, hfA1, Real.mul_rpow hx.le hρ1.le, Real.sqrt_eq_rpow, ← mul_assoc,
        ← Real.rpow_add hx]
      norm_num
    have hre : Real.sqrt (fA (1 - 1)) * ((Schedule.steerR fA ρ (1 + 1))⁻¹ * fA 1 ^ (-(1 / 6 : ℝ))) =
        (2.76 * fA 0 ^ (1 / 3 : ℝ) * ρ 1 ^ (-(1 / 6 : ℝ)) / (0.45 / Real.sqrt 2)) / 2.76 := by
      rw [show 1 + 1 = 2 from rfl, hθ2]
      calc
        _ = (Real.sqrt (fA (1 - 1)) * fA 1 ^ (-(1 / 6 : ℝ))) /
            (0.45 / Real.sqrt 2) := by ring
        _ = (fA 0 ^ (1 / 3 : ℝ) * ρ 1 ^ (-(1 / 6 : ℝ))) /
            (0.45 / Real.sqrt 2) := by rw [hkey]
        _ = _ := by ring
    rw [hre, div_le_iff₀ (by norm_num : (0 : ℝ) < 2.76)]
    exact hε.trans (by norm_num)
  · have hρ : 0 < ρ m := lt_of_lt_of_le (by norm_num) (schedule_sizes_aux_rho fA ρ h m hm)
    have hkey : Real.sqrt (fA (m - 1)) * fA m ^ (-(1 / 6 : ℝ)) =
        fA (m - 1) ^ (1 / 3 : ℝ) * ρ m ^ (-(1 / 6 : ℝ)) := by
      rw [h.mult m hm, Real.mul_rpow hx.le hρ.le, Real.sqrt_eq_rpow, ← mul_assoc,
        ← Real.rpow_add hx]
      norm_num
    rw [← Schedule.sweepSep_eq fA ρ h 1 m hm2, one_mul, ← hkey]
    exact le_of_eq (by ring)

/-- The total clock increment of an older layer is at most `0.003 (1 + 1e-5)`. -/
private theorem schedule_sizes_aux_clock (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ) (m K : ℕ) :
    (1 + ηrel) * ∑ k' ∈ Finset.Ico (m + 1) K,
      0.356 * Schedule.steerR fA ρ (m + 1) * fA m ^ (1 / 6 : ℝ) * Schedule.varsigmaR fA
        (Schedule.steerR fA ρ) k'
      ≤ 0.003 * (1 + 1e-5) := by
  obtain ⟨hpos, hcore⟩ := schedule_sizes_aux_core fA ρ h m
  obtain ⟨_, hs⟩ := schedule_sizes_aux_partial fA ρ h m K
  rw [← Finset.mul_sum]
  unfold ηrel
  have := mul_le_mul_of_nonneg_left hs hpos.le
  nlinarith

/-- The total gradient increment of a layer is at most `0.008 (1 + 1e-5)`. -/
private theorem schedule_sizes_aux_grad (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ)
    (m K : ℕ) (hm : 1 ≤ m) :
    (1 + ηrel) * ∑ k' ∈ Finset.Ico m K,
      0.945 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ) * Schedule.varsigmaR fA
        (Schedule.steerR fA ρ) k'
      ≤ 0.008 * (1 + 1e-5) := by
  obtain ⟨hpos, hcore⟩ := schedule_sizes_aux_core fA ρ h (m - 1)
  obtain ⟨hs0, hs⟩ := schedule_sizes_aux_partial fA ρ h (m - 1) K
  rw [Nat.sub_add_cancel hm] at hpos hcore hs0 hs
  rw [show m - 1 + 2 = m + 1 by omega] at hcore hs
  rw [← Finset.mul_sum]
  unfold ηrel
  have := mul_le_mul_of_nonneg_left hs hpos.le
  nlinarith

/-- The total angle increment of an older layer is at most `0.008 (1 + 1e-5)`. -/
private theorem schedule_sizes_aux_angle (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ) (m K : ℕ) :
    (1 + ηrel) * ∑ k' ∈ Finset.Ico (m + 1) K,
      (0.93 * Schedule.steerR fA ρ (m + 1) * fA m ^ (1 / 6 : ℝ) +
        (if m = 0 then 0 else 1.91 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ))) *
        Schedule.varsigmaR fA (Schedule.steerR fA ρ) k'
      ≤ 0.008 * (1 + 1e-5) := by
  obtain ⟨hpos, hcore⟩ := schedule_sizes_aux_core fA ρ h m
  obtain ⟨hs0, hs⟩ := schedule_sizes_aux_partial fA ρ h m K
  rw [← Finset.mul_sum]
  set S := ∑ k' ∈ Finset.Ico (m + 1) K, Schedule.varsigmaR fA (Schedule.steerR fA ρ) k'
  set L := 1.091 * fA m ^ (-(1 / 2 : ℝ)) + 3.93 * (Schedule.steerR fA ρ (m + 2))⁻¹ *
      fA (m + 1) ^ (-(1 / 6 : ℝ))
  have hfirst : Schedule.steerR fA ρ (m + 1) * fA m ^ (1 / 6 : ℝ) * S ≤ 0.008227 :=
    (mul_le_mul_of_nonneg_left hs hpos.le).trans hcore
  have hsecond :
      (if m = 0 then 0 else 1.91 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ)) * S ≤
      1.91 * (1.9e-4 * 0.008227) := by
    split
    · rw [zero_mul]; norm_num
    · rename_i hm0
      have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
      obtain ⟨-, hϖpos⟩ := Schedule.Lm_le_pos_aux fA ρ h
      have hrat := Schedule.varpi_ratio fA ρ h m hm
      have hid : Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ) =
          (Schedule.varpiR fA (Schedule.steerR fA ρ) (m - 1) /
            Schedule.varpiR fA (Schedule.steerR fA ρ) m) *
            (Schedule.steerR fA ρ (m + 1) * fA m ^ (1 / 6 : ℝ)) := by
        have hne := (hϖpos m).ne'
        unfold Schedule.varpiR at hne ⊢
        rw [Nat.sub_add_cancel hm, div_mul_cancel₀ _ hne]
      calc 1.91 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ) * S
          = 1.91 * ((Schedule.varpiR fA (Schedule.steerR fA ρ) (m - 1) /
              Schedule.varpiR fA (Schedule.steerR fA ρ) m) *
              (Schedule.steerR fA ρ (m + 1) *
                fA m ^ (1 / 6 : ℝ) * S)) := by rw [mul_assoc 1.91, hid]; ring
        _ ≤ 1.91 * (1.9e-4 * 0.008227) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hrat hfirst (by positivity) (by norm_num)
  unfold ηrel
  rw [add_mul]
  nlinarith

/-- The total amplitude increment of a layer is at most `1e-8 (1 + 1e-5)`. -/
private theorem schedule_sizes_aux_amp (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ)
    (m K : ℕ) (hm : 1 ≤ m) :
    2 * ∑ k' ∈ Finset.Ico m K,
      1.1 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ) * ρ m ^ (-(1 / 2 : ℝ)) *
        Schedule.varsigmaR fA (Schedule.steerR fA ρ) k'
      ≤ 1e-8 * (1 + 1e-5) := by
  obtain ⟨hpos, hcore⟩ := schedule_sizes_aux_core fA ρ h (m - 1)
  obtain ⟨hs0, hs⟩ := schedule_sizes_aux_partial fA ρ h (m - 1) K
  rw [Nat.sub_add_cancel hm] at hpos hcore hs0 hs
  rw [show m - 1 + 2 = m + 1 by omega] at hcore hs
  have hρ := schedule_sizes_aux_rho fA ρ h m hm
  have hρpos : 0 < ρ m := by linarith
  have hr : ρ m ^ (-(1 / 2 : ℝ)) ≤ 2e-12 :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hρ (by norm_num)).trans schedule_sizes_aux_num3
  have hr0 : 0 ≤ ρ m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρpos.le _
  rw [← Finset.mul_sum]
  have hfirst : Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ) *
      ∑ k' ∈ Finset.Ico m K, Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ≤ 0.008227 :=
    (mul_le_mul_of_nonneg_left hs hpos.le).trans hcore
  have hprod := mul_le_mul hfirst hr hr0 (by norm_num)
  nlinarith [mul_nonneg hpos.le hs0]

/-- The total strain increment of a layer is at most `3.05`. -/
private theorem schedule_sizes_aux_strain (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ)
    (m K : ℕ) (hm : 1 ≤ m) :
    (1 + ηrel) * ∑ k' ∈ Finset.Ico m K,
      2.621 * Real.sqrt (fA (m - 1)) * Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ≤ 3.05 := by
  obtain ⟨hs0, hs⟩ := schedule_sizes_aux_partial fA ρ h (m - 1) K
  rw [Nat.sub_add_cancel hm] at hs0 hs
  rw [show m - 1 + 2 = m + 1 by omega] at hs
  obtain ⟨_, hQ⟩ := schedule_sizes_aux_Q fA ρ h m hm
  have hx : 0 < fA (m - 1) := h.frakA_pos _
  have hsq : 0 ≤ Real.sqrt (fA (m - 1)) := Real.sqrt_nonneg _
  have hone : Real.sqrt (fA (m - 1)) * fA (m - 1) ^ (-(1 / 2 : ℝ)) = 1 := by cas
  rw [← Finset.mul_sum]
  have hb : Real.sqrt (fA (m - 1)) * ∑ k' ∈ Finset.Ico m K,
      Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ≤
      1.091 + 3.93 * (1 / 55.2) := by nlinarith
  unfold ηrel
  nlinarith

/-- Each stage length `ς_{k'}` is positive with `σ_{k'-1} ς_{k'} ≤ 1.2` and
`σ_{k'} ς_{k'} ≤ 1.2 ρ^{1/2}`. -/
private theorem schedule_sizes_aux_last (fA ρ : ℕ → ℝ) (h : Schedule.GapLaw fA ρ) (k' : ℕ)
    (hk : 1 ≤ k') :
    0 < Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ∧
    Real.sqrt (fA (k' - 1)) * Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ≤ 1.2 ∧
    Real.sqrt (fA k') * Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ≤
      1.2 * ρ k' ^ (1 / 2 : ℝ) := by
  obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ h
  obtain ⟨_, hQ⟩ := schedule_sizes_aux_Q fA ρ h k' hk
  have hx : 0 < fA (k' - 1) := h.frakA_pos _
  have hy : 0 < fA k' := h.frakA_pos _
  have hθ := hθpos (k' + 1)
  have hρpos : 0 < ρ k' := lt_of_lt_of_le (by norm_num) (h.rho_floor k' hk)
  have hpos : 0 < Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' := by
    unfold Schedule.varsigmaR; positivity
  have hone : Real.sqrt (fA (k' - 1)) * fA (k' - 1) ^ (-(1 / 2 : ℝ)) = 1 := by cas
  have h2 : Real.sqrt (fA (k' - 1)) * Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' ≤ 1.2 := by
    have : Real.sqrt (fA (k' - 1)) * Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' =
        1.09 * (Real.sqrt (fA (k' - 1)) * fA (k' - 1) ^ (-(1 / 2 : ℝ))) +
          3.8 * (Real.sqrt (fA (k' - 1)) *
            ((Schedule.steerR fA ρ (k' + 1))⁻¹ * fA k' ^ (-(1 / 6 : ℝ)))) := by
      unfold Schedule.varsigmaR; ring
    rw [this, hone]
    nlinarith
  refine ⟨hpos, h2, ?_⟩
  have hsq : Real.sqrt (fA k') = ρ k' ^ (1 / 2 : ℝ) * Real.sqrt (fA (k' - 1)) := by
    rw [h.mult k' hk, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow hx.le hρpos.le]; ring
  rw [hsq, mul_assoc]
  have hρ0 : 0 ≤ ρ k' ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρpos.le _
  nlinarith [mul_le_mul_of_nonneg_left h2 hρ0]

/-- If `a` is within `e^{-1e-6}` and `e^E` of `b`, with `E ≤ 0.126`, then `θ a^{-1/3}` is within
`e^{-0.042}` and `e^{4e-7}` of `θ b^{-1/3}`. -/
private theorem schedule_sizes_aux_cuberoot (θ a b E : ℝ) (hθ : 0 < θ) (hb : 0 < b)
    (hlo : Real.exp (-(1e-6 : ℝ)) * b ≤ a) (hhi : a ≤ Real.exp E * b) (hE : E ≤ 0.126) :
    0 < θ * a ^ (-(1 / 3 : ℝ)) ∧ Real.exp (-0.042) * (θ * b ^ (-(1 / 3 : ℝ))) ≤
      θ * a ^ (-(1 / 3 : ℝ)) ∧
      θ * a ^ (-(1 / 3 : ℝ)) ≤ Real.exp 4e-7 * (θ * b ^ (-(1 / 3 : ℝ))) := by
  have he1 := Real.exp_pos (-(1e-6 : ℝ))
  have heE := Real.exp_pos E
  have ha : 0 < a := lt_of_lt_of_le (mul_pos he1 hb) hlo
  have hb3 : 0 ≤ b ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hb.le _
  refine ⟨mul_pos hθ (Real.rpow_pos_of_pos ha _), ?_, ?_⟩
  · have h1 : (Real.exp E * b) ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha hhi (by norm_num)
    rw [Real.mul_rpow heE.le hb.le, ← Real.exp_mul] at h1
    have h2 : Real.exp (-0.042) ≤ Real.exp (E * -(1 / 3 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-0.042) * (θ * b ^ (-(1 / 3 : ℝ))) =
          θ * (Real.exp (-0.042) * b ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ θ * (Real.exp (E * -(1 / 3 : ℝ)) * b ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hb3) hθ.le
      _ ≤ θ * a ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h1 hθ.le
  · have h1 : a ^ (-(1 / 3 : ℝ)) ≤ (Real.exp (-(1e-6 : ℝ)) * b) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos he1 hb) hlo (by norm_num)
    rw [Real.mul_rpow he1.le hb.le, ← Real.exp_mul] at h1
    have h2 : Real.exp (-(1e-6 : ℝ) * -(1 / 3 : ℝ)) ≤ Real.exp 4e-7 :=
      Real.exp_le_exp.2 (by norm_num)
    calc θ * a ^ (-(1 / 3 : ℝ)) ≤
          θ * (Real.exp (-(1e-6 : ℝ) * -(1 / 3 : ℝ)) * b ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hθ.le
      _ ≤ θ * (Real.exp 4e-7 * b ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hb3) hθ.le
      _ = Real.exp 4e-7 * (θ * b ^ (-(1 / 3 : ℝ))) := by ring

/-- `e^{4e-7} ≤ 1 + 8e-7`. -/
private theorem schedule_sizes_aux_exp_small : Real.exp 4e-7 ≤ 1 + 8e-7 := by cega

/-- The schedule sizes of a run, for a gradient bound `S4_grad` with relative slack `η ≤ 2e-5`. -/
theorem schedule_sizes_of_grad (T : Tower.TowerData κ Pr) (k : ℕ) (η : ℝ) (hR : T.StateCore k)
    (hη : 0 ≤ η ∧ η ≤ 2e-5)
    (hgrad : ∀ m, m ≤ k → ∀ t' ∈ Icc (T.t m) (T.t k), Real.exp (-(1e-6 : ℝ)) ≤
      T.Agrad m t' / T.Aflat m ∧
      T.Agrad m t' / T.Aflat m ≤ Real.exp ((1 + η) * (∑ k' ∈ Finset.Ico m k, T.incrA m k') + ηabs))
    :
    (∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069) ∧
    (∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m) ∧
    ((T.P (k + 1)).steer = T.steerSched (k + 1) → (T.P (k + 1)).aPrev = T.frakAman k →
      Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ T.frakAman k →
      T.frakAman k ≤ Real.exp 0.123 * T.frakA k →
      0 < T.psi0 (k + 1) ∧ Real.exp (-0.042) * T.psi0Sched (k + 1) ≤ T.psi0 (k + 1) ∧
        T.psi0 (k + 1) ≤ Real.exp 4e-7 * T.psi0Sched (k + 1)) ∧
    (∀ m, m + 1 ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.incrC m k' ≤ 0.003 * (1 + 1e-5)) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' ≤ 0.008 * (1 + 1e-5)) ∧
    (∀ m, m + 1 ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.incrDelta m k' ≤ 0.008 * (1 + 1e-5)) ∧
    (∀ m, m ≤ k →
      2 * ∑ k' ∈ Finset.Ico m (k + 1), T.incrTheta m k' ≤ 1e-8 * (1 + 1e-5)) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico m (k + 1), T.incrLambda m k' ≤ 3.05) ∧
    (∀ m, 1 ≤ m → m ≤ k → (2.8e23 : ℝ) ≤ T.rho m) ∧
    (∀ k', 1 ≤ k' → k' ≤ k → 0 < T.varsigma k' ∧
      T.sigmaFlat (k' - 1) * T.varsigma k' ≤ 1.2 ∧ T.sigmaFlat k' * T.varsigma k' ≤
        1.2 * T.rho k' ^ (1 / 2 : ℝ)) := by
  have hκ : 0 < κ := hR.kappa_pos
  obtain ⟨fA, ρ, hG, hfA, hρ, hθ⟩ := schedule_prefix T k hR
  obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ hG
  have tfrakA : ∀ n, n ≤ k → T.frakA n = fA n := fun n hn ↦ (hfA n hn).symm
  have tsteerS : ∀ m, m ≤ k + 1 → T.steerSched m = Schedule.steerR fA ρ m :=
    fun m hm ↦ (hθ m hm).symm
  have tsteer : ∀ m, 1 ≤ m → m ≤ k → T.steer m = Schedule.steerR fA ρ m := fun m h1 h2 ↦ by
    change (T.P m).steer = _
    rw [(hR.sched m h1 h2).1, tsteerS m (by omega)]
  have tvars : ∀ k', k' ≤ k → T.varsigma k' = Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' :=
    fun k' hk' ↦ by
    unfold Tower.TowerData.varsigma Schedule.varsigmaR
    rw [tfrakA (k' - 1) (by omega), tfrakA k' hk', tsteerS (k' + 1) (by omega)]
  have tpsiS : ∀ j, j ≤ k + 1 → T.psi0Sched j = Schedule.psi0R fA (Schedule.steerR fA ρ) j :=
    fun j hj ↦ by
    unfold Tower.TowerData.psi0Sched Schedule.psi0R
    rw [tsteerS j hj, tfrakA (j - 1) (by omega)]
  have trho : ∀ n, 1 ≤ n → n ≤ k → T.rho n = ρ n := fun n h1 h2 ↦ (hρ n h1 h2).symm
  have tsig : ∀ i, i ≤ k → T.sigmaFlat i = Real.sqrt (fA i) := fun i hi ↦ by
    rw [← tfrakA i hi]; rfl
  have hsum_vars : ∀ (a K : ℕ) (c : ℝ), K ≤ k + 1 →
      ∑ k' ∈ Finset.Ico a K, c * T.varsigma k' =
        ∑ k' ∈ Finset.Ico a K, c * Schedule.varsigmaR fA (Schedule.steerR fA ρ) k' := by
    intro a K c hK
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rw [tvars k' (by have := (Finset.mem_Ico.1 hk').2; omega)]
  have hArow : ∀ m K, 1 ≤ m → m ≤ k → K ≤ k + 1 →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico m K, T.incrA m k' ≤ 0.008 * (1 + 1e-5) := by
    intro m K h1 h2 hK
    have hm0 : m ≠ 0 := by omega
    have hre : ∀ k', T.incrA m k' = (0.945 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ)) *
        T.varsigma k' := by
      intro k'; unfold Tower.TowerData.incrA; rw [ite_eq_right hm0, tsteer m h1 h2,
          tfrakA (m - 1) (by omega)]
    simp only [hre]
    rw [hsum_vars m K _ hK]
    exact schedule_sizes_aux_grad fA ρ hG m K h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m h1 h2
    obtain ⟨hsteer, haPrev⟩ := hR.sched m h1 h2
    have hman := hR.man_mem m h1 h2
    have htm : T.t m ≤ T.t k :=
      hR.t_mono.monotoneOn (show m ≤ k from h2) (show k ≤ k from le_rfl) h2
    obtain ⟨hlo, hhi⟩ := hgrad (m - 1) (by omega) (T.manStart m) ⟨hman.1.le, hman.2.le.trans htm⟩
    have hAf : 0 < T.Aflat (m - 1) := hR.Aflat_pos (m - 1) (by omega)
    have hb : 0 < T.frakA (m - 1) := mul_pos hκ hAf
    have hE : (1 + η) * (∑ k' ∈ Finset.Ico (m - 1) k, T.incrA (m - 1) k') + ηabs ≤ 0.126 := by
      rcases Nat.lt_or_ge m 2 with hm1 | hm2
      · obtain rfl : m = 1 := by omega
        have : ∀ k', T.incrA (1 - 1) k' = 0 := fun k' ↦ by unfold Tower.TowerData.incrA; simp
        simp only [this, Finset.sum_const_zero, mul_zero, zero_add]
        unfold ηabs; norm_num
      · have := hArow (m - 1) k (by omega) (by omega) (by omega)
        unfold ηabs; unfold ηrel at this
        rcases le_or_gt (∑ k' ∈ Finset.Ico (m - 1) k, T.incrA (m - 1) k') 0 with h0 | h0
        · nlinarith [hη.1]
        · nlinarith [hη.2]
    have hlo' : Real.exp (-(1e-6 : ℝ)) * T.frakA (m - 1) ≤ (T.P m).aPrev := by
      rw [haPrev]; unfold Tower.TowerData.frakA
      have := (le_div_iff₀ hAf).1 hlo
      nlinarith
    have hhi' : (T.P m).aPrev ≤
        Real.exp ((1 + η) * (∑ k' ∈ Finset.Ico (m - 1) k, T.incrA (m - 1) k') + ηabs) *
          T.frakA (m - 1) := by
      rw [haPrev]; unfold Tower.TowerData.frakA
      have := (div_le_iff₀ hAf).1 hhi
      nlinarith
    have hθm : 0 < (T.P m).steer := by rw [hsteer, tsteerS m (by omega)]; exact hθpos m
    obtain ⟨c1, c2, c3⟩ := schedule_sizes_aux_cuberoot (T.P m).steer _ _ _ hθm hb hlo' hhi' hE
    have hpsi : T.psi0 m = (T.P m).steer * (T.P m).aPrev ^ (-(1 / 3 : ℝ)) := rfl
    have hpsiS : T.psi0Sched m = (T.P m).steer * T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched; rw [hsteer]
    rw [hpsi, hpsiS]
    refine ⟨c1, ?_, c2, c3⟩
    obtain ⟨-, hψ⟩ := schedule_sizes_aux_psi0R fA ρ hG m h1
    rw [← tpsiS m (by omega), hpsiS] at hψ
    have hpos : 0 ≤ (T.P m).steer * T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hθm.le (Real.rpow_nonneg hb.le _)
    have := mul_le_mul schedule_sizes_aux_exp_small hψ hpos (by norm_num)
    linarith
  · intro m h1 h2
    rw [tpsiS m h2]
    obtain ⟨a, b⟩ := schedule_sizes_aux_psi0R fA ρ hG m h1
    exact ⟨a, b.trans (by norm_num)⟩
  · intro m h1 h2
    rw [tpsiS (m + 1) (by omega), tpsiS m (by omega)]
    exact schedule_sizes_aux_ratio fA ρ hG m h1
  · intro hsteer haPrev hlo hhi
    have hAf : 0 < T.Aflat k := hR.Aflat_pos k le_rfl
    have hb : 0 < T.frakA k := mul_pos hκ hAf
    have hθm : 0 < (T.P (k + 1)).steer := by rw [hsteer, tsteerS (k + 1) le_rfl]; exact hθpos _
    obtain ⟨c1, c2, c3⟩ := schedule_sizes_aux_cuberoot (T.P (k + 1)).steer _ _ _ hθm hb hlo
        hhi (by norm_num)
    have hpsi : T.psi0 (k + 1) = (T.P (k + 1)).steer * (T.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) := rfl
    have hpsiS : T.psi0Sched (k + 1) = (T.P (k + 1)).steer * T.frakA k ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched; rw [hsteer, Nat.add_sub_cancel]
    rw [hpsi, hpsiS, haPrev]
    exact ⟨c1, c2, c3⟩
  · intro m hm
    have hre : ∀ k', T.incrC m k' =
        (0.356 * Schedule.steerR fA ρ (m + 1) * fA m ^ (1 / 6 : ℝ)) * T.varsigma k' := by
      intro k'; unfold Tower.TowerData.incrC; rw [tsteer (m + 1) (by omega) hm, tfrakA m (by omega)]
    simp only [hre]
    rw [hsum_vars _ _ _ le_rfl]
    exact schedule_sizes_aux_clock fA ρ hG m (k + 1)
  · intro m h1 h2
    exact hArow m (k + 1) h1 h2 le_rfl
  · intro m hm
    have hq : T.qIncr m = 0.93 * Schedule.steerR fA ρ (m + 1) * fA m ^ (1 / 6 : ℝ) +
        (if m = 0 then 0 else 1.91 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ)) := by
      unfold Tower.TowerData.qIncr
      rw [tsteer (m + 1) (by omega) hm, tfrakA m (by omega)]
      congr 1
      split
      · rfl
      · rename_i hm0
        rw [tsteer m (Nat.one_le_iff_ne_zero.2 hm0) (by omega), tfrakA (m - 1) (by omega)]
    have hre : ∀ k', T.incrDelta m k' = T.qIncr m * T.varsigma k' := fun k' ↦ rfl
    simp only [hre]
    rw [hsum_vars _ _ _ le_rfl, hq]
    exact schedule_sizes_aux_angle fA ρ hG m (k + 1)
  · intro m hm
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · subst hm0
      have : ∀ k', T.incrTheta 0 k' = 0 := fun k' ↦ by unfold Tower.TowerData.incrTheta; simp
      simp only [this, Finset.sum_const_zero, mul_zero]; norm_num
    · have hre : ∀ k', T.incrTheta m k' =
          (1.1 * Schedule.steerR fA ρ m * fA (m - 1) ^ (1 / 6 : ℝ) * ρ m ^ (-(1 / 2 : ℝ))) *
            T.varsigma k' := by
        intro k'; unfold Tower.TowerData.incrTheta
        rw [ite_eq_right (by omega), tsteer m hm1 hm, tfrakA (m - 1) (by omega), trho m hm1 hm]
      simp only [hre]
      rw [hsum_vars _ _ _ le_rfl]
      exact schedule_sizes_aux_amp fA ρ hG m (k + 1) hm1
  · intro m h1 h2
    have hre : ∀ k', T.incrLambda m k' = (2.621 * Real.sqrt (fA (m - 1))) * T.varsigma k' := by
      intro k'; unfold Tower.TowerData.incrLambda; rw [tfrakA (m - 1) (by omega)]
    simp only [hre]
    rw [hsum_vars _ _ _ le_rfl]
    exact schedule_sizes_aux_strain fA ρ hG m (k + 1) h1
  · intro m h1 h2
    rw [trho m h1 h2]; exact schedule_sizes_aux_rho fA ρ hG m h1
  · intro k' h1 h2
    rw [tvars k' h2, tsig (k' - 1) (by omega), tsig k' h2, trho k' h1 h2]
    exact schedule_sizes_aux_last fA ρ hG k' h1

/-- The schedule sizes of a stage state: tilt sizes at most `0.0069` and close to the scheduled
ones, each scheduled size at most `4.65e-4` times the previous one, the totals of the clock,
gradient, angle, amplitude and strain increments within their budgets, `ρ ≥ 2.8e23`, and the stage
lengths bounded. -/
theorem schedule_sizes (T : Tower.TowerData κ Pr) (k : ℕ) (Cg : ℝ → ℝ)
    (hS : T.State Cg k) :
    (∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069) ∧
    (∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m) ∧
    ((T.P (k + 1)).steer = T.steerSched (k + 1) → (T.P (k + 1)).aPrev = T.frakAman k →
      Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ T.frakAman k →
      T.frakAman k ≤ Real.exp 0.123 * T.frakA k →
      0 < T.psi0 (k + 1) ∧ Real.exp (-0.042) * T.psi0Sched (k + 1) ≤ T.psi0 (k + 1) ∧
        T.psi0 (k + 1) ≤ Real.exp 4e-7 * T.psi0Sched (k + 1)) ∧
    (∀ m, m + 1 ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.incrC m k' ≤ 0.003 * (1 + 1e-5)) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' ≤ 0.008 * (1 + 1e-5)) ∧
    (∀ m, m + 1 ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.incrDelta m k' ≤ 0.008 * (1 + 1e-5)) ∧
    (∀ m, m ≤ k →
      2 * ∑ k' ∈ Finset.Ico m (k + 1), T.incrTheta m k' ≤ 1e-8 * (1 + 1e-5)) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      (1 + ηrel) * ∑ k' ∈ Finset.Ico m (k + 1), T.incrLambda m k' ≤ 3.05) ∧
    (∀ m, 1 ≤ m → m ≤ k → (2.8e23 : ℝ) ≤ T.rho m) ∧
    (∀ k', 1 ≤ k' → k' ≤ k → 0 < T.varsigma k' ∧
      T.sigmaFlat (k' - 1) * T.varsigma k' ≤ 1.2 ∧ T.sigmaFlat k' * T.varsigma k' ≤
        1.2 * T.rho k' ^ (1 / 2 : ℝ)) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  exact schedule_sizes_of_grad T k ηrel hS.1.toStateCore (by unfold ηrel; norm_num) hS.1.S4_grad

/-- The clock, angle and gradient increments of a reduced state are nonnegative. -/
theorem incr_nonneg_of_stateCore (T : Tower.TowerData κ Pr) (k : ℕ) (hS : T.StateCore k)
    (hςpos : ∀ k', 1 ≤ k' → k' ≤ k → 0 < T.varsigma k') :
    ∀ k', 1 ≤ k' → k' ≤ k →
      (∀ m, m + 1 ≤ k → 0 ≤ T.incrC m k' ∧ 0 ≤ T.incrDelta m k') ∧
      (∀ m, m ≤ k → 0 ≤ T.incrA m k') := by
  have hκ : 0 < κ := hS.kappa_pos
  intro k' hk1 hk2
  obtain ⟨fA, ρ, hG, -, -, hθ⟩ := schedule_prefix T k hS
  obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ hG
  have hsteer : ∀ m, 1 ≤ m → m ≤ k → 0 < T.steer m := by
    intro m h1 h2
    change 0 < (T.P m).steer
    rw [(hS.sched m h1 h2).1, ← hθ m (by omega)]
    exact hθpos m
  have hς : 0 < T.varsigma k' := hςpos k' hk1 hk2
  have hA : ∀ i, i ≤ k → 0 ≤ T.frakA i := fun i hi ↦ (mul_pos hκ (hS.Aflat_pos i hi)).le
  refine ⟨fun m hm ↦ ⟨?_, ?_⟩, fun m hm ↦ ?_⟩
  · unfold Tower.TowerData.incrC
    have := hsteer (m + 1) (by omega) hm
    have := Real.rpow_nonneg (hA m (by omega)) (1 / 6 : ℝ)
    positivity
  · unfold Tower.TowerData.incrDelta Tower.TowerData.qIncr
    have h1 := hsteer (m + 1) (by omega) hm
    have h2 := Real.rpow_nonneg (hA m (by omega)) (1 / 6 : ℝ)
    have h3 :
        0 ≤ (if m = 0 then (0 : ℝ) else 1.91 * T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) := by
      split
      · exact le_rfl
      · rename_i hm0
        have := hsteer m (Nat.one_le_iff_ne_zero.2 hm0) (by omega)
        have := Real.rpow_nonneg (hA (m - 1) (by omega)) (1 / 6 : ℝ)
        positivity
    positivity
  · unfold Tower.TowerData.incrA
    split
    · exact le_rfl
    · rename_i hm0
      have := hsteer m (Nat.one_le_iff_ne_zero.2 hm0) hm
      have := Real.rpow_nonneg (hA (m - 1) (by omega)) (1 / 6 : ℝ)
      positivity

end TowerData

/-- For shears with nonnegative clocks and directions ordered against `w`, the stretching rate of
`w` under the class `M` gradient plus an error `E` lies between `-‖E‖` and `∑ Ωᵢ det(w, vᵢ) + ‖E‖`.
-/
theorem orr_rate_pointwise (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (m : ℕ)
    (hv : ∀ i < m, ‖v i‖ = 1) (w : R2)
    (hw : ‖w‖ = 1) (E : R2 →L[ℝ] R2) (hΩ : ∀ i < m, 0 ≤ Ωv i)
    (hord : ∀ i < m, 0 ≤ inner ℝ (v i) w ∧ 0 ≤ det2 w (v i)) :
    -‖E‖ ≤ -inner ℝ w ((classMGradient a Ωv v m + E) w) ∧
      -inner ℝ w ((classMGradient a Ωv v m + E) w) ≤
        (∑ i ∈ Finset.range m, Ωv i * det2 w (v i)) + ‖E‖ := by
  obtain ⟨h0, -⟩ := classM_rates a Ωv v m w hw
  have e0 : inner ℝ w ((classMGradient a Ωv v m + E) w) =
      inner ℝ w (classMGradient a Ωv v m w) + inner ℝ w (E w) := by
    rw [add_apply, inner_add_right]
  have hE : |inner ℝ w (E w)| ≤ ‖E‖ := by
    calc |inner ℝ w (E w)| ≤ ‖w‖ * ‖E w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖E‖ * ‖w‖) := mul_le_mul_of_nonneg_left (E.le_opNorm w) (norm_nonneg _)
      _ = ‖E‖ := by rw [hw]; ring
  obtain ⟨hE1, hE2⟩ := abs_le.1 hE
  have hS0 : 0 ≤ ∑ i ∈ Finset.range m, Ωv i * (inner ℝ (v i) w * det2 w (v i)) :=
    Finset.sum_nonneg fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      exact mul_nonneg (hΩ i hi') (mul_nonneg (hord i hi').1 (hord i hi').2)
  have hS1 : ∑ i ∈ Finset.range m, Ωv i * (inner ℝ (v i) w * det2 w (v i)) ≤
      ∑ i ∈ Finset.range m, Ωv i * det2 w (v i) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      have hcs : inner ℝ (v i) w ≤ 1 := by
        calc inner ℝ (v i) w ≤ ‖v i‖ * ‖w‖ := real_inner_le_norm _ _
          _ = 1 := by rw [hv i hi', hw]; ring
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hord i hi').2 hcs) (hΩ i hi')
  rw [e0]
  constructor <;> linarith

/-- The difference of the turning rates of two consecutive unit covectors, written as the change of
the shear terms, the change of the common error and the extra error of the newer layer. -/
theorem consec_rate_identity (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (j : ℕ)
    (Ec Eo : R2 →L[ℝ] R2) (wj wj1 : R2)
    (hwj : ‖wj‖ = 1) (hwj1 : ‖wj1‖ = 1) :
    (-inner ℝ wj ((classMGradient a Ωv v j + Ec) (perp wj))) -
        (-inner ℝ wj1 ((classMGradient a Ωv v (j + 1) + (Ec + Eo)) (perp wj1))) =
      ((∑ i ∈ Finset.range j, Ωv i * (det2 wj (v i) ^ 2 - det2 wj1 (v i) ^ 2)) -
        Ωv j * det2 wj1 (v j) ^ 2) +
        (inner ℝ wj1 (Ec (perp wj1)) - inner ℝ wj (Ec (perp wj))) +
          inner ℝ wj1 (Eo (perp wj1)) := by
  obtain ⟨-, h0⟩ := classM_rates a Ωv v j wj hwj
  obtain ⟨-, h1⟩ := classM_rates a Ωv v (j + 1) wj1 hwj1
  have e0 : inner ℝ wj ((classMGradient a Ωv v j + Ec) (perp wj)) =
      inner ℝ wj (classMGradient a Ωv v j (perp wj)) + inner ℝ wj (Ec (perp wj)) := by
    rw [add_apply, inner_add_right]
  have e1 : inner ℝ wj1 ((classMGradient a Ωv v (j + 1) + (Ec + Eo)) (perp wj1)) =
      inner ℝ wj1 (classMGradient a Ωv v (j + 1) (perp wj1)) +
        (inner ℝ wj1 (Ec (perp wj1)) + inner ℝ wj1 (Eo (perp wj1))) := by
    rw [add_apply, add_apply, inner_add_right, inner_add_right]
  rw [Finset.sum_range_succ] at h1
  rw [e0, e1]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- The turning rate of a unit vector under an error map `Ec` is `2 ‖Ec‖`-Lipschitz in its angle. -/
theorem common_error_bound (Ec : R2 →L[ℝ] R2) (φ φ' : ℝ) :
    |inner ℝ (Real.cos φ' • e 0 + Real.sin φ' • e 1)
        (Ec (perp (Real.cos φ' • e 0 + Real.sin φ' • e 1))) -
        inner ℝ (Real.cos φ • e 0 + Real.sin φ • e 1)
          (Ec (perp (Real.cos φ • e 0 + Real.sin φ • e 1)))| ≤
      2 * ‖Ec‖ * |φ - φ'| := by
  set S : R2 →L[ℝ] R2 := (1 / 2 : ℝ) • (Ec + ContinuousLinearMap.adjoint Ec) with hS
  set A : R2 →L[ℝ] R2 := (1 / 2 : ℝ) • (Ec - ContinuousLinearMap.adjoint Ec) with hA
  have hsplit : ∀ x : R2, Ec x = S x + A x := by
    intro x
    simp only [hS, hA, smul_apply, add_apply,
      sub_apply]
    module
  have hSsym : ∀ u v : R2, inner ℝ (S u) v = inner ℝ u (S v) := by
    intro u v
    simp only [hS, smul_apply, add_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, RCLike.conj_to_real]
    ring
  have hAanti : ∀ u v : R2, inner ℝ (A u) v = -inner ℝ u (A v) := by
    intro u v
    simp only [hA, smul_apply, sub_apply, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right, RCLike.conj_to_real]
    ring
  have hunit : ∀ ψ : ℝ, ‖Real.cos ψ • (e 0 : R2) + Real.sin ψ • e 1‖ = 1 := by
    intro ψ
    have h2 : ‖Real.cos ψ • (e 0 : R2) + Real.sin ψ • e 1‖ ^ 2 = 1 := by
      rw [BoussinesqBlowup.normSq_coord]
      simp [e, Real.cos_sq_add_sin_sq]
    rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]
  set f : R2 := Real.cos φ • e 0 + Real.sin φ • e 1 with hf
  set f' : R2 := Real.cos φ' • e 0 + Real.sin φ' • e 1 with hf'
  have hanti := rotation_rate_antisym A hAanti f f' (hunit φ) (hunit φ')
  have hsym := rotation_rate_sym_lipschitz S hSsym φ φ'
  rw [← hf, ← hf'] at hsym
  have hnormS : ‖S‖ ≤ ‖Ec‖ := by
    rw [hS, norm_smul]
    calc ‖(1 / 2 : ℝ)‖ * ‖Ec + ContinuousLinearMap.adjoint Ec‖
        ≤ ‖(1 / 2 : ℝ)‖ * (‖Ec‖ + ‖ContinuousLinearMap.adjoint Ec‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖Ec‖ := by rw [LinearIsometryEquiv.norm_map]; norm_num; ring
  have key : inner ℝ f' (Ec (perp f')) - inner ℝ f (Ec (perp f)) =
      inner ℝ (S f') (perp f') - inner ℝ (S f) (perp f) := by
    rw [hsplit (perp f'), hsplit (perp f), inner_add_right, inner_add_right,
        ← hSsym, ← hSsym, hanti]
    ring
  rw [key, abs_sub_comm]
  refine hsym.trans ?_
  have habs : 0 ≤ |φ - φ'| := abs_nonneg _
  nlinarith

/-- The sign and size of the shear part in `consec_rate_identity`: it is nonpositive and bounded
below by minus the shear terms. -/
theorem consec_classM_bounds (Ωv : ℕ → ℝ) (d₀ d₁ : ℕ → ℝ) (j : ℕ) (dj : ℝ) (hΩ : ∀ i ≤ j, 0 ≤ Ωv i)
    (hd : ∀ i < j, 0 ≤ d₀ i ∧ d₀ i ≤ d₁ i) :
    (∑ i ∈ Finset.range j, Ωv i * (d₀ i ^ 2 - d₁ i ^ 2)) - Ωv j * dj ^ 2 ≤ 0 ∧
      -((∑ i ∈ Finset.range j, Ωv i * ((d₁ i - d₀ i) * (d₁ i + d₀ i))) + Ωv j * dj ^ 2) ≤
        (∑ i ∈ Finset.range j, Ωv i * (d₀ i ^ 2 - d₁ i ^ 2)) - Ωv j * dj ^ 2 := by
  constructor
  · have h1 : ∑ i ∈ Finset.range j, Ωv i * (d₀ i ^ 2 - d₁ i ^ 2) ≤
        0 := Finset.sum_nonpos fun i hi ↦ by
      obtain ⟨h0, h01⟩ := hd i (Finset.mem_range.1 hi)
      have : d₀ i ^ 2 ≤ d₁ i ^ 2 := pow_le_pow_left₀ h0 h01 2
      exact mul_nonpos_of_nonneg_of_nonpos (hΩ i (Finset.mem_range.1 hi).le) (by linarith)
    have h2 : 0 ≤ Ωv j * dj ^ 2 := mul_nonneg (hΩ j le_rfl) (sq_nonneg _)
    linarith
  · have h : ∑ i ∈ Finset.range j, Ωv i * (d₀ i ^ 2 - d₁ i ^ 2) =
        -∑ i ∈ Finset.range j, Ωv i * ((d₁ i - d₀ i) * (d₁ i + d₀ i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h]; linarith

end TowerEstimates
end BoussinesqBlowup
