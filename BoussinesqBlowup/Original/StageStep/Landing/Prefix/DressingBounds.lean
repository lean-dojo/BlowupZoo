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
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates

public import BoussinesqBlowup.Original.StageStep.Landing.Prefix.LeverTilt

/-!
# The readings and the dressing bounds of the prefix

Collects the facts behind `reduced_dressed_prefix`: the bookkeeping of the recipe
(`reduced_dressed_prefix_aux_facts`), the parent's vorticity after parking
(`reduced_dressed_prefix_aux_lever`), the child's amplitude system
(`reduced_dressed_prefix_aux_child`) and the `C^1` smoothness of the tower readings that enter the
reduced state (`reduced_dressed_prefix_aux_smooth`). Under the fan, level and budget conditions it
bounds the dressing terms: the gradient size `reduced_dressed_prefix_aux_eps1` and the second and
third terms `reduced_dressed_prefix_aux_eps23`, computed in the frame of a covector.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer ReducedSystem

/-- The bookkeeping facts behind `reduced_dressed_prefix`: matching recipes for the parent and the
child, a nonvanishing parent wave vector, a negative parent amplitude, the angle range and a
positive gradient size at the manoeuvre start. -/
theorem reduced_dressed_prefix_aux_facts {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁)
    (hms : T'.manStart (k + 1) ≤ t₁)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwfc : (T'.bg (k + 1) t₁).WellFormed) (hA4c : 0 < T'.Aflat4 (k + 1))
    (hτ : ∀ u ∈ Icc (T.t k) t₁, |T'.tauTilt k u| < Real.pi / 2) :
    T'.t k = T.t k ∧ T.t k < T'.manStart (k + 1) ∧ T'.tIn k ≤ T'.t k ∧ T'.tIn (k + 1) = T'.t k ∧
    T'.tIn k + (T'.N (k - 1))⁻¹ ≤ T'.t k ∧ 0 < T'.N (k - 1) ∧ 0 < T'.Aflat4 k ∧
    0 < T'.Aflat4 (k + 1) ∧
    (T'.bg k t₁).WellFormed ∧ (T'.bg (k + 1) t₁).WellFormed ∧
    (∃ R : RecipeKin κ (T'.P k).M (T'.bg k t₁), T'.IsKinOn k t₁ R) ∧
    (∃ R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) t₁), T'.IsKinOn (k + 1) t₁ R) ∧
    (∀ u ∈ Icc (T'.tIn k) t₁, T'.xiN k u ≠ 0) ∧ (∀ u ∈ Icc (T'.t k) t₁, T'.Theta k u < 0) ∧
    (∀ u ∈ Icc (T'.t k) t₁, -(Real.pi / 2) < T'.phiAng k u) ∧
    0 < T'.Agrad k (T'.manStart (k + 1)) := by
  obtain ⟨hagree, -, -, htk1, htms, -, -, -, -, -, -, -, -, hkin⟩ := hrun
  have htk : T'.t k = T.t k := (hagree.times k le_rfl).1
  have htkm1 : T'.t (k - 1) = T.t (k - 1) := (hagree.times (k - 1) (Nat.sub_le k 1)).1
  have hbase : T'.base = T.base := hagree.base
  have hNeq : T'.N (k - 1) = T.N (k - 1) := by
    unfold Tower.TowerData.N
    rw [hbase]
    split_ifs with h
    · rfl
    · rw [(hagree.params (k - 1) (Nat.sub_le k 1)).1]
  obtain ⟨hred, -⟩ := hS
  have hmono : T.t (k - 1) < T.t k :=
    hred.t_mono (show k - 1 ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp) (by omega)
  have hink : T'.tIn k ≤ T'.t k := by
    change T'.t (k - 1) ≤ T'.t k
    rw [htkm1, htk]; exact hmono.le
  have hramp : T'.tIn k + (T'.N (k - 1))⁻¹ ≤ T'.t k := by
    change T'.t (k - 1) + (T'.N (k - 1))⁻¹ ≤ T'.t k
    rw [htkm1, htk, hNeq]
    exact hred.ramp_end k hk le_rfl
  have hN : 0 < T'.N (k - 1) := by
    unfold Tower.TowerData.N
    split_ifs
    · exact T'.base.N0_pos
    · exact Real.exp_pos _
  have ht1 : t₁ ∈ Icc (T.t k) t₁ := ⟨htk1, le_rfl⟩
  obtain ⟨hcond, hpde1, -⟩ := hrec t₁ ht1
  obtain ⟨R', hK', hAmp, K, hS4, hG, -⟩ := (hpde1 k hk le_rfl).1
  have hwfk : (T'.bg k t₁).WellFormed := hS4.wf
  have hkt1 : T'.tIn k ≤ t₁ := hink.trans (htk ▸ htk1)
  have hAf : (T'.bg k t₁).Aflat = T'.Aflat4 k := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left hkt1]
  have hA4k : 0 < T'.Aflat4 k := by rw [← hAf]; linarith [hG.Aflat.1]
  obtain ⟨Rk, hKk, -⟩ := hkin k hk (by omega)
  obtain ⟨Rc, hKc, -⟩ := hkin (k + 1) (by omega) le_rfl
  have hxik : ∀ u ∈ Icc (T'.tIn k) t₁, T'.xiN k u ≠ 0 :=
    (TowerEstimates.TowerData.xiN_transport T' k hk t₁ R' hK' hwfk).2.2
  have hAwin := hcond.2.2.2.2.1
  have hAflat_pos : 0 < T'.Aflat k := by
    obtain ⟨h1, -⟩ := hAwin (T.t k) ⟨le_rfl, htk1⟩
    by_contra hle
    push Not at hle
    have h0 : T'.Aflat k = 0 :=
      le_antisymm hle (by unfold Tower.TowerData.Aflat Tower.TowerData.Agrad; positivity)
    rw [h0, div_zero] at h1
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  have hApos : ∀ u ∈ Icc (T.t k) t₁, 0 < T'.Agrad k u := by
    intro u hu
    obtain ⟨h1, -⟩ := hAwin u hu
    rw [le_div_iff₀ hAflat_pos] at h1
    nlinarith [Real.exp_pos (-(1e-6 : ℝ))]
  have hk0 : k ≠ 0 := by omega
  have hθs : 0 < (T'.P k).thetaSeed := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hΘ : ∀ u ∈ Icc (T'.t k) t₁, T'.Theta k u < 0 := by
    intro u hu
    have huT : u ∈ Icc (T.t k) t₁ := by rw [← htk]; exact hu
    have hne : T'.Theta k u ≠ 0 := by
      intro h0
      have h := hApos u huT
      unfold Tower.TowerData.Agrad at h
      rw [h0, abs_zero, zero_mul] at h
      exact lt_irrefl _ h
    have hw1 : T'.ramp k u = 1 :=
      (Layer.ramp_flat Pr (T'.bg k t₁) (T'.N (k - 1)) hN u).2
        (show T'.tIn k + (T'.N (k - 1))⁻¹ ≤ u by linarith [hu.1])
    have huera : u ∈ Icc (T'.tIn k) t₁ := ⟨hink.trans hu.1, hu.2⟩
    have htin : T'.tIn k ∈ Icc (T'.tIn k) t₁ := ⟨le_rfl, hkt1⟩
    have hg0 : 0 ≤ T'.growth k u := by
      have h := (hAmp u huera).1
      have heq : R'.growth u = T'.growth k u := by
        change R'.Rhat u (T'.tIn k) (e 0) 0 = T'.Rhat k u (T'.tIn k) (e 0) 0
        rw [hK'.Rhat_eq _ htin _ huera]
      rwa [heq] at h
    have hT : T'.Theta k u = -((T'.P k).thetaSeed * T'.growth k u) := by
      unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right hk0, hw1]; ring
    rw [hT] at hne ⊢
    have hg1 : T'.growth k u ≠ 0 := by grind
    have hgpos : 0 < T'.growth k u := lt_of_le_of_ne hg0 (Ne.symm hg1)
    nlinarith
  have hφ : ∀ u ∈ Icc (T'.t k) t₁, -(Real.pi / 2) < T'.phiAng k u := by
    intro u hu
    have huT : u ∈ Icc (T.t k) t₁ := by rw [← htk]; exact hu
    have h0 := hxik u ⟨hink.trans hu.1, hu.2⟩
    have h := (TowerEstimates.lab_angle_of_tilt (T'.xiN k u) h0 (hτ u huT)).1
    have hlt := (abs_lt.1 (hτ u huT)).1
    change -(Real.pi / 2) < Complex.arg (T'.zc k u)
    have harg : Complex.arg (T'.zc k u) = T'.tauTilt k u + Real.pi / 2 := h
    rw [harg]
    linarith [Real.pi_pos]
  have hAms : 0 < T'.Agrad k (T'.manStart (k + 1)) := hApos _ ⟨htms.le, hms⟩
  exact ⟨htk, htms, hink, rfl, hramp, hN, hA4k, hA4c, hwfk, hwfc, ⟨Rk, hKk⟩,
      ⟨Rc, hKc⟩, hxik, hΘ, hφ, hAms⟩

/-- After parking, the parent's vorticity has derivative `κ Agrad k sin (tauTilt k)`, the torque of
its tilted temperature gradient. -/
theorem reduced_dressed_prefix_aux_lever {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hκ : 0 < κ) (t₁ : ℝ) (R : RecipeKin κ (T'.P k).M (T'.bg k t₁)) (hK : T'.IsKinOn k t₁ R)
    (hwf : (T'.bg k t₁).WellFormed)
    (hA4 : 0 < T'.Aflat4 k) (hN : 0 < T'.N (k - 1)) (hrampk : T'.tIn k + (T'.N (k - 1))⁻¹ ≤ T'.t k)
    (hxi : ∀ u ∈ Icc (T'.tIn k) t₁, T'.xiN k u ≠ 0) (hΘ : ∀ u ∈ Icc (T'.t k) t₁, T'.Theta k u < 0)
    (hφ : ∀ u ∈ Icc (T'.t k) t₁, -(Real.pi / 2) < T'.phiAng k u) :
    ∀ u ∈ Ioo (T'.t k) t₁, HasDerivAt (T'.Omega k)
      (κ * T'.Agrad k u * Real.sin (T'.tauTilt k u)) u := by
  intro u hu
  have hIcc : Icc (T'.bg k t₁).tIn (T'.bg k t₁).τ = Icc (T'.tIn k) t₁ := rfl
  have hcont := Layer.ampGen_coef_continuousOn (T'.bg k t₁) hwf κ (T'.P k).M R.Xt R.phase
  rw [hIcc] at hcont
  have hNk : 0 < T'.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T' k
  have hxi' : ∀ t' ∈ Icc (T'.tIn k) t₁, T'.xi k t' ≠ 0 := by
    intro t ht h0
    have h : T'.N k • T'.xiN k t = 0 := h0
    exact hxi t ht ((smul_eq_zero.1 h).resolve_left hNk.ne')
  have hNinv : 0 < (T'.N (k - 1))⁻¹ := inv_pos.2 hN
  have hu' : u ∈ Ioo (T'.tIn k + (T'.N (k - 1))⁻¹) t₁ := ⟨by linarith [hu.1], hu.2⟩
  obtain ⟨-, hode⟩ := TowerEstimates.TowerData.reduced_amplitude_exact T' k hk hκ hA4 t₁ R
      hK hN hxi' u hu'
  have hin : T'.tIn k ≤ T'.t k := by linarith
  have hne := hxi u ⟨hin.trans hu.1.le, hu.2.le⟩
  obtain ⟨hc, -, htilt⟩ := TowerEstimates.tilt_geometry (T'.xiN k u) hne
  have hτeq : T'.tauTilt k u = T'.phiAng k u - Real.pi / 2 := htilt (hφ u ⟨hu.1.le, hu.2.le⟩)
  have hcos : Real.cos (T'.phiAng k u) = -Real.sin (T'.tauTilt k u) := by
    rw [hτeq, ← Real.cos_add_pi_div_two]; ring_nf
  have hx0 : (T'.xi k u) 0 = T'.N k * (‖T'.xiN k u‖ * -Real.sin (T'.tauTilt k u)) := by
    rw [← hcos]
    change (T'.N k • T'.xiN k u) 0 = _
    rw [PiLp.smul_apply, smul_eq_mul]
    exact congrArg _ hc
  have hnorm : ‖T'.xi k u‖ = T'.N k * ‖T'.xiN k u‖ := by
    change ‖T'.N k • T'.xiN k u‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNk]
  have hAg : T'.Agrad k u = -T'.Theta k u * (T'.N k * ‖T'.xiN k u‖) := by
    unfold Tower.TowerData.Agrad; rw [hnorm, abs_of_neg (hΘ u ⟨hu.1.le, hu.2.le⟩)]
  refine hode.congr_deriv ?_
  rw [hx0, hAg]; ring

/-- The child's growth and `whatD` solve its amplitude system with the coefficients read off the
tower. -/
theorem reduced_dressed_prefix_aux_child {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (k : ℕ) (t₁ : ℝ)
    (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) t₁)) (hK : T'.IsKinOn (k + 1) t₁ R) :
    ∀ u ∈ Ioo (T'.tIn (k + 1)) t₁,
      HasDerivAt (T'.growth (k + 1))
        ((T'.bg (k + 1) t₁).sigma κ *
          (-(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u)) /
            (‖T'.xiN (k + 1) u‖ ^ 2 * T'.Aflat4 (k + 1))) *
          T'.whatD (k + 1) u) u ∧
      HasDerivAt (T'.whatD (k + 1))
        ((T'.bg (k + 1) t₁).sigma κ * (T'.xiN (k + 1) u) 0 * T'.growth (k + 1) u) u := by
  intro u hu
  have hm1 : 1 ≤ k + 1 := by omega
  have hm0 : k + 1 ≠ 0 := by omega
  have hIcc : Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ = Icc (T'.tIn (k + 1)) t₁ := rfl
  have huJ : u ∈ Icc (T'.tIn (k + 1)) t₁ := ⟨hu.1.le, hu.2.le⟩
  have hsJ : T'.tIn (k + 1) ∈ Icc (T'.tIn (k + 1)) t₁ := ⟨le_rfl, hu.1.le.trans hu.2.le⟩
  have hJ : Icc (T'.tIn (k + 1)) t₁ ∈ nhds u := Icc_mem_nhds hu.1 hu.2
  have hG : (T'.bg (k + 1) t₁).G u = T'.Glt (k + 1) u := by
    simp only [Tower.TowerData.Glt, Background.G, Tower.TowerData.bg, min_self, min_eq_left hu.2.le]
  have hAf : (T'.bg (k + 1) t₁).Aflat = T'.Aflat4 (k + 1) := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (hu.1.le.trans hu.2.le)]
  have hX : Analysis.Poly.eval (R.Xt u) = T'.X (k + 1) u := by
    funext x; exact hK.X_eq u huJ x
  have hxiN : Layer.xiN R.Xt u = T'.xiN (k + 1) u := by
    rw [Tower.TowerData.xiN, ite_eq_right hm0, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hP := R.prop
  rw [hIcc] at hP
  have hprop := hP.eqn (T'.tIn (k + 1)) hsJ u huJ
  have hRT : HasDerivWithinAt (fun τ ↦ T'.Rhat (k + 1) τ (T'.tIn (k + 1)))
      (((T'.bg (k + 1) t₁).sigma κ • ampGen (aCoef (T'.bg (k + 1) t₁) R.Xt u) (bCoef R.Xt u)).comp
        (R.Rhat u (T'.tIn (k + 1)))) (Icc (T'.tIn (k + 1)) t₁) u :=
    hprop.congr_of_mem (fun τ hτ ↦ (hK.Rhat_eq (T'.tIn (k + 1)) hsJ τ hτ).symm) huJ
  have hRY : T'.Rhat (k + 1) u (T'.tIn (k + 1)) = R.Rhat u (T'.tIn (k + 1)) :=
    (hK.Rhat_eq _ hsJ _ huJ).symm
  have hvec : HasDerivWithinAt (fun τ ↦ T'.Rhat (k + 1) τ (T'.tIn (k + 1)) (e 0))
      ((((T'.bg (k + 1) t₁).sigma κ • ampGen (aCoef (T'.bg (k + 1) t₁) R.Xt u) (bCoef R.Xt u)).comp
        (R.Rhat u (T'.tIn (k + 1)))) (e 0)) (Icc (T'.tIn (k + 1)) t₁) u := by
    simpa using hRT.clm_apply (hasDerivWithinAt_const u (Icc (T'.tIn (k + 1)) t₁) (e 0))
  have hgrowth : HasDerivWithinAt (T'.growth (k + 1))
      ((T'.bg (k + 1) t₁).sigma κ * (aCoef (T'.bg (k + 1) t₁) R.Xt u * T'.whatD (k + 1) u))
      (Icc (T'.tIn (k + 1)) t₁) u := by
    have hg := hasDerivWithinAt_apply_coord hvec 0
    have hfun : T'.growth (k + 1) = fun τ ↦ T'.Rhat (k + 1) τ (T'.tIn (k + 1)) (e 0) 0 := rfl
    rw [hfun]
    refine hg.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1, ← hRY]
    rfl
  have hwhat : HasDerivWithinAt (T'.whatD (k + 1))
      ((T'.bg (k + 1) t₁).sigma κ * (bCoef R.Xt u * T'.growth (k + 1) u))
        (Icc (T'.tIn (k + 1)) t₁) u := by
    have hg := hasDerivWithinAt_apply_coord hvec 1
    have hfun : T'.whatD (k + 1) = fun τ ↦ T'.Rhat (k + 1) τ (T'.tIn (k + 1)) (e 0) 1 := rfl
    rw [hfun]
    refine hg.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2, ← hRY]
    rfl
  have ha : aCoef (T'.bg (k + 1) t₁) R.Xt u =
      -(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u)) /
        (‖T'.xiN (k + 1) u‖ ^ 2 * T'.Aflat4 (k + 1)) := by
    rw [aCoef, hxiN, hG, hAf]
  have hb : bCoef R.Xt u = T'.xiN (k + 1) u 0 := by
    rw [bCoef, hxiN]
  refine ⟨(hgrowth.hasDerivAt hJ).congr_deriv ?_, (hwhat.hasDerivAt hJ).congr_deriv ?_⟩
  · rw [ha]; ring
  · rw [hb]; ring

/-- A function with a continuous derivative within `[a, b]` is `C^1` there. -/
theorem reduced_dressed_prefix_aux_smooth_C1 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ}
    (hab : a < b) {f : ℝ → F} {f' : ℝ → F}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (hc : ContinuousOn f' (Icc a b)) :
    ContDiffOn ℝ 1 f (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin hU]
  refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr fun t ht ↦ (hd t ht).derivWithin (hU t ht)

/-- The unit frequency wave vector of a layer is `C^1` after its entry. -/
theorem reduced_dressed_prefix_aux_smooth_xi {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (m : ℕ) (hm : 1 ≤ m)
    (t₁ : ℝ) (R : RecipeKin κ (T'.P m).M (T'.bg m t₁)) (hK : T'.IsKinOn m t₁ R)
    (hwf : (T'.bg m t₁).WellFormed)
    {a : ℝ} (ha : T'.tIn m ≤ a) (hab : a < t₁) :
    ContDiffOn ℝ 1 (T'.xiN m) (Icc a t₁) := by
  have hsub : Icc a t₁ ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc ha le_rfl
  obtain ⟨htr, -, -⟩ := TowerEstimates.TowerData.xiN_transport T' m hm t₁ R hK hwf
  obtain ⟨-, hDc⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.site_gradients_traceless_aux T' m t₁ hwf
  have hd : ∀ t ∈ Icc a t₁, HasDerivWithinAt (T'.xiN m)
      (-(ContinuousLinearMap.adjoint (T'.Dlt m t)) (T'.xiN m t)) (Icc a t₁) t :=
    fun t ht ↦ (htr t (hsub ht)).mono hsub
  have hξc : ContinuousOn (T'.xiN m) (Icc a t₁) := fun t ht ↦ (hd t ht).continuousWithinAt
  have hadj : ContinuousOn (fun t ↦ ContinuousLinearMap.adjoint (T'.Dlt m t)) (Icc a t₁) :=
    (ContinuousLinearMap.adjoint : (R2 →L[ℝ] R2) ≃ₗᵢ⋆[ℝ] (R2 →L[ℝ] R2)).continuous.comp_continuousOn
      (hDc.mono hsub)
  exact reduced_dressed_prefix_aux_smooth_C1 hab hd (hadj.clm_apply hξc).neg

/-- The growth and `whatD` of a layer are `C^1` after its entry. -/
theorem reduced_dressed_prefix_aux_smooth_amp {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (m : ℕ)
    (t₁ : ℝ) (R : RecipeKin κ (T'.P m).M (T'.bg m t₁)) (hK : T'.IsKinOn m t₁ R)
    (hwf : (T'.bg m t₁).WellFormed)
    {a : ℝ} (ha : T'.tIn m ≤ a) (hab : a < t₁) :
    ContDiffOn ℝ 1 (T'.growth m) (Icc a t₁) ∧ ContDiffOn ℝ 1 (T'.whatD m) (Icc a t₁) := by
  have hIcc : Icc (T'.bg m t₁).tIn (T'.bg m t₁).τ = Icc (T'.tIn m) t₁ := rfl
  have hsub : Icc a t₁ ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc ha le_rfl
  have htin : T'.tIn m ∈ Icc (T'.tIn m) t₁ := ⟨le_rfl, ha.trans hab.le⟩
  have hprop := R.prop
  rw [hIcc] at hprop
  have hgen := Layer.ampGen_coef_continuousOn (T'.bg m t₁) hwf κ (T'.P m).M R.Xt R.phase
  rw [hIcc] at hgen
  have hd : ∀ t ∈ Icc a t₁, HasDerivWithinAt (fun τ ↦ R.Rhat τ (T'.tIn m))
      (((T'.bg m t₁).sigma κ • ampGen (aCoef (T'.bg m t₁) R.Xt t) (bCoef R.Xt t)).comp
        (R.Rhat t (T'.tIn m)))
      (Icc a t₁) t :=
    fun t ht ↦ (hprop.eqn _ htin t (hsub ht)).mono hsub
  have hRc : ContinuousOn (fun τ ↦ R.Rhat τ (T'.tIn m)) (Icc a t₁) :=
    fun t ht ↦ (hd t ht).continuousWithinAt
  have hC1 : ContDiffOn ℝ 1 (fun τ ↦ R.Rhat τ (T'.tIn m)) (Icc a t₁) :=
    reduced_dressed_prefix_aux_smooth_C1 hab hd ((hgen.mono hsub).clm_comp hRc)
  have hv : ContDiffOn ℝ 1 (fun τ ↦ R.Rhat τ (T'.tIn m) (e 0)) (Icc a t₁) :=
    hC1.clm_apply contDiffOn_const
  have h0 : ContDiffOn ℝ 1 (fun τ ↦ R.Rhat τ (T'.tIn m) (e 0) 0) (Icc a t₁) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  have h1 : ContDiffOn ℝ 1 (fun τ ↦ R.Rhat τ (T'.tIn m) (e 0) 1) (Icc a t₁) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  constructor
  · refine h0.congr fun t ht ↦ ?_
    change T'.Rhat m t (T'.tIn m) (e 0) 0 = R.Rhat t (T'.tIn m) (e 0) 0
    rw [hK.Rhat_eq _ htin _ (hsub ht)]
  · refine h1.congr fun t ht ↦ ?_
    change T'.Rhat m t (T'.tIn m) (e 0) 1 = R.Rhat t (T'.tIn m) (e 0) 1
    rw [hK.Rhat_eq _ htin _ (hsub ht)]

/-- The background temperature gradient of a layer is `C^1` in time after its entry. -/
theorem reduced_dressed_prefix_aux_smooth_G {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (m : ℕ) (t₁ : ℝ)
    (hwf : (T'.bg m t₁).WellFormed) {a : ℝ} (ha : T'.tIn m ≤ a) :
    ContDiffOn ℝ 1 (fun u ↦ T'.Glt m u) (Icc a t₁) := by
  have hIcc : Icc (T'.bg m t₁).tIn (T'.bg m t₁).τ = Icc (T'.tIn m) t₁ := rfl
  have hsub : Icc a t₁ ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc ha le_rfl
  have hG : ∀ u ∈ Icc a t₁, T'.Glt m u = (T'.bg m t₁).G u := fun u hu ↦ by
    simp only [Tower.TowerData.Glt, Background.G, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × R2 ↦ (T'.bg m t₁).Th z.1 z.2) (Icc (T'.tIn m) t₁ ×ˢ univ) := by
    have h := hwf.smoothTh; rw [hIcc] at h; exact h
  have hj := (Kit.fderiv_slice_contDiffOn (T'.bg m t₁).Th (T'.tIn m) t₁ hsm).2
  have hmap : MapsTo (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) (Icc a t₁)
      (Icc (T'.tIn m) t₁ ×ˢ univ) :=
    fun u hu ↦ ⟨hsub hu, mem_univ _⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ((u, (0 : R2)) : ℝ × R2)) :=
    contDiff_id.prodMk contDiff_const
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ fderiv ℝ ((T'.bg m t₁).Th u) 0) (Icc a t₁) :=
    hj.comp hφ.contDiffOn hmap
  have hF1 : ContDiffOn ℝ 1 (fun u ↦ fderiv ℝ ((T'.bg m t₁).Th u) 0) (Icc a t₁) :=
    hF.of_le (by simp)
  have hGf : ∀ u, (T'.bg m t₁).G u =
      (fderiv ℝ ((T'.bg m t₁).Th u) 0 (e 0)) • e 0 + (fderiv ℝ ((T'.bg m t₁).Th u) 0 (e 1)) • e 1 :=
        fun u ↦ rfl
  have h : ContDiffOn ℝ 1 (fun u ↦ (fderiv ℝ ((T'.bg m t₁).Th u) 0 (e 0)) • (e 0 : R2) +
      (fderiv ℝ ((T'.bg m t₁).Th u) 0 (e 1)) • (e 1 : R2)) (Icc a t₁) :=
    ((hF1.clm_apply contDiffOn_const).smul contDiffOn_const).add
      ((hF1.clm_apply contDiffOn_const).smul contDiffOn_const)
  exact h.congr fun u hu ↦ by rw [hG u hu, hGf]

/-- The tower readings that enter the reduced state, the parent's gradient size, vorticity and wave
vector, the child's wave vector, background gradient, tilt, growth and `whatD`, are `C^1` on
`[t k, t₁]`. -/
theorem reduced_dressed_prefix_aux_smooth {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (t₁ : ℝ) (htk : T'.t k < t₁)
    (Rk : RecipeKin κ (T'.P k).M (T'.bg k t₁)) (hKk : T'.IsKinOn k t₁ Rk)
    (hwfk : (T'.bg k t₁).WellFormed)
    (Rc : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) t₁)) (hKc : T'.IsKinOn (k + 1) t₁ Rc)
    (hwfc : (T'.bg (k + 1) t₁).WellFormed) (hmono : T'.tIn k ≤ T'.t k)
    (hN : 0 < T'.N (k - 1))
    (hrampk : T'.tIn k + (T'.N (k - 1))⁻¹ ≤ T'.t k)
    (hxik : ∀ u ∈ Icc (T'.tIn k) t₁, T'.xiN k u ≠ 0) (hΘ : ∀ u ∈ Icc (T'.t k) t₁, T'.Theta k u < 0)
    (hden : ∀ u ∈ Icc (T'.t k) t₁,
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) ≠ 0) :
    ContDiffOn ℝ 1 (T'.Agrad k) (Icc (T'.t k) t₁) ∧ ContDiffOn ℝ 1 (T'.Omega k) (Icc (T'.t k) t₁) ∧
    ContDiffOn ℝ 1 (T'.xiN k) (Icc (T'.t k) t₁) ∧
    ContDiffOn ℝ 1 (T'.xiN (k + 1)) (Icc (T'.t k) t₁) ∧
    ContDiffOn ℝ 1 (fun u ↦ T'.Glt (k + 1) u) (Icc (T'.t k) t₁) ∧
    ContDiffOn ℝ 1 (T'.childC k) (Icc (T'.t k) t₁) ∧
    ContDiffOn ℝ 1 (T'.growth (k + 1)) (Icc (T'.t k) t₁) ∧
    ContDiffOn ℝ 1 (T'.whatD (k + 1)) (Icc (T'.t k) t₁) := by
  have hk0 : k ≠ 0 := by omega
  have hinc : T'.tIn (k + 1) = T'.t k := rfl
  have hξk : ContDiffOn ℝ 1 (T'.xiN k) (Icc (T'.t k) t₁) :=
    reduced_dressed_prefix_aux_smooth_xi T' k hk t₁ Rk hKk hwfk hmono htk
  have hξc : ContDiffOn ℝ 1 (T'.xiN (k + 1)) (Icc (T'.t k) t₁) :=
    reduced_dressed_prefix_aux_smooth_xi T' (k + 1) (by omega) t₁ Rc hKc hwfc (le_of_eq hinc) htk
  obtain ⟨hgk, hwk⟩ := reduced_dressed_prefix_aux_smooth_amp T' k t₁ Rk hKk hwfk hmono htk
  obtain ⟨hgc, hwc⟩ := reduced_dressed_prefix_aux_smooth_amp T' (k + 1) t₁ Rc hKc hwfc
      (le_of_eq hinc) htk
  have hG := reduced_dressed_prefix_aux_smooth_G T' (k + 1) t₁ hwfc (le_of_eq hinc)
  have hw1 : ∀ u ∈ Icc (T'.t k) t₁, T'.ramp k u = 1 := fun u hu ↦
    (Layer.ramp_flat Pr (T'.bg k t₁) (T'.N (k - 1)) hN u).2 (show T'.tIn k + (T'.N (k - 1))⁻¹ ≤
      u by linarith [hu.1])
  have hTheta : ∀ u ∈ Icc (T'.t k) t₁, T'.Theta k u = -((T'.P k).thetaSeed * T'.growth k u) :=
    fun u hu ↦ by
    unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right hk0, hw1 u hu]; ring
  have hOmega : ∀ u ∈ Icc (T'.t k) t₁, T'.Omega k u =
      -(T'.nu k * ((T'.P k).thetaSeed * T'.whatD k u)) :=
    fun u hu ↦ by
      unfold Tower.TowerData.Omega Tower.TowerData.sgnAmp; rw [ite_eq_right hk0, hw1 u hu]; ring
  have hΩ : ContDiffOn ℝ 1 (T'.Omega k) (Icc (T'.t k) t₁) :=
    (contDiffOn_const.mul (contDiffOn_const.mul hwk)).neg.congr fun u hu ↦ hOmega u hu
  have hxi0 : ∀ u ∈ Icc (T'.t k) t₁, T'.xiN k u ≠ 0 := fun u hu ↦ hxik u ⟨hmono.trans hu.1, hu.2⟩
  have hnorm : ContDiffOn ℝ 1 (fun u ↦ ‖T'.xiN k u‖) (Icc (T'.t k) t₁) := hξk.norm ℝ hxi0
  have hAeq : ∀ u ∈ Icc (T'.t k) t₁, T'.Agrad k u =
      ((T'.P k).thetaSeed * T'.growth k u) * (|T'.N k| * ‖T'.xiN k u‖) :=
    fun u hu ↦ by
      unfold Tower.TowerData.Agrad
      rw [hTheta u hu, abs_neg, abs_of_nonneg, show T'.xi k u =
          T'.N k • T'.xiN k u from rfl, norm_smul,
        Real.norm_eq_abs]
      have := hΘ u hu
      rw [hTheta u hu] at this
      linarith
  have hA : ContDiffOn ℝ 1 (T'.Agrad k) (Icc (T'.t k) t₁) :=
    ((contDiffOn_const.mul hgk).mul (contDiffOn_const.mul hnorm)).congr fun u hu ↦ hAeq u hu
  have hperpC : ContDiff ℝ 1 (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : ContDiff ℝ 1 (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    have h0 : ContDiff ℝ 1 (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  have hunit : ContDiffOn ℝ 1 (fun u ↦ (‖T'.xiN k u‖)⁻¹ • T'.xiN k u) (Icc (T'.t k) t₁) :=
    (hnorm.inv fun u hu ↦ norm_ne_zero_iff.2 (hxi0 u hu)).smul hξk
  have hnum : ContDiffOn ℝ 1 (fun u ↦ inner ℝ (T'.xiN (k + 1) u) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u))
      (Icc (T'.t k) t₁) := hξc.inner ℝ hunit
  have hdenC : ContDiffOn ℝ 1 (fun u ↦
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u))
      (Icc (T'.t k) t₁) := (hperpC.comp_contDiffOn hξc).inner ℝ hunit
  have hC : ContDiffOn ℝ 1 (T'.childC k) (Icc (T'.t k) t₁) := by
    change ContDiffOn ℝ 1 (fun u ↦
        T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) u) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) /
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u)) (Icc (T'.t k) t₁)
    exact ((contDiffOn_const (c := T'.psi0 (k + 1))).mul hnum).div hdenC hden
  exact ⟨hA, hΩ, hξk, hξc, hG, hC, hgc, hwc⟩

/-- The torque of the reduced equation, evaluated at the parent's tilt and the child tilt and
multiplied by the cross component, is the first coordinate of the child's wave vector. -/
theorem reduced_dressed_prefix_aux_torque (ψ₀ : ℝ) (hψ : ψ₀ ≠ 0) (v w : R2) (hw : w ≠ 0)
    (hφ : -(Real.pi / 2) < Complex.arg ⟨w 0, w 1⟩)
    (hD : inner ℝ (perp v) ((‖w‖)⁻¹ • w) ≠ 0) :
    torque ψ₀ (Complex.arg (⟨w 0, w 1⟩ * (starRingEnd ℂ) Complex.I) / ψ₀)
        (ψ₀ * inner ℝ v ((‖w‖)⁻¹ • w) / inner ℝ (perp v) ((‖w‖)⁻¹ • w)) *
      inner ℝ (perp v) ((‖w‖)⁻¹ • w) = v 0 := by
  obtain ⟨hw0, hw1, htilt⟩ := TowerEstimates.tilt_geometry w hw
  set φ := Complex.arg ⟨w 0, w 1⟩
  set τ := Complex.arg (⟨w 0, w 1⟩ * (starRingEnd ℂ) Complex.I) with hτdef
  have hτ : τ = φ - Real.pi / 2 := htilt hφ
  have hφ' : φ = τ + Real.pi / 2 := by linarith
  have hcos : Real.cos φ = -Real.sin τ := by rw [hφ', Real.cos_add_pi_div_two]
  have hsin : Real.sin φ = Real.cos τ := by rw [hφ', Real.sin_add_pi_div_two]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hu0 : ((‖w‖)⁻¹ • w) 0 = -Real.sin τ := by
    rw [PiLp.smul_apply, smul_eq_mul, hw0, hcos]; field_simp
  have hu1 : ((‖w‖)⁻¹ • w) 1 = Real.cos τ := by
    rw [PiLp.smul_apply, smul_eq_mul, hw1, hsin]; field_simp
  have hin : inner ℝ v ((‖w‖)⁻¹ • w) = -(v 0 * Real.sin τ) + v 1 * Real.cos τ := by
    rw [BoussinesqBlowup.inner_coord, hu0, hu1]; ring
  have hDn : inner ℝ (perp v) ((‖w‖)⁻¹ • w) = v 1 * Real.sin τ + v 0 * Real.cos τ := by
    rw [BoussinesqBlowup.inner_coord, (Tower.frame2D_facts_aux_perp_coord v).1,
      (Tower.frame2D_facts_aux_perp_coord v).2, hu0, hu1]; ring
  rw [hin, hDn]
  rw [hDn] at hD
  set cN : ℝ := -(v 0 * Real.sin τ) + v 1 * Real.cos τ with hcN
  set Dn : ℝ := v 1 * Real.sin τ + v 0 * Real.cos τ with hDn'
  unfold torque
  have hc : ψ₀ * (τ / ψ₀) = τ := by field_simp
  rw [hc]
  have key : (Real.cos τ - ψ₀ * cN / Dn * Real.sin τ / ψ₀) * Dn =
      Dn * Real.cos τ - cN * Real.sin τ := by
    grind
  rw [key, hcN, hDn']
  linear_combination (v 0) * Real.sin_sq_add_cos_sq τ

/-- Under the fan budget, the parent's gradient size stays within `0.0014` of its value at the
manoeuvre start at `k = 1` and within `7.36e-4` for `k ≥ 2`, the bound on `ε₁`. -/
theorem reduced_dressed_prefix_aux_eps1 {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁)
    (hms : T'.manStart (k + 1) ≤ t₁)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hlevel : ∀ u ∈ Icc (T.t k) t₁, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u))
    (hwfc : (T'.bg (k + 1) t₁).WellFormed) (hA4c : 0 < T'.Aflat4 (k + 1))
    (hτ : ∀ u ∈ Icc (T.t k) t₁, |T'.tauTilt k u| < Real.pi / 2)
    (hfan : ManoeuvreFan Cε T' k (T'.manStart (k + 1)) t₁) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) t₁,
      (k = 1 → |T'.Agrad k u / T'.Agrad k (T'.manStart (k + 1)) - 1| ≤ 0.0014) ∧
      (2 ≤ k → |T'.Agrad k u / T'.Agrad k (T'.manStart (k + 1)) - 1| ≤ 7.36e-4) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨htk, htms, hink, _, hrampk, hN, hA4k, -, hwfk, -, ⟨Rk, hKk⟩, ⟨Rc, hKc⟩, hxik, hΘ, _, _⟩ :=
    reduced_dressed_prefix_aux_facts Cg Cε T T' k hk hS c βnext t₁ hrun hms hrec hwfc hA4c hτ
  obtain ⟨hlad, hfanu⟩ := hfan
  have htk' : T'.t k < T'.manStart (k + 1) := by rw [htk]; exact htms
  have htkt1 : T'.t k < t₁ := htk'.trans_le hms
  have hIccsub : Icc (T'.manStart (k + 1)) t₁ ⊆ Icc (T'.t k) t₁ := Icc_subset_Icc htk'.le le_rfl
  have hden : ∀ u ∈ Icc (T'.t k) t₁,
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) ≠ 0 := by
    intro u hu
    have hl := hlevel u (by rw [← htk]; exact hu)
    have hw : T'.xiN k u ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hl; exact lt_irrefl _ hl
    rw [inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hw)) hl.ne'
  obtain ⟨hAC, -, -, -, -, -, -, -⟩ :=
    reduced_dressed_prefix_aux_smooth T' k hk t₁ htkt1 Rk hKk hwfk Rc hKc hwfc hink hN
      hrampk hxik hΘ hden
  have hNk : 0 < T'.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T' k
  have hApos : ∀ u ∈ Icc (T'.t k) t₁, 0 < T'.Agrad k u := by
    intro u hu
    unfold Tower.TowerData.Agrad
    have h1 : 0 < |T'.Theta k u| := abs_pos.2 (hΘ u hu).ne
    have h2 : 0 < ‖T'.xi k u‖ := by
      change 0 < ‖T'.N k • T'.xiN k u‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNk]
      exact mul_pos hNk (norm_pos_iff.2 (hxik u ⟨hink.trans hu.1, hu.2⟩))
    exact mul_pos h1 h2
  obtain ⟨htrk, -, -⟩ := TowerEstimates.TowerData.xiN_transport T' k hk t₁ Rk hKk hwfk
  have hIcc : Icc (T'.bg k t₁).tIn (T'.bg k t₁).τ = Icc (T'.tIn k) t₁ := rfl
  have hcont := Layer.ampGen_coef_continuousOn (T'.bg k t₁) hwfk κ (T'.P k).M Rk.Xt Rk.phase
  rw [hIcc] at hcont
  have hxi' : ∀ t' ∈ Icc (T'.tIn k) t₁, T'.xi k t' ≠ 0 := by
    intro t ht h0
    have h : T'.N k • T'.xiN k t = 0 := h0
    exact hxik t ht ((smul_eq_zero.1 h).resolve_left hNk.ne')
  set B : ℝ := (if k = 1 then 0.0013 else 0.0007) with hB
  have hrate : ∀ s ∈ Ioo (T'.manStart (k + 1)) t₁, ∃ r,
      HasDerivAt (fun x ↦ Real.log (T'.Agrad k x)) r s ∧
      |r| * (t₁ - T'.manStart (k + 1)) ≤ B := by
    intro s hs
    have hsk : s ∈ Ioo (T'.t k) t₁ := ⟨htk'.trans hs.1, hs.2⟩
    have hskI : s ∈ Icc (T'.t k) t₁ := ⟨hsk.1.le, hsk.2.le⟩
    have hsT : s ∈ Icc (T.t k) t₁ := by rw [← htk]; exact hskI
    have hsera : s ∈ Icc (T'.tIn k) t₁ := ⟨hink.trans hsk.1.le, hsk.2.le⟩
    have hnhds : Icc (T'.tIn k) t₁ ∈ nhds s := Icc_mem_nhds (lt_of_le_of_lt hink hsk.1) hsk.2
    obtain ⟨hfan_s, hbud_s⟩ := hfanu s ⟨hs.1.le, hs.2.le⟩
    have hs' : s ∈ Ioo (T'.tIn k + (T'.N (k - 1))⁻¹) t₁ := ⟨by linarith [hsk.1], hsk.2⟩
    obtain ⟨hΘd, -⟩ := TowerEstimates.TowerData.reduced_amplitude_exact T' k hk hκ hA4k t₁ Rk
        hKk hN hxi' s hs'
    obtain ⟨-, -, hjets⟩ := hrec s hsT
    have hx0 := hxik s hsera
    have hφk : T'.phiAng k s ∈ Ioo 0 Real.pi := by
      have h := (TowerEstimates.lab_angle_of_tilt (T'.xiN k s) hx0 (hτ s hsT)).1
      have hlt := abs_lt.1 (hτ s hsT)
      have harg : T'.phiAng k s = T'.tauTilt k s + Real.pi / 2 := h
      rw [harg]; constructor <;> linarith
    obtain ⟨r, hr, hlo, hhi⟩ := TowerEstimates.TowerData.logAgrad_rate_bounds T' k (T'.epsJ Cε)
      (htrk s hsera) hΘd.hasDerivWithinAt (hΘ s hskI).ne hNk hx0
      (fun i hi ↦ hjets i hi.le) (fun i hi ↦ (hlad i hi).1) (fun i hi ↦ (hlad i hi).2) hφk
      (fun i hi ↦ ⟨(hfan_s i hi).1, (hfan_s i hi).2.1, (hfan_s i hi).2.2.1, (hfan_s i hi).2.2.2.1⟩)
      (fun i hi ↦ (hfan_s i hi).2.2.2.2)
    refine ⟨r, hr.hasDerivAt hnhds, ?_⟩
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range k,
        T'.Omega i s * Real.sin (T'.phiAng i s - T'.phiAng k s) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      obtain ⟨-, -, h3, h4, h5⟩ := hfan_s i hi'
      exact mul_nonneg h5 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos]))
    have hfeed : |(-(inner ℝ (perp (T'.xi k s)) (T'.Glt k s)) / ‖T'.xi k s‖ ^ 2 * T'.Omega k s) /
        T'.Theta k s| ≤
        ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s := by
      have hxs : 0 < ‖T'.xi k s‖ := norm_pos_iff.2 (hxi' s hsera)
      have hΘs : 0 < |T'.Theta k s| := abs_pos.2 (hΘ s hskI).ne
      have hin : |inner ℝ (perp (T'.xi k s)) (T'.Glt k s)| ≤ ‖T'.xi k s‖ * ‖T'.Glt k s‖ := by
        calc _ ≤ ‖perp (T'.xi k s)‖ * ‖T'.Glt k s‖ := abs_real_inner_le_norm _ _
          _ = _ := by rw [Tower.frame2D_facts_aux_norm_perp]
      unfold Tower.TowerData.Agrad
      rw [abs_div, abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hxs 2),
          div_le_div_iff₀ hΘs (mul_pos hΘs hxs)]
      have : |inner ℝ (perp (T'.xi k s)) (T'.Glt k s)| / ‖T'.xi k s‖ ^ 2 * |T'.Omega k s| *
          (|T'.Theta k s| * ‖T'.xi k s‖)
          = (|inner ℝ (perp (T'.xi k s)) (T'.Glt k s)| * |T'.Omega k s| * |T'.Theta k s|) /
            ‖T'.xi k s‖ := by
        field_simp
      rw [this, div_le_iff₀ hxs]
      have hΩ0 := abs_nonneg (T'.Omega k s)
      nlinarith [mul_le_mul_of_nonneg_right hin (mul_nonneg hΩ0 hΘs.le)]
    have habs : |r| ≤ ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s +
        (∑ i ∈ Finset.range k, T'.Omega i s * Real.sin (T'.phiAng i s - T'.phiAng k s)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) := by
      have hf := abs_le.1 hfeed
      rw [abs_le]; constructor <;> linarith [hf.1, hf.2]
    have hlen : 0 ≤ t₁ - T'.manStart (k + 1) := by linarith
    calc |r| * (t₁ - T'.manStart (k + 1)) ≤ _ * (t₁ - T'.manStart (k + 1)) :=
        mul_le_mul_of_nonneg_right habs hlen
      _ ≤ B := hbud_s
  have hBpos : 0 ≤ B := by rw [hB]; split_ifs <;> norm_num
  have hB' : B ≤ 0.0013 := by rw [hB]; split_ifs <;> norm_num
  intro u hu
  rcases eq_or_lt_of_le hu.1 with heq | hlt
  · rw [← heq, div_self (hApos _ ⟨htk'.le, hms⟩).ne']
    norm_num
  have hlen : 0 < t₁ - T'.manStart (k + 1) := by linarith [hu.2]
  have hcontL : ContinuousOn (fun x ↦ Real.log (T'.Agrad k x)) (Icc (T'.manStart (k + 1)) u) :=
    (hAC.continuousOn.mono (Icc_subset_Icc htk'.le hu.2)).log fun x hx ↦
      (hApos x ⟨htk'.le.trans hx.1, hx.2.trans hu.2⟩).ne'
  have hd : ∀ s ∈ Ioo (T'.manStart (k + 1)) u, ∃ r,
      HasDerivAt (fun x ↦ Real.log (T'.Agrad k x)) r s ∧
      -(B / (t₁ - T'.manStart (k + 1))) ≤ r ∧ r ≤ B / (t₁ - T'.manStart (k + 1)) := by
    intro s hs
    obtain ⟨r, hr, hrb⟩ := hrate s ⟨hs.1, hs.2.trans_le hu.2⟩
    have : |r| ≤ B / (t₁ - T'.manStart (k + 1)) := by rw [le_div_iff₀ hlen]; exact hrb
    exact ⟨r, hr, (abs_le.1 this).1, (abs_le.1 this).2⟩
  obtain ⟨h1, h2⟩ := TowerEstimates.increment_of_rate _ (T'.manStart (k + 1)) u _ _ hcontL hd u
      ⟨hlt.le, le_rfl⟩
  have hfrac : B / (t₁ - T'.manStart (k + 1)) * (u - T'.manStart (k + 1)) ≤ B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlen]; nlinarith [hu.2]
  set Δ := Real.log (T'.Agrad k u) - Real.log (T'.Agrad k (T'.manStart (k + 1))) with hΔ
  have hΔle : Δ ≤ B := h2.trans hfrac
  have hratio : T'.Agrad k u / T'.Agrad k (T'.manStart (k + 1)) = Real.exp Δ := by
    rw [hΔ, Real.exp_sub, Real.exp_log (hApos u (hIccsub hu)),
        Real.exp_log (hApos _ ⟨htk'.le, hms⟩)]
  rw [hratio]
  have hup : Real.exp Δ - 1 ≤ Real.exp B - 1 := by linarith [Real.exp_le_exp.2 hΔle]
  have hdn : -B ≤ Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
  have hBpos' : 0 < B := by rw [hB]; split_ifs <;> norm_num
  have hexpB : Real.exp B ≤ 1 / (1 - B) :=
    (Real.exp_bound_div_one_sub_of_interval' (x := B) hBpos' (by linarith)).le
  constructor
  · intro hk1
    have hBv : B = 0.0013 := by rw [hB, ite_eq_left hk1]
    rw [hBv] at hup hdn hexpB
    rw [abs_le]; constructor
    · linarith
    · have : (1 : ℝ) / (1 - 0.0013) ≤ 1 + 0.0014 := by norm_num
      linarith
  · intro hk2
    have hk1 : ¬ k = 1 := by omega
    have hBv : B = 0.0007 := by rw [hB, ite_eq_right hk1]
    rw [hBv] at hup hdn hexpB
    rw [abs_le]; constructor
    · linarith
    · have : (1 : ℝ) / (1 - 0.0007) ≤ 1 + 7.36e-4 := by norm_num
      linarith

/-- The perpendicular preserves inner products. -/
theorem reduced_dressed_prefix_aux_eps23_pp (a b : R2) : inner ℝ (perp a) (perp b) =
    inner ℝ a b := by
  rw [BoussinesqBlowup.inner_coord, BoussinesqBlowup.inner_coord,
      (Tower.frame2D_facts_aux_perp_coord a).1,
    (Tower.frame2D_facts_aux_perp_coord a).2, (Tower.frame2D_facts_aux_perp_coord b).1,
      (Tower.frame2D_facts_aux_perp_coord b).2]
  ring

/-- An entry `⟨x, M y⟩` between unit vectors is at most `‖M‖`. -/
theorem reduced_dressed_prefix_aux_eps23_entry (M : R2 →L[ℝ] R2) (x y : R2) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) :
    |inner ℝ x (M y)| ≤ ‖M‖ := by
  calc |inner ℝ x (M y)| ≤ ‖x‖ * ‖M y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖M‖ * ‖y‖) := by gcongr; exact M.le_opNorm y
    _ = ‖M‖ := by rw [hx, hy]; ring

/-- The shear `v ⊗ v^⊥` applied to `x` is `⟨v, x⟩ v^⊥`. -/
theorem reduced_dressed_prefix_aux_eps23_P (v x : R2) :
    (ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) x = inner ℝ v x • perp v := by rfl

/-- The orthonormal frame `w`, `w^⊥` of a nonzero vector after normalisation. -/
theorem reduced_dressed_prefix_aux_eps23_frame (w : R2) (hw : w ≠ 0) :
    w = ‖w‖ • unitVec w ∧ ‖unitVec w‖ = 1 ∧ inner ℝ (unitVec w) (unitVec w) = 1 ∧
    inner ℝ (perp (unitVec w)) (perp (unitVec w)) = 1 ∧ inner ℝ (unitVec w) (perp (unitVec w)) = 0 ∧
    inner ℝ (perp (unitVec w)) (unitVec w) = 0 ∧ ‖perp (unitVec w)‖ = 1 := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : ‖unitVec w‖ = 1 := Tower.frame2D_facts_aux_unit_norm w hw
  refine ⟨?_, h1, ?_, ?_, Tower.frame2D_facts_aux_inner_self_perp _, ?_, ?_⟩
  · unfold unitVec; rw [smul_smul, one_div, mul_inv_cancel₀ hn, one_smul]
  · rw [real_inner_self_eq_norm_sq, h1]; norm_num
  · rw [reduced_dressed_prefix_aux_eps23_pp, real_inner_self_eq_norm_sq, h1]; norm_num
  · rw [real_inner_comm]; exact Tower.frame2D_facts_aux_inner_self_perp _
  · rw [Tower.frame2D_facts_aux_norm_perp, h1]

/-- Entries of a matrix in the frame of `w` scale with `‖w‖^2` against the unit frame. -/
theorem reduced_dressed_prefix_aux_eps23_scale (M : R2 →L[ℝ] R2) (w : R2) (hw : w ≠ 0) :
    inner ℝ w (M w) = ‖w‖ ^ 2 * inner ℝ (unitVec w) (M (unitVec w)) ∧
    inner ℝ (perp w) (M (perp w)) = ‖w‖ ^ 2 * inner ℝ (perp (unitVec w)) (M (perp (unitVec w))) ∧
    inner ℝ w (M (perp w)) = ‖w‖ ^ 2 * inner ℝ (unitVec w) (M (perp (unitVec w))) ∧
    inner ℝ (perp w) (M w) = ‖w‖ ^ 2 * inner ℝ (perp (unitVec w)) (M (unitVec w)) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  unfold unitVec
  simp only [Tower.frame2D_facts_aux_perp_smul, map_smul, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The algebraic identity that splits the child's coefficient rate into the strain difference of
the two backgrounds and the parent's own strain. -/
theorem reduced_dressed_prefix_aux_eps23_alg (ξ w : R2) (A₀ A₁ : R2 →L[ℝ] R2)
    (hD : inner ℝ (perp ξ) w ≠ 0) :
    (inner ℝ ξ (A₁ (perp w)) - inner ℝ (A₀ (perp ξ)) w) / inner ℝ (perp ξ) w +
      inner ℝ (A₀ w) w / ‖w‖ ^ 2 =
      (inner ℝ ξ w * inner ℝ w ((A₁ - A₀) (perp w)) - inner ℝ (perp ξ) w *
        inner ℝ (perp w) ((A₁ - A₀) (perp w))
        - inner ℝ (perp ξ) w * inner ℝ (perp w) (A₀ (perp w))) /
          (inner ℝ (perp ξ) w * ‖w‖ ^ 2) := by
  have hw : w ≠ 0 := by aesop
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := BoussinesqBlowup.normSq_coord w
  have hR : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [div_add_div _ _ hD hR, div_eq_div_iff (mul_ne_zero hD hR) (mul_ne_zero hD hR)]
  have hp : ∀ v : R2, perp v 0 = -(v 1) ∧ perp v 1 = v 0 := Tower.frame2D_facts_aux_perp_coord
  have cA : ∀ (M : R2 →L[ℝ] R2) (v : R2) (i : Fin 2), M v i = v 0 * M (e 0) i + v 1 * M (e 1) i :=
    clm_apply_eq_coord
  simp only [BoussinesqBlowup.inner_coord, sub_apply, PiLp.sub_apply, hw2]
  simp only [cA A₀ w, cA A₀ (perp ξ), cA A₀ (perp w), cA A₁ (perp w), (hp _).1, (hp _).2]
  ring

/-- The feed denominator at the child tilt `C = ψ0 ⟨ξ, u⟩ / ⟨ξ^⊥, u⟩` is `ψ0^2 ‖ξ‖^2 / ⟨ξ^⊥, u⟩^2`.
-/
theorem reduced_dressed_prefix_aux_eps23_feedDen (ψ₀ : ℝ) (ξ u : R2) (hu : ‖u‖ = 1)
    (hD : inner ℝ (perp ξ) u ≠ 0) :
    feedDen ψ₀ (ψ₀ * inner ℝ ξ u / inner ℝ (perp ξ) u) =
      ψ₀ ^ 2 * ‖ξ‖ ^ 2 / inner ℝ (perp ξ) u ^ 2 := by
  have hex := Tower.frame2D_facts_aux_expand u ξ hu
  have hns := Tower.frame2D_facts_aux_normsq_expand u hu (inner ℝ u ξ) (inner ℝ (perp u) ξ)
  rw [← hex] at hns
  have h1 : inner ℝ u ξ = inner ℝ ξ u := real_inner_comm _ _
  have h2 : inner ℝ (perp u) ξ = -inner ℝ (perp ξ) u := by
    rw [inner_perp_left u ξ, real_inner_comm (perp ξ) u]
  rw [h1, h2] at hns
  unfold feedDen
  rw [hns]
  field_simp
  ring

set_option maxHeartbeats 400000 in
-- 216719 heartbeats: 28 `linarith`, 13 `field_simp`, 11 `simp`; 571-line proof, 15-line statement
/-- Under the fan, level and lever cross conditions, the second and third dressing errors, the
relative deviations of the child's feed and torque coefficients, stay within their box bounds on the
manoeuvre. -/
theorem reduced_dressed_prefix_aux_eps23 {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁)
    (hms : T'.manStart (k + 1) ≤ t₁)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hψ₀ : 0 < T'.psi0 (k + 1))
    (hlevel : ∀ u ∈ Icc (T.t k) t₁, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u))
    (hwfc : (T'.bg (k + 1) t₁).WellFormed) (hA4c : 0 < T'.Aflat4 (k + 1))
    (hτ : ∀ u ∈ Icc (T.t k) t₁, |T'.tauTilt k u| < Real.pi / 2)
    (hfan : ManoeuvreFan Cε T' k (T'.manStart (k + 1)) t₁)
    (hlvl : ManoeuvreLevel Cε T' k (T'.manStart (k + 1)) t₁)
    (hcross : ∀ u ∈ Icc (T'.manStart (k + 1)) t₁, T'.LeverCross (T'.epsJ Cε) k u) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) t₁,
      let e2 := (T'.bg (k + 1) t₁).sigma κ *
          (-(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u)) /
              (‖T'.xiN (k + 1) u‖ ^ 2 * T'.Aflat4 (k + 1))) *
          feedDen (T'.psi0 (k + 1)) (T'.childC k u) /
              (T'.psi0 (k + 1) * T'.levelScale k * T'.varpiS k) - 1
      let e3 := T'.psi0 (k + 1) * T'.levelScale k * (T'.bg (k + 1) t₁).sigma κ *
          inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) / T'.varpiS k - 1
      (k = 1 → |e2| ≤ 0.0014 ∧ |e3| ≤ 0.0014) ∧ (2 ≤ k → |e2| ≤ 7.36e-4 ∧ |e3| ≤ 7.36e-4) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨htk, htms, hink, hinc, hrampk, hN, hA4k, -, hwfk, -, ⟨Rk, hKk⟩,
      ⟨Rc, hKc⟩, hxik, hΘ, _, hAms⟩ :=
    reduced_dressed_prefix_aux_facts Cg Cε T T' k hk hS c βnext t₁ hrun hms hrec hwfc hA4c hτ
  obtain ⟨hlad, hfanu⟩ := hfan
  have htk' : T'.t k < T'.manStart (k + 1) := by rw [htk]; exact htms
  have htkt1 : T'.t k < t₁ := htk'.trans_le hms
  have hIccsub : Icc (T'.manStart (k + 1)) t₁ ⊆ Icc (T'.t k) t₁ := Icc_subset_Icc htk'.le le_rfl
  have hIccsubT : Icc (T'.manStart (k + 1)) t₁ ⊆ Icc (T.t k) t₁ := by rw [← htk]; exact hIccsub
  have hmsI : T'.manStart (k + 1) ∈ Icc (T'.t k) t₁ := ⟨htk'.le, hms⟩
  have hNk : 0 < T'.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T' k
  set ξf : ℝ → R2 := T'.xiN (k + 1)
  set wf : ℝ → R2 := T'.xiN k
  set Df : ℝ → ℝ := fun s ↦ inner ℝ (perp (ξf s)) (wf s)
  set Dn : ℝ → ℝ := fun s ↦ inner ℝ (perp (ξf s)) ((‖wf s‖)⁻¹ • wf s)
  have hw0 : ∀ s ∈ Icc (T'.t k) t₁, wf s ≠ 0 := fun s hs ↦ hxik s ⟨hink.trans hs.1, hs.2⟩
  have hD0 : ∀ s ∈ Icc (T'.t k) t₁, 0 < Df s := fun s hs ↦ hlevel s (by rw [← htk]; exact hs)
  have hDnD : ∀ s ∈ Icc (T'.t k) t₁, Dn s = Df s / ‖wf s‖ := fun s _ ↦ by
    change inner ℝ (perp (ξf s)) ((‖wf s‖)⁻¹ • wf s) = inner ℝ (perp (ξf s)) (wf s) / ‖wf s‖
    rw [inner_smul_right, div_eq_inv_mul]
  have hDn0 : ∀ s ∈ Icc (T'.t k) t₁, 0 < Dn s := fun s hs ↦ by
    rw [hDnD s hs]; exact div_pos (hD0 s hs) (norm_pos_iff.2 (hw0 s hs))
  have hApos : ∀ u ∈ Icc (T'.t k) t₁, 0 < T'.Agrad k u := by
    intro u hu
    unfold Tower.TowerData.Agrad
    have h1 : 0 < |T'.Theta k u| := abs_pos.2 (hΘ u hu).ne
    have h2 : 0 < ‖T'.xi k u‖ := by
      change 0 < ‖T'.N k • T'.xiN k u‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNk]
      exact mul_pos hNk (norm_pos_iff.2 (hw0 u hu))
    exact mul_pos h1 h2
  have hûeq : ∀ s, unitVec (T'.xi k s) = unitVec (wf s) := fun s ↦
    TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ hNk _
  have hxis : ∀ s, (‖T'.xi k s‖)⁻¹ • T'.xi k s = unitVec (wf s) := fun s ↦ by
    rw [← hûeq s]; unfold unitVec; rw [one_div]
  have hû' : ∀ s, (‖wf s‖)⁻¹ • wf s = unitVec (wf s) := fun s ↦ by unfold unitVec; rw [one_div]
  have hden : ∀ u ∈ Icc (T'.t k) t₁,
      inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) ≠ 0 :=
    fun u hu ↦ (hDn0 u hu).ne'
  obtain ⟨hAC, -, hξkC, hξcC, -, -, -, -⟩ :=
    reduced_dressed_prefix_aux_smooth T' k hk t₁ htkt1 Rk hKk hwfk Rc hKc hwfc hink hN
      hrampk hxik hΘ hden
  have hperpC : ContDiff ℝ 1 (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    have h1 : ContDiff ℝ 1 (fun v : R2 ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    have h0 : ContDiff ℝ 1 (fun v : R2 ↦ v 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
    exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)
  have hDnC : ContinuousOn Dn (Icc (T'.t k) t₁) :=
    ((hperpC.comp_contDiffOn hξcC).inner ℝ
      (((hξkC.norm ℝ hw0).inv fun s hs ↦ norm_ne_zero_iff.2 (hw0 s hs)).smul
      hξkC)).continuousOn
  obtain ⟨htrc, -, -⟩ := TowerEstimates.TowerData.xiN_transport T' (k + 1) (by omega) t₁ Rc hKc hwfc
  obtain ⟨htrk, -, -⟩ := TowerEstimates.TowerData.xiN_transport T' k hk t₁ Rk hKk hwfk
  have hIcc : Icc (T'.bg k t₁).tIn (T'.bg k t₁).τ = Icc (T'.tIn k) t₁ := rfl
  have hcont := Layer.ampGen_coef_continuousOn (T'.bg k t₁) hwfk κ (T'.P k).M Rk.Xt Rk.phase
  rw [hIcc] at hcont
  have hxi' : ∀ t' ∈ Icc (T'.tIn k) t₁, T'.xi k t' ≠ 0 := by
    intro t ht h0
    have h : T'.N k • T'.xiN k t = 0 := h0
    exact hxik t ht ((smul_eq_zero.1 h).resolve_left hNk.ne')
  set B : ℝ := (if k = 1 then 0.0013 else 0.0007) with hB
  clear_value B
  have hBpos : 0 < B := by rw [hB]; split_ifs <;> norm_num
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = 2e-5 := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by rw [hf]; norm_num
  have hf1 : f < 1 := by rw [hf]; norm_num
  have hrate : ∀ s ∈ Ioo (T'.manStart (k + 1)) t₁,
      ∃ rA rD, HasDerivAt (fun x ↦ Real.log (T'.Agrad k x)) rA s ∧
      HasDerivAt (fun x ↦ Real.log (Dn x)) rD s ∧
        0 ≤ ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s +
          (∑ i ∈ Finset.range k, T'.Omega i s * Real.sin (T'.phiAng i s - T'.phiAng k s)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) ∧
        |rA| ≤ ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s +
          (∑ i ∈ Finset.range k, T'.Omega i s * Real.sin (T'.phiAng i s - T'.phiAng k s)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) ∧
        |rD| ≤ T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) +
          ∑ i ∈ Finset.range k, (|T'.Omega i s| *
            |inner ℝ (unitVec (T'.xi i s)) (unitVec (T'.xi k s)) *
              inner ℝ (unitVec (T'.xi i s)) (perp (unitVec (T'.xi k s)))| +
                T'.epsJ Cε i * T'.sigmaFlat i) := by
    intro s hs
    have hsk : s ∈ Ioo (T'.t k) t₁ := ⟨htk'.trans hs.1, hs.2⟩
    have hskI : s ∈ Icc (T'.t k) t₁ := ⟨hsk.1.le, hsk.2.le⟩
    have hsT : s ∈ Icc (T.t k) t₁ := by rw [← htk]; exact hskI
    have hsera : s ∈ Icc (T'.tIn k) t₁ := ⟨hink.trans hsk.1.le, hsk.2.le⟩
    have hserac : s ∈ Icc (T'.tIn (k + 1)) t₁ := by rw [hinc]; exact hskI
    have hnhds : Icc (T'.tIn k) t₁ ∈ nhds s := Icc_mem_nhds (lt_of_le_of_lt hink hsk.1) hsk.2
    have hnhdsc : Icc (T'.tIn (k + 1)) t₁ ∈ nhds s := by rw [hinc]; exact Icc_mem_nhds hsk.1 hsk.2
    obtain ⟨hfan_s, -⟩ := hfanu s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hcap, -, -⟩ := hlvl s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨-, -, hjets⟩ := hrec s hsT
    have hJk : SiteJetBounds T' (T'.epsJ Cε) k s := hjets k le_rfl
    have hs' : s ∈ Ioo (T'.tIn k + (T'.N (k - 1))⁻¹) t₁ := ⟨by linarith [hsk.1], hsk.2⟩
    obtain ⟨hΘd, -⟩ := TowerEstimates.TowerData.reduced_amplitude_exact T' k hk hκ hA4k t₁ Rk
        hKk hN hxi' s hs'
    have hx0 := hxik s hsera
    have hφk : T'.phiAng k s ∈ Ioo 0 Real.pi := by
      have h := (TowerEstimates.lab_angle_of_tilt (T'.xiN k s) hx0 (hτ s hsT)).1
      have hlt := abs_lt.1 (hτ s hsT)
      have harg : T'.phiAng k s = T'.tauTilt k s + Real.pi / 2 := h
      rw [harg]; constructor <;> linarith
    obtain ⟨rA, hrA, hlo, hhi⟩ := TowerEstimates.TowerData.logAgrad_rate_bounds T' k (T'.epsJ Cε)
      (htrk s hsera) hΘd.hasDerivWithinAt (hΘ s hskI).ne hNk hx0
      (fun i hi ↦ hjets i hi.le) (fun i hi ↦ (hlad i hi).1) (fun i hi ↦ (hlad i hi).2) hφk
      (fun i hi ↦ ⟨(hfan_s i hi).1, (hfan_s i hi).2.1, (hfan_s i hi).2.2.1, (hfan_s i hi).2.2.2.1⟩)
      (fun i hi ↦ (hfan_s i hi).2.2.2.2)
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range k,
        T'.Omega i s * Real.sin (T'.phiAng i s - T'.phiAng k s) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      obtain ⟨-, -, h3, h4, h5⟩ := hfan_s i (Finset.mem_range.1 hi)
      exact mul_nonneg h5 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos]))
    have hfeed : |(-(inner ℝ (perp (T'.xi k s)) (T'.Glt k s)) / ‖T'.xi k s‖ ^ 2 * T'.Omega k s) /
        T'.Theta k s| ≤
        ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s := by
      have hxs : 0 < ‖T'.xi k s‖ := norm_pos_iff.2 (hxi' s hsera)
      have hΘs : 0 < |T'.Theta k s| := abs_pos.2 (hΘ s hskI).ne
      have hin : |inner ℝ (perp (T'.xi k s)) (T'.Glt k s)| ≤ ‖T'.xi k s‖ * ‖T'.Glt k s‖ := by
        calc _ ≤ ‖perp (T'.xi k s)‖ * ‖T'.Glt k s‖ := abs_real_inner_le_norm _ _
          _ = _ := by rw [Tower.frame2D_facts_aux_norm_perp]
      unfold Tower.TowerData.Agrad
      rw [abs_div, abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hxs 2),
          div_le_div_iff₀ hΘs (mul_pos hΘs hxs)]
      have : |inner ℝ (perp (T'.xi k s)) (T'.Glt k s)| / ‖T'.xi k s‖ ^ 2 * |T'.Omega k s| *
          (|T'.Theta k s| * ‖T'.xi k s‖)
          = (|inner ℝ (perp (T'.xi k s)) (T'.Glt k s)| * |T'.Omega k s| * |T'.Theta k s|) /
            ‖T'.xi k s‖ := by
        field_simp
      rw [this, div_le_iff₀ hxs]
      have hΩ0 := abs_nonneg (T'.Omega k s)
      nlinarith [mul_le_mul_of_nonneg_right hin (mul_nonneg hΩ0 hΘs.le)]
    have hrateA0 : 0 ≤ ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s +
        (∑ i ∈ Finset.range k, T'.Omega i s * Real.sin (T'.phiAng i s - T'.phiAng k s)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) := by
      have : 0 ≤ ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s := by
        have := hApos s hskI; positivity
      linarith
    have habsA : |rA| ≤ ‖T'.Glt k s‖ * |T'.Omega k s| / T'.Agrad k s +
        (∑ i ∈ Finset.range k, T'.Omega i s * Real.sin (T'.phiAng i s - T'.phiAng k s)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) := by
      have hf := abs_le.1 hfeed
      rw [abs_le]; constructor <;> linarith [hf.1, hf.2]
    have hξ' : HasDerivAt ξf (-(ContinuousLinearMap.adjoint (T'.Dlt (k + 1) s) (ξf s))) s :=
      (htrc s hserac).hasDerivAt hnhdsc
    have hw' : HasDerivAt wf (-(ContinuousLinearMap.adjoint (T'.Dlt k s) (wf s))) s :=
      (htrk s hsera).hasDerivAt hnhds
    have hperp : HasDerivAt (fun x ↦ perp (ξf x))
        (perp (-(ContinuousLinearMap.adjoint (T'.Dlt (k + 1) s) (ξf s)))) s :=
      hasDerivWithinAt_univ.1 (Tower.frame2D_facts_aux_perp_hasDerivWithinAt hξ'.hasDerivWithinAt)
    have hDd := hperp.inner ℝ hw'
    have hwu : wf s ≠ 0 := hw0 s hskI
    have hnsq := hw'.norm_sq
    have hDpos := hD0 s hskI
    have hnpos : 0 < ‖wf s‖ := norm_pos_iff.2 hwu
    have hlogD := hDd.log hDpos.ne'
    have hlogn := (hnsq.log (pow_ne_zero 2 hnpos.ne')).const_mul (1 / 2 : ℝ)
    have hev : (fun x ↦ Real.log (Dn x)) =ᶠ[nhds s] fun x ↦
        Real.log (Df x) - (1 / 2 : ℝ) * Real.log (‖wf x‖ ^ 2) := by
      filter_upwards [Icc_mem_nhds hsk.1 hsk.2] with x hx
      rw [hDnD x hx, Real.log_div (hD0 x hx).ne' (norm_ne_zero_iff.2 (hw0 x hx)), Real.log_pow]
      push_cast; ring
    have hlnDn : HasDerivAt (fun x ↦ Real.log (Dn x))
        ((inner ℝ (perp (ξf s)) (-(ContinuousLinearMap.adjoint (T'.Dlt k s) (wf s))) +
          inner ℝ (perp (-(ContinuousLinearMap.adjoint (T'.Dlt (k + 1) s) (ξf s)))) (wf s)) / Df s -
         (1 / 2 : ℝ) *
           ((2 * inner ℝ (wf s) (-(ContinuousLinearMap.adjoint (T'.Dlt k s) (wf s)))) /
             ‖wf s‖ ^ 2)) s :=
      (hlogD.sub hlogn).congr_of_eventuallyEq hev
    set A₀ : R2 →L[ℝ] R2 := T'.Dlt k s
    set A₁ : R2 →L[ℝ] R2 := T'.Dlt (k + 1) s
    have hpn : ∀ v : R2, perp (-v) = -perp v := fun v ↦ by
      rw [show -v = (-1 : ℝ) • v by simp, Tower.frame2D_facts_aux_perp_smul]; simp
    have e3' : inner ℝ (perp (ξf s)) (-(ContinuousLinearMap.adjoint A₀ (wf s))) =
        -inner ℝ (A₀ (perp (ξf s))) (wf s) := by
      rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    have e4' : inner ℝ (perp (-(ContinuousLinearMap.adjoint A₁ (ξf s)))) (wf s) =
        inner ℝ (ξf s) (A₁ (perp (wf s))) := by
      rw [hpn, inner_neg_left, inner_perp_left, neg_neg,
          ContinuousLinearMap.adjoint_inner_left]
    have e5' : inner ℝ (wf s) (-(ContinuousLinearMap.adjoint A₀ (wf s))) =
        -inner ℝ (A₀ (wf s)) (wf s) := by
      rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    have hrDval : (inner ℝ (perp (ξf s)) (-(ContinuousLinearMap.adjoint A₀ (wf s))) +
          inner ℝ (perp (-(ContinuousLinearMap.adjoint A₁ (ξf s)))) (wf s)) / Df s -
         (1 / 2 : ℝ) *
           ((2 * inner ℝ (wf s) (-(ContinuousLinearMap.adjoint A₀ (wf s)))) / ‖wf s‖ ^ 2) =
        (inner ℝ (ξf s) (wf s) * inner ℝ (wf s) ((A₁ - A₀) (perp (wf s)))
          - Df s * inner ℝ (perp (wf s)) ((A₁ - A₀) (perp (wf s)))
          - Df s * inner ℝ (perp (wf s)) (A₀ (perp (wf s)))) / (Df s * ‖wf s‖ ^ 2) := by
      rw [e3', e4', e5']
      have h := reduced_dressed_prefix_aux_eps23_alg (ξf s) (wf s) A₀ A₁ hDpos.ne'
      rw [← h]
      rw [show inner ℝ (perp (ξf s)) (wf s) = Df s from rfl]
      field_simp
      ring
    obtain ⟨-, hû1, hûû, hpp1, hûp, hpû, hp1⟩ := reduced_dressed_prefix_aux_eps23_frame (wf s) hwu
    set û : R2 := unitVec (wf s)
    obtain ⟨-, -, hs3, -⟩ := reduced_dressed_prefix_aux_eps23_scale (A₁ - A₀) (wf s) hwu
    obtain ⟨-, hs2, -, -⟩ := reduced_dressed_prefix_aux_eps23_scale (A₁ - A₀) (wf s) hwu
    obtain ⟨-, ha2, -, -⟩ := reduced_dressed_prefix_aux_eps23_scale A₀ (wf s) hwu
    have hsplit : A₁ - A₀ = fderiv ℝ (T'.uL k s) 0 := by
      have h :=
        ((TowerEstimates.TowerData.site_gradients_traceless T' (k + 1) (by omega) t₁
            hwfc (fun _ ↦ hwfk)
        (fun _ ↦ by rw [hinc]; exact hink) (fun h1 ↦ absurd h1 (by omega))).2.1 s hserac).1
      simp only [Nat.add_sub_cancel] at h
      exact h.symm
    set Gu : R2 →L[ℝ] R2 := fderiv ℝ (T'.uL k s) 0
    set P' : R2 →L[ℝ] R2 := ContinuousLinearMap.smulRight (innerSL ℝ û) (perp û)
    set E : R2 →L[ℝ] R2 := Gu - (T'.Omega k s) • P' with hE
    have hEn : ‖E‖ ≤ T'.epsJ Cε k * T'.sigmaFlat k := by
      have h := hJk.vel; rw [hxis] at h; exact h
    have hGdec : Gu = E + (T'.Omega k s) • P' := by rw [hE]; abel
    have hP'a : ∀ x, P' x = inner ℝ û x • perp û := reduced_dressed_prefix_aux_eps23_P û
    have hG12 : inner ℝ û (Gu (perp û)) = inner ℝ û (E (perp û)) := by
      rw [hGdec]
      simp only [add_apply, smul_apply, hP'a, inner_add_right,
        hûp, zero_smul, smul_zero, inner_zero_right]
      ring
    have hG22 : inner ℝ (perp û) (Gu (perp û)) = inner ℝ (perp û) (E (perp û)) := by
      rw [hGdec]
      simp only [add_apply, smul_apply, hP'a, inner_add_right,
        hûp, zero_smul, smul_zero, inner_zero_right]
      ring
    have hcr : |inner ℝ û (Gu (perp û))| ≤ T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^
        (-(1 / 2 : ℝ)) := by
      have h := hcross s ⟨hs.1.le, hs.2.le⟩
      unfold Tower.TowerData.LeverCross at h
      rw [hxis] at h
      exact h
    have hjets' : ∀ i < k, SiteJetBounds T' (T'.epsJ Cε) i s := fun i hi ↦ hjets i hi.le
    have hErn := (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) k s hjets').1
    set Er : R2 →L[ℝ] R2 := T'.Dlt k s - TowerEstimates.TowerData.DM T' k s with hEr_def
    have hA0dec : A₀ = TowerEstimates.TowerData.DM T' k s + Er := by
      change T'.Dlt k s = _; rw [hEr_def]; abel
    have hJop : ∀ x : R2, Jop x = perp x := TowerEstimates.classM_rates_J_aux
    have hsw2 : ∀ y : R2, inner ℝ (perp û) (perp y) = inner ℝ y û := fun y ↦ by
      rw [reduced_dressed_prefix_aux_eps23_pp, real_inner_comm]
    have hDMa : ∀ x y : R2, inner ℝ x (TowerEstimates.TowerData.DM T' k s y) =
        deriv T'.ψ s * inner ℝ x (perp y) +
        ∑ i ∈ Finset.range k, T'.Omega i s *
          (inner ℝ (unitVec (T'.xi i s)) y * inner ℝ x (perp (unitVec (T'.xi i s)))) := by
      intro x y
      simp only [TowerEstimates.TowerData.DM, TowerEstimates.TowerData.OmegaS,
          classMGradient, add_apply,
        smul_apply, sum_apply, reduced_dressed_prefix_aux_eps23_P, hJop,
        inner_add_right, inner_smul_right, inner_sum]
    have ha22 : inner ℝ (perp û) (A₀ (perp û)) =
        ∑ i ∈ Finset.range k, T'.Omega i s *
          (inner ℝ (unitVec (T'.xi i s)) (perp û) * inner ℝ (unitVec (T'.xi i s)) û)
        + inner ℝ (perp û) (Er (perp û)) := by
      rw [hA0dec, add_apply, inner_add_right, hDMa, perp_perp]
      simp only [inner_neg_right, hpû, neg_zero, mul_zero, zero_add, hsw2]
    have hent : ∀ (M : R2 →L[ℝ] R2) (x y : R2), ‖x‖ = 1 → ‖y‖ = 1 → |inner ℝ x (M y)| ≤ ‖M‖ :=
      fun M x y hx hy ↦ reduced_dressed_prefix_aux_eps23_entry M x y hx hy
    have e1 := hent E û (perp û) hû1 hp1
    have e2 := hent E (perp û) (perp û) hp1 hp1
    have e4 := hent Er (perp û) (perp û) hp1 hp1
    have hCu : T'.childC k s = T'.psi0 (k + 1) * (inner ℝ (ξf s) (wf s) / Df s) := by
      have hr : (‖wf s‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hwu)
      change T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) s) ((‖T'.xiN k s‖)⁻¹ • T'.xiN k s) /
          inner ℝ (perp (T'.xiN (k + 1) s)) ((‖T'.xiN k s‖)⁻¹ • T'.xiN k s) = _
      rw [inner_smul_right, inner_smul_right, mul_div_assoc, mul_div_mul_left _ _ hr]
    have hc7 : |inner ℝ (ξf s) (wf s) / Df s| ≤ 7 / T'.psi0 (k + 1) := by
      rw [le_div_iff₀ hψ₀, ← abs_of_pos hψ₀, ← abs_mul, mul_comm, ← hCu]; exact hcap
    have hrDform : (inner ℝ (ξf s) (wf s) * inner ℝ (wf s) ((A₁ - A₀) (perp (wf s)))
          - Df s * inner ℝ (perp (wf s)) ((A₁ - A₀) (perp (wf s)))
          - Df s * inner ℝ (perp (wf s)) (A₀ (perp (wf s)))) / (Df s * ‖wf s‖ ^ 2) =
        (inner ℝ (ξf s) (wf s) / Df s) * inner ℝ û (Gu (perp û)) - inner ℝ (perp û) (Gu (perp û))
          - inner ℝ (perp û) (A₀ (perp û)) := by
      rw [hs3, hs2, ha2, hsplit]
      field_simp
      ring
    refine ⟨rA, _, hrA.hasDerivAt hnhds, hlnDn, hrateA0, habsA, ?_⟩
    rw [hrDval, hrDform, hG12, hG22, ha22, hûeq]
    have hX3 : 0 ≤ T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ)) :=
      (abs_nonneg _).trans hcr
    have t1 : |inner ℝ (ξf s) (wf s) / Df s * inner ℝ û (E (perp û))| ≤
        7 / T'.psi0 (k + 1) * (T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ))) := by
      rw [abs_mul]; rw [hG12] at hcr
      exact mul_le_mul hc7 hcr (abs_nonneg _) (by positivity)
    have t2 : |inner ℝ (perp û) (E (perp û))| ≤ T'.epsJ Cε k * T'.sigmaFlat k := e2.trans hEn
    have t3 : |∑ i ∈ Finset.range k, T'.Omega i s * (inner ℝ (unitVec (T'.xi i s)) (perp û) *
          inner ℝ (unitVec (T'.xi i s)) û)| ≤
        ∑ i ∈ Finset.range k, |T'.Omega i s| * |inner ℝ (unitVec (T'.xi i s)) û *
          inner ℝ (unitVec (T'.xi i s)) (perp û)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [abs_mul, mul_comm (inner ℝ (unitVec (T'.xi i s)) (perp û))]
    have t4 : |inner ℝ (perp û) (Er (perp û))| ≤ ∑ i ∈ Finset.range k,
        T'.epsJ Cε i * T'.sigmaFlat i := e4.trans hErn
    have t5 := abs_sub (inner ℝ (ξf s) (wf s) / Df s * inner ℝ û (E (perp û)) -
        inner ℝ (perp û) (E (perp û)))
      (∑ i ∈ Finset.range k, T'.Omega i s *
        (inner ℝ (unitVec (T'.xi i s)) (perp û) * inner ℝ (unitVec (T'.xi i s)) û)
        + inner ℝ (perp û) (Er (perp û)))
    have t6 := abs_sub (inner ℝ (ξf s) (wf s) / Df s * inner ℝ û (E (perp û)))
        (inner ℝ (perp û) (E (perp û)))
    have t7 :=
      abs_add_le (∑ i ∈ Finset.range k, T'.Omega i s * (inner ℝ (unitVec (T'.xi i s)) (perp û) *
        inner ℝ (unitVec (T'.xi i s)) û)) (inner ℝ (perp û) (Er (perp û)))
    rw [Finset.sum_add_distrib]
    have hfin : 7 / T'.psi0 (k + 1) * (T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ))) +
        T'.epsJ Cε k * T'.sigmaFlat k =
        T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) := by
      ring
    linarith only [t1, t2, t3, t4, t5, t6, t7, hfin]
  intro u hu e2 e3
  have huk : u ∈ Icc (T'.t k) t₁ := hIccsub hu
  obtain ⟨hcapu, hbudu, hfeedu⟩ := hlvl u hu
  have hDnu := hDn0 u huk
  have hDnm := hDn0 _ hmsI
  have hAu := hApos u huk
  have hAf : (T'.bg (k + 1) t₁).Aflat = T'.Aflat4 (k + 1) := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (show T'.tIn (k + 1) ≤ t₁ by rw [hinc]; exact htkt1.le)]
  have hσc : (T'.bg (k + 1) t₁).sigma κ = Real.sqrt (κ * T'.Aflat4 (k + 1)) := by
    rw [Background.sigma, hAf]
  set s1 : ℝ := Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))
  set s2 : ℝ := Real.sqrt (κ * T'.Aflat4 (k + 1))
  have hs1pos : 0 < s1 := Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hs2pos : 0 < s2 := Real.sqrt_pos.2 (mul_pos hκ hA4c)
  have hs1sq : s1 ^ 2 = κ * T'.Agrad k (T'.manStart (k + 1)) := Real.sq_sqrt (mul_pos hκ hAms).le
  have hs2sq : s2 ^ 2 = κ * T'.Aflat4 (k + 1) := Real.sq_sqrt (mul_pos hκ hA4c).le
  have hlam : T'.levelScale k = s1 / (s2 * Dn (T'.manStart (k + 1))) := rfl
  have hϖ : T'.varpiS k = T'.psi0 (k + 1) * s1 := rfl
  have hψ0 : T'.psi0 (k + 1) ≠ 0 := hψ₀.ne'
  have hE3 : e3 + 1 = Dn u / Dn (T'.manStart (k + 1)) := by
    change T'.psi0 (k + 1) * T'.levelScale k * (T'.bg (k + 1) t₁).sigma κ *
        inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) / T'.varpiS k - 1 + 1 = _
    rw [hσc, hlam, hϖ]
    change T'.psi0 (k + 1) * (s1 / (s2 * Dn (T'.manStart (k + 1)))) * s2 * Dn u /
        (T'.psi0 (k + 1) * s1) - 1 + 1 = _
    field_simp
    ring
  have hfd : feedDen (T'.psi0 (k + 1)) (T'.childC k u) =
      T'.psi0 (k + 1) ^ 2 * ‖ξf u‖ ^ 2 / Dn u ^ 2 := by
    have h := reduced_dressed_prefix_aux_eps23_feedDen (T'.psi0 (k + 1)) (ξf u) (unitVec (wf u))
      (Tower.frame2D_facts_aux_unit_norm _ (hw0 u huk)) (by rw [← hû']; exact hDnu.ne')
    rw [← hû'] at h
    exact h
  have hE2 : e2 + 1 = -(inner ℝ (perp (ξf u)) (T'.Glt (k + 1) u)) * Dn (T'.manStart (k + 1)) /
      (T'.Agrad k (T'.manStart (k + 1)) * Dn u ^ 2) := by
    change (T'.bg (k + 1) t₁).sigma κ *
        (-(inner ℝ (perp (T'.xiN (k + 1) u)) (T'.Glt (k + 1) u)) /
          (‖T'.xiN (k + 1) u‖ ^ 2 * T'.Aflat4 (k + 1))) *
        feedDen (T'.psi0 (k + 1)) (T'.childC k u) /
          (T'.psi0 (k + 1) * T'.levelScale k * T'.varpiS k) - 1 + 1 = _
    rw [hσc, hlam, hϖ, hfd]
    have hξ0 : ‖ξf u‖ ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (norm_ne_zero_iff.2 ?_)
      intro h0
      have := hDnu
      rw [show Dn u = inner ℝ (perp (ξf u)) ((‖wf u‖)⁻¹ • wf u) from rfl, h0] at this
      simp [perp] at this
    have hA1 : T'.Agrad k (T'.manStart (k + 1)) = s1 ^ 2 / κ := by rw [hs1sq]; field_simp
    have hA2 : T'.Aflat4 (k + 1) = s2 ^ 2 / κ := by rw [hs2sq]; field_simp
    have hξ0' : ‖ξf u‖ ≠ 0 := fun h ↦ hξ0 (by rw [h]; ring)
    rw [hA1, hA2, show T'.xiN (k + 1) u = ξf u from rfl]
    field_simp
    ring
  have hGM : TowerEstimates.TowerData.GM T' (k + 1) u =
      (∑ i ∈ Finset.range k, T'.Theta i u • T'.xi i u) +
      T'.Theta k u • T'.xi k u := by
    simp only [TowerEstimates.TowerData.GM, TowerEstimates.TowerData.ThetaS, Finset.sum_range_succ]
  have hlever : inner ℝ (perp (ξf u)) (T'.Theta k u • T'.xi k u) = -(T'.Agrad k u * Dn u) := by
    have hwn : ‖wf u‖ ≠ 0 := norm_ne_zero_iff.2 (hw0 u huk)
    rw [inner_smul_right, show T'.xi k u = T'.N k • wf u from rfl, inner_smul_right]
    unfold Tower.TowerData.Agrad
    rw [abs_of_neg (hΘ u huk), show T'.xi k u = T'.N k • wf u from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos hNk,
      hDnD u huk]
    field_simp
    ring
  obtain ⟨-, -, hjetsu⟩ := hrec u (hIccsubT hu)
  have hGerr :=
    (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) (k + 1) u
        (fun i hi ↦ hjetsu i (by omega))).2
  set rest : R2 := (T'.Glt (k + 1) u - TowerEstimates.TowerData.GM T' (k + 1) u) +
      ∑ i ∈ Finset.range k,
      T'.Theta i u • T'.xi i u
    with hrest
  have hGsplit : T'.Glt (k + 1) u = rest + T'.Theta k u • T'.xi k u := by rw [hrest, hGM]; abel
  have hneg : -(inner ℝ (perp (ξf u)) (T'.Glt (k + 1) u)) = T'.Agrad k u * Dn u -
      inner ℝ (perp (ξf u)) rest := by
    rw [hGsplit, inner_add_right, hlever]; ring
  have hrest_n : ‖rest‖ ≤ (∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
      T'.epsJ Cε k * T'.Agrad k u := by
    have h1 : ‖T'.Glt (k + 1) u - TowerEstimates.TowerData.GM T' (k + 1) u‖ ≤
        (∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.Agrad i u) + T'.epsJ Cε k * T'.Agrad k u := by
      have := hGerr; rwa [Finset.sum_range_succ] at this
    have h2 : ‖∑ i ∈ Finset.range k, T'.Theta i u • T'.xi i u‖ ≤ ∑ i ∈ Finset.range k,
        T'.Agrad i u := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [norm_smul, Real.norm_eq_abs]; rfl
    calc ‖rest‖ ≤ ‖T'.Glt (k + 1) u - TowerEstimates.TowerData.GM T' (k + 1) u‖ + ‖∑ i ∈
          Finset.range k,
          T'.Theta i u • T'.xi i u‖ :=
        norm_add_le _ _
      _ ≤ _ := by
        rw [show (∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) =
          (∑ i ∈ Finset.range k, T'.Agrad i u) + ∑ i ∈ Finset.range k,
            T'.epsJ Cε i * T'.Agrad i u by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        linarith
  set r : ℝ := inner ℝ (perp (ξf u)) rest / (T'.Agrad k u * Dn u) with hr
  have hrb : |r| ≤ f := by
    rw [hf]
    have hin : |inner ℝ (perp (ξf u)) rest| ≤ ‖ξf u‖ * ‖rest‖ := by
      calc _ ≤ ‖perp (ξf u)‖ * ‖rest‖ := abs_real_inner_le_norm _ _
        _ = _ := by rw [Tower.frame2D_facts_aux_norm_perp]
    have hADpos : 0 < T'.Agrad k u * Dn u := mul_pos hAu hDnu
    rw [hr, abs_div, abs_of_pos hADpos, div_le_iff₀ hADpos]
    have hfeed' : ‖ξf u‖ / Dn u * (((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
        T'.epsJ Cε k * T'.Agrad k u) / T'.Agrad k u) ≤ 2e-5 := by
      have := hfeedu
      rwa [mul_div_assoc] at this
    have hkey : ‖ξf u‖ * ‖rest‖ ≤ 2e-5 * (T'.Agrad k u * Dn u) := by
      have h1 : ‖ξf u‖ * ‖rest‖ ≤
          ‖ξf u‖ * ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
          T'.epsJ Cε k * T'.Agrad k u) := mul_le_mul_of_nonneg_left hrest_n (norm_nonneg _)
      have h2 : ‖ξf u‖ * ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
          T'.epsJ Cε k * T'.Agrad k u)
          = (‖ξf u‖ / Dn u * (((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
              T'.epsJ Cε k * T'.Agrad k u) / T'.Agrad k u)) * (T'.Agrad k u * Dn u) := by
        field_simp
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hfeed' hADpos.le)
    exact hin.trans hkey
  have hE2' : e2 + 1 = (T'.Agrad k u / T'.Agrad k (T'.manStart (k + 1))) *
      (Dn (T'.manStart (k + 1)) / Dn u) * (1 - r) := by
    rw [hE2, hneg, hr]
    field_simp
  have hcontA : ContinuousOn (fun x ↦ Real.log (T'.Agrad k x)) (Icc (T'.manStart (k + 1)) u) :=
    (hAC.continuousOn.mono (Icc_subset_Icc htk'.le hu.2)).log fun x hx ↦
      (hApos x ⟨htk'.le.trans hx.1, hx.2.trans hu.2⟩).ne'
  have hcontD : ContinuousOn (fun x ↦ Real.log (Dn x)) (Icc (T'.manStart (k + 1)) u) :=
    (hDnC.mono (Icc_subset_Icc htk'.le hu.2)).log fun x hx ↦
      (hDn0 x ⟨htk'.le.trans hx.1, hx.2.trans hu.2⟩).ne'
  set LA : ℝ := Real.log (T'.Agrad k u) - Real.log (T'.Agrad k (T'.manStart (k + 1))) with hLA
  set LD : ℝ := Real.log (Dn u) - Real.log (Dn (T'.manStart (k + 1))) with hLD
  have hbounds : |LA - LD| ≤ B ∧ |LD| ≤ B := by
    rcases eq_or_lt_of_le hu.1 with heq | hlt
    · subst heq
      rw [hLA, hLD]
      constructor <;> simp [hBpos.le]
    have hlen : 0 < t₁ - T'.manStart (k + 1) := by linarith [hu.2]
    have hdP : ∀ s ∈ Ioo (T'.manStart (k + 1)) u, ∃ r',
        HasDerivAt (fun x ↦ Real.log (T'.Agrad k x) - Real.log (Dn x)) r' s ∧
        -(B / (t₁ - T'.manStart (k + 1))) ≤ r' ∧ r' ≤ B / (t₁ - T'.manStart (k + 1)) := by
      intro s hs
      obtain ⟨rA, rD, hA', hD', _, hbA, hbD⟩ := hrate s ⟨hs.1, hs.2.trans_le hu.2⟩
      obtain ⟨-, hbs, -⟩ := hlvl s ⟨hs.1.le, (hs.2.trans_le hu.2).le⟩
      rw [← hB] at hbs
      refine ⟨rA - rD, hA'.sub hD', ?_⟩
      have hsum : (|rA| + |rD|) * (t₁ - T'.manStart (k + 1)) ≤ B :=
        (mul_le_mul_of_nonneg_right (add_le_add hbA hbD) hlen.le).trans hbs
      have : |rA - rD| ≤ B / (t₁ - T'.manStart (k + 1)) := by
        rw [le_div_iff₀ hlen]; exact (mul_le_mul_of_nonneg_right (abs_sub _ _) hlen.le).trans hsum
      exact ⟨(abs_le.1 this).1, (abs_le.1 this).2⟩
    have hdD : ∀ s ∈ Ioo (T'.manStart (k + 1)) u, ∃ r', HasDerivAt (fun x ↦ Real.log (Dn x)) r' s ∧
        -(B / (t₁ - T'.manStart (k + 1))) ≤ r' ∧ r' ≤ B / (t₁ - T'.manStart (k + 1)) := by
      intro s hs
      obtain ⟨rA, rD, _, hD', _, hbA, hbD⟩ := hrate s ⟨hs.1, hs.2.trans_le hu.2⟩
      obtain ⟨-, hbs, -⟩ := hlvl s ⟨hs.1.le, (hs.2.trans_le hu.2).le⟩
      rw [← hB] at hbs
      refine ⟨rD, hD', ?_⟩
      have hsum : |rD| * (t₁ - T'.manStart (k + 1)) ≤ B := by
        have : |rD| ≤ |rA| + |rD| := by linarith [abs_nonneg rA]
        have h2 : |rA| + |rD| ≤ _ := add_le_add hbA hbD
        exact (mul_le_mul_of_nonneg_right (this.trans h2) hlen.le).trans hbs
      have : |rD| ≤ B / (t₁ - T'.manStart (k + 1)) := by rw [le_div_iff₀ hlen]; exact hsum
      exact ⟨(abs_le.1 this).1, (abs_le.1 this).2⟩
    have hfrac : B / (t₁ - T'.manStart (k + 1)) * (u - T'.manStart (k + 1)) ≤ B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlen]
      exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hBpos.le
    obtain ⟨p1, p2⟩ := TowerEstimates.increment_of_rate (fun x ↦
        Real.log (T'.Agrad k x) - Real.log (Dn x))
        (T'.manStart (k + 1)) u
      (-(B / (t₁ - T'.manStart (k + 1)))) (B / (t₁ - T'.manStart (k + 1))) (hcontA.sub hcontD) hdP u
        ⟨hlt.le, le_rfl⟩
    obtain ⟨d1, d2⟩ := TowerEstimates.increment_of_rate (fun x ↦ Real.log (Dn x))
        (T'.manStart (k + 1)) u
      (-(B / (t₁ - T'.manStart (k + 1)))) (B / (t₁ - T'.manStart (k + 1))) hcontD hdD u
        ⟨hlt.le, le_rfl⟩
    constructor
    · rw [abs_le]
      have : LA - LD = (Real.log (T'.Agrad k u) - Real.log (Dn u)) -
          (Real.log (T'.Agrad k (T'.manStart (k + 1))) - Real.log (Dn (T'.manStart (k + 1)))) := by
        linarith
      rw [this]; constructor <;> linarith
    · rw [abs_le, hLD]; constructor <;> linarith
  obtain ⟨hP, hD⟩ := hbounds
  have hexp3 : e3 + 1 = Real.exp LD := by
    rw [hE3, hLD, Real.exp_sub, Real.exp_log hDnu, Real.exp_log hDnm]
  have hexp2 : e2 + 1 = Real.exp (LA - LD) * (1 - r) := by
    rw [hE2', hLA, hLD, show Real.log (T'.Agrad k u) - Real.log (T'.Agrad k (T'.manStart (k + 1))) -
        (Real.log (Dn u) - Real.log (Dn (T'.manStart (k + 1)))) =
        (Real.log (T'.Agrad k u) - Real.log (T'.Agrad k (T'.manStart (k + 1)))) -
        (Real.log (Dn u) - Real.log (Dn (T'.manStart (k + 1)))) by rfl,
      Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hAu, Real.exp_log (hApos _ hmsI),
      Real.exp_log hDnu, Real.exp_log hDnm]
    field_simp
  have hB1 : B < 1 := by rw [hB]; split_ifs <;> norm_num
  have hexpB : Real.exp B ≤ 1 / (1 - B) := (Real.exp_bound_div_one_sub_of_interval' hBpos hB1).le
  have henv : ∀ L : ℝ, |L| ≤ B → 1 - B ≤ Real.exp L ∧ Real.exp L ≤ 1 / (1 - B) := by
    intro L hL
    obtain ⟨h1, h2⟩ := abs_le.1 hL
    constructor
    · linarith [Real.add_one_le_exp L]
    · exact (Real.exp_le_exp.2 h2).trans hexpB
  obtain ⟨l3, u3⟩ := henv LD hD
  obtain ⟨l2, u2⟩ := henv (LA - LD) hP
  obtain ⟨r1, r2⟩ := abs_le.1 hrb
  have hx2pos : 0 < Real.exp (LA - LD) := Real.exp_pos _
  have hb' : 0 < 1 - B := by linarith only [hB1]
  have hinv : 1 / (1 - B) - 1 = B / (1 - B) := by field_simp; ring
  have hBle : B ≤ B / (1 - B) := by
    rw [le_div_iff₀ hb']
    have : B * (1 - B) = B - B ^ 2 := by ring
    rw [this]; linarith only [sq_nonneg B]
  have hE3abs : |e3| ≤ 1 / (1 - B) - 1 := by
    have : e3 = Real.exp LD - 1 := by linarith only [hexp3]
    rw [this, abs_le, hinv]; constructor
    · linarith only [l3, hBle]
    · linarith only [u3, hinv]
  have hE2abs : |e2| ≤ (1 + f) / (1 - B) - 1 := by
    have : e2 = Real.exp (LA - LD) * (1 - r) - 1 := by linarith only [hexp2]
    have hrew : (1 + f) / (1 - B) - 1 = (B + f) / (1 - B) := by field_simp; ring
    have hge : B + f ≤ (B + f) / (1 - B) := by
      rw [le_div_iff₀ hb']
      have : (B + f) * (1 - B) = (B + f) - (B + f) * B := by ring
      rw [this]; linarith only [mul_nonneg (add_nonneg hBpos.le hf0) hBpos.le]
    have hr1 : 0 ≤ 1 - r := by linarith only [r2, hf1]
    have hr2 : 1 - r ≤ 1 + f := by linarith only [r1]
    have hr3 : 1 - f ≤ 1 - r := by linarith only [r2]
    rw [this, abs_le, hrew]; constructor
    · have h1 : (1 - B) * (1 - f) ≤ Real.exp (LA - LD) * (1 - r) :=
        mul_le_mul l2 hr3 (by linarith only [hf1]) hx2pos.le
      have hm : (1 - B) * (1 - f) = 1 - B - f + B * f := by ring
      have hBf : 0 ≤ B * f := mul_nonneg hBpos.le hf0
      linarith only [h1, hm, hBf, hge]
    · have h1 : Real.exp (LA - LD) * (1 - r) ≤ 1 / (1 - B) * (1 + f) :=
        mul_le_mul u2 hr2 hr1 (one_div_nonneg.2 hb'.le)
      have h2 : 1 / (1 - B) * (1 + f) = (1 + f) / (1 - B) := one_div_mul_eq_div _ _
      linarith only [h1, h2, hrew]
  constructor
  · intro hk1
    have hBv : B = 0.0013 := by rw [hB, ite_eq_left hk1]
    rw [hBv, hf] at hE2abs; rw [hBv] at hE3abs
    constructor
    · exact hE2abs.trans (by norm_num)
    · exact hE3abs.trans (by norm_num)
  · intro hk2
    have hk1 : ¬ k = 1 := by omega
    have hBv : B = 0.0007 := by rw [hB, ite_eq_right hk1]
    rw [hBv, hf] at hE2abs; rw [hBv] at hE3abs
    constructor
    · exact hE2abs.trans (by norm_num)
    · exact hE3abs.trans (by norm_num)

/-- The derivative of the ratio `⟨ξ, w⟩ / ⟨ξ^⊥, w⟩` of two covectors transported by `-A₁ᵀ` and
`-A₀ᵀ`. -/
theorem reduced_dressed_prefix_aux_sweep_c {ξ w : ℝ → R2} {A₀ A₁ : R2 →L[ℝ] R2} {t : ℝ}
    (hξ : HasDerivAt ξ (-(ContinuousLinearMap.adjoint A₁ (ξ t))) t)
    (hw : HasDerivAt w (-(ContinuousLinearMap.adjoint A₀ (w t))) t)
    (hD : inner ℝ (perp (ξ t)) (w t) ≠ 0) :
    HasDerivAt (fun s ↦ inner ℝ (ξ s) (w s) / inner ℝ (perp (ξ s)) (w s))
      (((-(inner ℝ (ξ t) (A₁ (w t))) - inner ℝ (A₀ (ξ t)) (w t)) * inner ℝ (perp (ξ t)) (w t)
        - inner ℝ (ξ t) (w t) * (inner ℝ (ξ t) (A₁ (perp (w t))) - inner ℝ (A₀ (perp (ξ t))) (w t)))
        / (inner ℝ (perp (ξ t)) (w t)) ^ 2) t := by
  have hN := hξ.inner ℝ hw
  have hperp : HasDerivAt (fun s ↦ perp (ξ s)) (perp (-(ContinuousLinearMap.adjoint A₁ (ξ t)))) t :=
    hasDerivWithinAt_univ.1 (Tower.frame2D_facts_aux_perp_hasDerivWithinAt hξ.hasDerivWithinAt)
  have hDd := hperp.inner ℝ hw
  have hc := hN.div hDd hD
  refine hc.congr_deriv ?_
  have hpn : ∀ v : R2, perp (-v) = -perp v := fun v ↦ by
    rw [show -v = (-1 : ℝ) • v by simp, Tower.frame2D_facts_aux_perp_smul]; simp
  have e1 : inner ℝ (ξ t) (-(ContinuousLinearMap.adjoint A₀ (w t))) =
      -inner ℝ (A₀ (ξ t)) (w t) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have e2 : inner ℝ (-(ContinuousLinearMap.adjoint A₁ (ξ t))) (w t) =
      -inner ℝ (ξ t) (A₁ (w t)) := by
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have e3 : inner ℝ (perp (ξ t)) (-(ContinuousLinearMap.adjoint A₀ (w t))) =
      -inner ℝ (A₀ (perp (ξ t))) (w t) := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  have e4 : inner ℝ (perp (-(ContinuousLinearMap.adjoint A₁ (ξ t)))) (w t) =
      inner ℝ (ξ t) (A₁ (perp (w t))) := by
    rw [hpn, inner_neg_left, inner_perp_left, neg_neg,
        ContinuousLinearMap.adjoint_inner_left]
  rw [e1, e2, e3, e4]
  ring

/-- The algebraic form of that derivative used to split it into the reduced right side and the
dressing terms. -/
theorem reduced_dressed_prefix_aux_sweep_alg (ξ w : R2) (A₀ A₁ : R2 →L[ℝ] R2)
    (hD : inner ℝ (perp ξ) w ≠ 0) :
    ((-(inner ℝ ξ (A₁ w)) - inner ℝ (A₀ ξ) w) * inner ℝ (perp ξ) w
        - inner ℝ ξ w * (inner ℝ ξ (A₁ (perp w)) - inner ℝ (A₀ (perp ξ)) w)) /
          (inner ℝ (perp ξ) w) ^ 2 =
      (inner ℝ (perp w) ((A₁ - A₀) w) * (inner ℝ (perp ξ) w) ^ 2
        - inner ℝ ξ w * inner ℝ (perp ξ) w *
          (inner ℝ w ((A₁ - A₀) w) - inner ℝ (perp w) ((A₁ - A₀) (perp w)))
        - (inner ℝ ξ w) ^ 2 * inner ℝ w ((A₁ - A₀) (perp w))
        + (inner ℝ w (A₀ (perp w)) + inner ℝ (perp w) (A₀ w)) * (inner ℝ (perp ξ) w) ^ 2
        - inner ℝ ξ w * inner ℝ (perp ξ) w * (inner ℝ w (A₀ w) - inner ℝ (perp w) (A₀ (perp w))))
        / ((inner ℝ (perp ξ) w) ^ 2 * ‖w‖ ^ 2) := by
  have hw : w ≠ 0 := by aesop
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := BoussinesqBlowup.normSq_coord w
  have hR : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [div_eq_div_iff (pow_ne_zero 2 hD) (mul_ne_zero (pow_ne_zero 2 hD) hR)]
  have hp : ∀ v : R2, perp v 0 = -(v 1) ∧ perp v 1 = v 0 := Tower.frame2D_facts_aux_perp_coord
  have cA : ∀ (M : R2 →L[ℝ] R2) (v : R2) (i : Fin 2), M v i = v 0 * M (e 0) i + v 1 * M (e 1) i :=
    clm_apply_eq_coord
  simp only [BoussinesqBlowup.inner_coord, sub_apply, PiLp.sub_apply, hw2]
  simp only [cA A₀ ξ, cA A₀ w, cA A₀ (perp ξ), cA A₀ (perp w), cA A₁ w,
      cA A₁ (perp w), (hp _).1, (hp _).2]
  ring

end Tower
end BoussinesqBlowup
