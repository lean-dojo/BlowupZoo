/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.TowerEstimates.Inputs
import CAS.CEGA

/-!
# The torque and feed bounds

`Theta` stays negative after the ramp and the growth is positive (`K4_theta_sign_ring`). The
torque bound that `RInputsRing` gives on the older layers (`RInputsRing.torque`): every finished
layer has a positive increasing shear with bounded rate. The feed bound (`RInputsRing.feed`):
after landing `|Θ_m|` stays within the factor `e^(±10⁻⁸)` of its landing value, by Grönwall for
the logarithm and the life bound of a landed layer.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

section KLayer
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- Sign of the amplitudes: if `Θ_m` never vanishes after landing, it stays negative there, and for
`m ≥ 1` the growth stays positive with the ramp finished. -/
private theorem RInputsRing.torque_aux_theta_sign (T : Tower.TowerData g κc Pr)
    (m : ℕ) (τ'' τ' C : ℝ)
    (hkin : 1 ≤ m → ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ''), T.IsKinOnRing m τ'' R)
    (hH1 : 1 ≤ m → T.pl.H1m m C (T.pl.t m))
    (hramp : 1 ≤ m → T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.t m)
    (htm : T.pl.t m ≤ τ') (hτ : τ' ≤ τ'')
    (hunit : 1 ≤ m → IsUnit (T.pl.Rhat m (T.pl.t m) (T.pl.tIn m)))
    (hΘne : ∀ u ∈ Icc (T.pl.t m) τ', T.pl.Theta m u ≠ 0) :
    ∀ u ∈ Icc (T.pl.t m) τ', T.pl.Theta m u < 0 ∧
    (1 ≤ m → 0 < T.pl.growth m u ∧ T.pl.ramp m u = 1) := by
  intro u hu
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    refine ⟨?_, fun h ↦ absurd h (by norm_num)⟩
    change (if (0 : ℕ) = 0 then T.pl.base.Theta0 else
      Tower.TowerData.sgnAmp * (T.pl.ramp 0 u * (T.pl.P 0).thetaSeed * T.pl.growth 0 u)) < 0
    rw [ite_eq_left rfl]
    unfold Tower.BaseParams.Theta0
    have h1 := T.pl.base.N0_pos
    have h2 := T.pl.base.A0_ge
    exact neg_neg_of_pos (div_pos (by linarith) h1)
  · obtain ⟨R, hK⟩ := hkin hm1
    have hIcc : Icc (T.nbg m τ'').tIn (T.nbg m τ'').τ = Icc (T.pl.tIn m) τ'' := rfl
    have hm0 : m ≠ 0 := by omega
    have hN : 0 < T.pl.N (m - 1) := by
      unfold Tower.TowerData.N
      split_ifs
      · exact T.pl.base.N0_pos
      · exact Real.exp_pos _
    have hNinv : 0 < (T.pl.N (m - 1))⁻¹ := inv_pos.2 hN
    have hrm := hramp hm1
    have hin : T.pl.tIn m ≤ T.pl.t m := by linarith
    have htIn : T.pl.tIn m ∈ Icc (T.pl.tIn m) τ'' := ⟨le_rfl, hin.trans (htm.trans hτ)⟩
    have hw1 : ∀ v ∈ Icc (T.pl.t m) τ', T.pl.ramp m v = 1 := fun v hv ↦
      (Layer.ramp_flat Pr (T.nbg m τ'').toBackground (T.pl.N (m - 1)) hN v).2
        (show T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ v by linarith [hv.1])
    have hNm : 0 < (T.pl.P m).N := Real.exp_pos _
    have hθs : 0 < (T.pl.P m).thetaSeed := Real.rpow_pos_of_pos hNm _
    have hTheta : ∀ v ∈ Icc (T.pl.t m) τ', T.pl.Theta m v =
        -((T.pl.P m).thetaSeed * T.pl.growth m v) := fun v hv ↦ by
      unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right hm0, hw1 v hv]; ring
    have hprop := R.prop
    rw [hIcc] at hprop
    have hgR : ∀ v ∈ Icc (T.pl.tIn m) τ'', T.pl.growth m v = R.Rhat v (T.pl.tIn m) (e 0) 0 :=
      fun v hv ↦
      (K0h_growth_eq T m τ'' R hK v hv).1
    have hid : R.Rhat (T.pl.tIn m) (T.pl.tIn m) = ContinuousLinearMap.id ℝ R2 := hprop.init _ htIn
    have hg_in : T.pl.growth m (T.pl.tIn m) = 1 := by rw [hgR _ htIn, hid]; simp [e]
    have hRc : ContinuousOn (fun v ↦ R.Rhat v (T.pl.tIn m)) (Icc (T.pl.tIn m) τ'') :=
      fun v hv ↦ (hprop.eqn _ htIn v hv).continuousWithinAt
    have hgc : ContinuousOn (T.pl.growth m) (Icc (T.pl.tIn m) τ'') := by
      have h : ContinuousOn (fun v ↦ R.Rhat v (T.pl.tIn m) (e 0) 0) (Icc (T.pl.tIn m) τ'') :=
        (PiLp.continuous_apply 2 _ 0).comp_continuousOn (hRc.clm_apply continuousOn_const)
      exact h.congr fun v hv ↦ hgR v hv
    have hid' : T.pl.Rhat m (T.pl.tIn m) (T.pl.tIn m) = ContinuousLinearMap.id ℝ R2 := by
      rw [← hK.Rtil_eq _ htIn _ htIn]
      ext v i
      simp only [Layer.NodeRecipeKin.Rtil, hid]
      fin_cases i <;> simp [e, ← Real.exp_add]
    have hne : T.pl.Rhat m (T.pl.t m) (T.pl.tIn m) ≠ 0 := (hunit hm1).ne_zero
    have hH := hH1 hm1
    have hC1 : 1 ≤ C := by
      have h := hH (T.pl.tIn m) ⟨le_rfl, hin⟩ (T.pl.tIn m) ⟨le_rfl, hin⟩
      rw [hg_in, mul_one, mul_one, hid', ContinuousLinearMap.norm_id] at h
      exact h
    have hgpos_tm : 0 < T.pl.growth m (T.pl.t m) := by
      have h := hH (T.pl.tIn m) ⟨le_rfl, hin⟩ (T.pl.t m) ⟨hin, le_rfl⟩
      rw [hg_in, mul_one] at h
      have hnorm : 0 < ‖T.pl.Rhat m (T.pl.t m) (T.pl.tIn m)‖ := norm_pos_iff.2 hne
      by_contra hle
      push Not at hle
      have : C * T.pl.growth m (T.pl.t m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    have hgne : ∀ v ∈ Icc (T.pl.t m) τ', T.pl.growth m v ≠ 0 := fun v hv h0 ↦
      hΘne v hv (by rw [hTheta v hv, h0]; ring)
    have hgpos : 0 < T.pl.growth m u := by
      by_contra hle
      push Not at hle
      have hlt : T.pl.growth m u < 0 := lt_of_le_of_ne hle (hgne u hu)
      have hcu : ContinuousOn (T.pl.growth m) (Icc (T.pl.t m) u) :=
        hgc.mono (Icc_subset_Icc hin (hu.2.trans hτ))
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hu.1 hcu ⟨hlt.le, hgpos_tm.le⟩
      exact hgne c ⟨hc.1, hc.2.trans hu.2⟩ hc0
    refine ⟨?_, fun _ ↦ ⟨hgpos, hw1 u hu⟩⟩
    rw [hTheta u hu]
    nlinarith

/-- After landing the amplitude `Θ_m` is negative, and for `m ≥ 1` the growth is positive with the
ramp finished, given an invertible amplitude propagator at landing. -/
theorem K4_theta_sign_ring (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' C : ℝ)
    (hkin : 1 ≤ m → ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ'),
      T.IsKinOnRing m τ' R ∧ (T.nbg m τ').WellFormed)
    (hH1 : 1 ≤ m → T.pl.H1m m C (T.pl.t m))
    (hramp : 1 ≤ m → T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.t m) (htm : T.pl.t m ≤ τ')
    (hΘne : ∀ u ∈ Icc (T.pl.t m) τ', T.pl.Theta m u ≠ 0)
    (hunit : 1 ≤ m → IsUnit (T.pl.Rhat m (T.pl.t m) (T.pl.tIn m))) :
    ∀ u ∈ Icc (T.pl.t m) τ', T.pl.Theta m u < 0 ∧
    (1 ≤ m → 0 < T.pl.growth m u ∧ T.pl.ramp m u = 1) :=
  RInputsRing.torque_aux_theta_sign T m τ' τ' C (fun h ↦ (hkin h).imp fun _ hR ↦ hR.1) hH1 hramp htm
    le_rfl hunit hΘne

end KLayer

/-- Under the Theorem R inputs, a dressed recipe with continuous coefficients makes `Ω_m`, `a_c` and
`b_c` continuous. -/
private theorem RInputsRing.torque_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t)) (hd : Layer.DressHyp R εring)
    (hca : ContinuousOn R.ad (Icc (T.pl.tIn m) t)) (hcb : ContinuousOn R.bd (Icc (T.pl.tIn m) t)) :
    ContinuousOn (T.pl.Omega m) (Icc (T.pl.t m) t) ∧
    ContinuousOn R.ac (Icc (T.pl.tIn m) t) ∧ ContinuousOn R.bc (Icc (T.pl.tIn m) t) := by
  have hSR := H.state.1
  obtain ⟨-, hle, htk, -⟩ := RInputsRing.prelim_aux_times H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hprops, -, -, -, -, -⟩ := H.run
  have hm0 : m ≠ 0 := by omega
  have hN : 0 < T.pl.N (m - 1) := by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hrm := hSR.ramp_end m hm1 hmk
  have hin : T.pl.tIn m ≤ T.pl.t m := by linarith [inv_pos.2 hN]
  have htmt : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have htint : T.pl.tIn m ≤ t := hin.trans htmt
  have hR2 := (hprops m hm1 (by omega)).2.1
  have hRc : ContinuousOn (fun v ↦ T.pl.Rhat m v (T.pl.tIn m)) (Icc (T.pl.tIn m) t) := by
    have hmap : MapsTo (fun v ↦ (v, T.pl.tIn m)) (Icc (T.pl.tIn m) t)
        (Icc (T.pl.tIn m) t ×ˢ Icc (T.pl.tIn m) t) :=
      fun v hv ↦ ⟨hv, ⟨le_rfl, htint⟩⟩
    exact hR2.comp (continuousOn_id.prodMk continuousOn_const) hmap
  have hW : ContinuousOn (T.pl.whatD m) (Icc (T.pl.tIn m) t) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn (hRc.clm_apply continuousOn_const)
  have hw1 : ∀ v ∈ Icc (T.pl.t m) t, T.pl.ramp m v = 1 := fun v hv ↦
    (Layer.ramp_flat Pr (T.nbg m t).toBackground (T.pl.N (m - 1)) hN v).2
      (show T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ v by linarith [hv.1])
  have hΩ : ContinuousOn (T.pl.Omega m) (Icc (T.pl.t m) t) := by
    have h : ContinuousOn (fun v ↦
        Tower.TowerData.sgnAmp * (T.pl.nu m * (1 * (T.pl.P m).thetaSeed * T.pl.whatD m v)))
        (Icc (T.pl.t m) t) :=
      continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.mul (hW.mono (Icc_subset_Icc_left hin))))
    refine h.congr fun v hv ↦ ?_
    unfold Tower.TowerData.Omega; rw [ite_eq_right hm0, hw1 v hv]
  have hμi : ∀ a b', a ∈ Icc (T.pl.tIn m) t → b' ∈ Icc (T.pl.tIn m) t →
      IntervalIntegrable (T.nbg m t).mu MeasureTheory.volume a b' := fun a b' ha hb ↦
    (hd.mu_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have himu : ContinuousOn (T.nbg m t).imu (Icc (T.pl.tIn m) t) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (μ := MeasureTheory.volume)
      (hμi (T.pl.tIn m) t ⟨le_rfl, htint⟩ ⟨htint, le_rfl⟩)
        (by rw [Set.uIcc_of_le htint]; exact ⟨le_rfl, htint⟩)
    rw [Set.uIcc_of_le htint] at h
    exact h
  have hac : ContinuousOn R.ac (Icc (T.pl.tIn m) t) := hca.mul himu.rexp
  have hbc : ContinuousOn R.bc (Icc (T.pl.tIn m) t) := hcb.mul himu.neg.rexp
  exact ⟨hΩ, hac, hbc⟩

/-- Under the Theorem R inputs, each layer `1 ≤ m ≤ k` has a well-formed node background with flat
amplitude `A_flat4(m) > 0` and a dressed recipe with the tower kinematics and continuous
coefficients. -/
private theorem RInputsRing.torque_aux_kin {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    0 ≤ T.pl.tIn m ∧ T.pl.tIn m ≤ t ∧ (T.nbg m t).WellFormed ∧ (T.nbg m t).Aflat = T.pl.Aflat4 m ∧
    0 < T.pl.Aflat4 m ∧
    ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t), T.IsKinOnRing m t R ∧
    Layer.DressHyp R εring ∧
      ContinuousOn R.ad (Icc (T.pl.tIn m) t) ∧ ContinuousOn R.bd (Icc (T.pl.tIn m) t) := by
  have hSR := H.state.1
  obtain ⟨-, hle, htk, -⟩ := RInputsRing.prelim_aux_times H
  obtain ⟨R, hK, hd, hca, hcb⟩ := H.kin t ⟨htk, le_rfl⟩ m hm1 hmk
  obtain ⟨hwf, hAf1⟩ := H.wfAt m hm1 hmk
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have htin0 : 0 ≤ T.pl.tIn m := by
    have := hle 0 (m - 1) (by omega) (by omega)
    change 0 ≤ T.pl.t (m - 1); linarith
  have htint : T.pl.tIn m ≤ t := (hle (m - 1) k (by omega) (by omega)).trans htk
  have hc := H.core (T.pl.tIn m) ⟨htin0, htint⟩
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := fun i hi ↦
    (H.jets i (by omega) (T.pl.tIn m) ⟨hle i (m - 1) (by omega) (by omega), htint⟩).diffθ
  have hAf4 :=
    (K0e_nbg_Aflat T m t htint hc.1.fderiv hc.1.differentiableAt hdiff
        (hSR.node_ins m hm1 (by omega))).1
  refine ⟨htin0, htint, hwf, hAf4, by rw [← hAf4]; linarith, R, hK, hd, hca, hcb⟩

/-- Under the Theorem R inputs, `Ω_m` is continuous after landing and after the ramp its derivative
is `f κ_c ξ_m,0 Θ_m` with `0 ≤ f ≤ (1 + 10⁻⁵) e^(10⁻⁷)`. -/
private theorem RInputsRing.torque_aux_rate {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ContinuousOn (T.pl.Omega m) (Icc (T.pl.t m) t) ∧
    ∀ s ∈ Ioo (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) t,
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ (1 + 1e-5) * Real.exp 1e-7 ∧
        HasDerivAt (T.pl.Omega m) (f * (κc * (T.pl.xi m s) 0 * T.pl.Theta m s)) s := by
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨htin0, _, hwf, hAf4, hA4, R, hK, hd, hca, hcb⟩ := RInputsRing.torque_aux_kin H m hm1 hmk
  obtain ⟨hΩc, hacc, hbcc⟩ := RInputsRing.torque_aux_cont H m hm1 hmk R hd hca hcb
  have hNm : 0 < T.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have hNp : 0 < T.pl.N (m - 1) := by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hxiN := (K1_xiN_transport_ring T m t R hK hwf).2.2
  have hxi : ∀ t' ∈ Icc (T.pl.tIn m) t, T.pl.xi m t' ≠ 0 := fun t' ht' ↦ by
    unfold Tower.TowerData.xi; exact smul_ne_zero hNm.ne' (hxiN t' ht')
  have hAfl : 0 < (T.nbg m t).Aflat := by rw [hAf4]; exact hA4
  have hgen : ContinuousOn (fun u ↦ (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u))
      (Icc (T.pl.tIn m) t) := by
    have h1 : ContinuousOn (fun u ↦ R.ac u • Layer.ampGen 1 0 + R.bc u • Layer.ampGen 0 1)
        (Icc (T.pl.tIn m) t) :=
      (hacc.smul continuousOn_const).add (hbcc.smul continuousOn_const)
    have he : (fun u ↦ (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u)) =
        fun u ↦ (T.nbg m t).sigma κc • (R.ac u • Layer.ampGen 1 0 + R.bc u • Layer.ampGen 0 1) := by
      funext u; rw [Layer.ampGen_eq_smul_add_smul (R.ac u) (R.bc u)]
    rw [he]; exact h1.const_smul ((T.nbg m t).sigma κc)
  have hcore : ∀ t' ∈ Icc (T.pl.tIn m) t, HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.node m t') :=
    fun t' ht' ↦
    (H.core t' ⟨htin0.trans ht'.1, ht'.2⟩).2 m (by omega) ht'.1
  have hode := reduced_exact_ring T m hm1 hκ hA4 t R hK hd.mu_cont hNp hxi hcore
    (H.state.1.node_ins m hm1 (by omega))
  refine ⟨hΩc, fun s hs ↦ ?_⟩
  have hsI : s ∈ Icc (T.pl.tIn m) t := ⟨by linarith [hs.1, inv_pos.2 hNp], hs.2.le⟩
  have hxR : T.pl.xi m s = R.xi (T.pl.N m) s := K0b_xi_eq T m t R hK s hsI
  have hRxiN : R.xiN s ≠ 0 := by
    intro h0; apply hxi s hsI; rw [hxR]; unfold Layer.NodeRecipeKin.xi; rw [h0, smul_zero]
  obtain ⟨hI, εa, εb, -, hεb, -, hq⟩ :=
    dressed_site_coefficients T m t εring R hd hκ hAfl hNm s hsI hRxiN
  have hεr := H.εring_le
  refine ⟨(1 + εb) * Real.exp (-(T.nbg m t).imu s), ?_, ?_, ?_⟩
  · have : -1e-5 ≤ εb := by linarith [(abs_le.1 hεb).1, hεr.2]
    have : 0 ≤ 1 + εb := by linarith
    positivity
  · have h1 : 1 + εb ≤ 1 + 1e-5 := by linarith [(abs_le.1 hεb).2, hεr.2]
    have h2 : Real.exp (-(T.nbg m t).imu s) ≤ Real.exp 1e-7 :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 hI).1])
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
  · have h := (hode s hs).2
    have hval : (T.nbg m t).nu κc (T.pl.N m) * (T.nbg m t).sigma κc * R.bc s * T.pl.Theta m s =
        (1 + εb) * Real.exp (-(T.nbg m t).imu s) * (κc * (T.pl.xi m s) 0 * T.pl.Theta m s) := by
      rw [hq, hxR]; unfold Layer.qCoef; simp only [Nat.cast_one, one_smul]; ring
    rw [hval] at h; exact h

/-- For a finished layer `m ≥ 1`, the shear `Ω_m` increases on `[t_k, u]`, at rate at most
`(1 + 10⁻⁵) e^(10⁻⁷) e^(0.123) 0.312 κ_c A_flat ψ₀(m + 1)`. -/
private theorem RInputsRing.torque_aux_layer {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m + 1 ≤ k)
    (u : ℝ) (hu : u ∈ Icc (T.pl.t k) t) :
    ContinuousOn (T.pl.Omega m) (Icc (T.pl.t k) u) ∧
    ∀ v ∈ Icc (T.pl.t k) u, ∀ w ∈ Icc v u, 0 ≤ T.pl.Omega m w - T.pl.Omega m v ∧
      T.pl.Omega m w - T.pl.Omega m v ≤
        ((1 + 1e-5) * Real.exp 1e-7) *
          (Real.exp 0.123 * 0.312 * (κc * T.pl.Aflat m) * T.pl.psi0 (m + 1)) * (w - v) := by
  have hSR := H.state.1
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨_, hle, htk, _⟩ := RInputsRing.prelim_aux_times H
  have htm : T.pl.t m ≤ T.pl.t k := hle m k (by omega) (by omega)
  obtain ⟨-, -, _, -, _, R, hK, -, -, -⟩ := RInputsRing.torque_aux_kin H m hm1 (by omega)
  obtain ⟨hΩc, hode⟩ := RInputsRing.torque_aux_rate H m hm1 (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hprops, -, -, -, -, -⟩ := H.run
  have htmI : T.pl.t m ∈ Icc (T.pl.tIn m) t :=
    ⟨by have := hSR.ramp_end m hm1 (by omega); have := inv_pos.2 (show (0 : ℝ) < T.pl.N (m - 1) by
        unfold Tower.TowerData.N
        split_ifs
        exacts [T.pl.base.N0_pos, Real.exp_pos _]); linarith, htm.trans htk⟩
  have hunit : IsUnit (T.pl.Rhat m (T.pl.t m) (T.pl.tIn m)) :=
    ((hprops m hm1 (by omega)).2.2 (T.pl.t m) htmI (T.pl.t m) htmI).2.2.1
  have hcont : ContinuousOn (T.pl.Omega m) (Icc (T.pl.t k) u) := hΩc.mono (Icc_subset_Icc htm hu.2)
  have hN : 0 < T.pl.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have hψ := (H.durations.2.2.2.2.1 (m + 1) (by omega) hm)
  refine ⟨hcont, fun v hv w hw ↦ ?_⟩
  have hfacts : ∀ s ∈ Ioo v w, s ∈ Ico (T.pl.t k) t ∧ T.pl.Theta m s < 0 ∧ T.pl.xiN m s ≠ 0 ∧
      -(Real.pi / 2) < T.pl.phiAng m s ∧ T.pl.Agrad m s ≤ Real.exp 0.123 * T.pl.Aflat m ∧
      0 ≤ T.pl.tauTilt m s ∧ T.pl.tauTilt m s ≤ 0.312 * T.pl.psi0 (m + 1) := by
    intro s hs
    have hsI : s ∈ Ico (T.pl.t k) t := ⟨hv.1.trans hs.1.le, lt_of_lt_of_le hs.2 (hw.2.trans hu.2)⟩
    obtain ⟨hAw, hτu, hτl, -, -⟩ := RInputsRing.prelim_aux_carried H s hsI m hm
    have hne := RInputsRing.prelim_aux_theta_ne H m hm s hsI
    have h0 : T.pl.xiN m s ≠ 0 := by
      intro h; apply (hne s ⟨htm.trans hsI.1, le_rfl⟩).2
      unfold Tower.TowerData.xi; rw [h, smul_zero]
    have hτpos := hτl hm1
    have hτabs : |T.pl.tauTilt m s| < Real.pi / 2 := by
      rw [abs_of_nonneg hτpos]
      have : T.pl.psi0 (m + 1) ≤ 0.0069 := hψ.2
      nlinarith [Real.pi_gt_three]
    have hΘ := (RInputsRing.torque_aux_theta_sign T m t s (C m) (fun _ ↦ ⟨R, hK⟩)
      (fun _ ↦ H.H1own m hm1 (by omega)) (fun _ ↦ hSR.ramp_end m hm1 (by omega))
        (htm.trans hsI.1) hsI.2.le
      (fun _ ↦ hunit) (fun u' hu' ↦ (hne u' hu').1) s ⟨htm.trans hsI.1, le_rfl⟩).1
    have hAup : T.pl.Agrad m s ≤ Real.exp 0.123 * T.pl.Aflat m := by
      have := hAw.2; rw [div_le_iff₀ (hSR.Aflat_pos m (by omega))] at this; linarith
    exact ⟨hsI, hΘ, h0, TowerEstimates.TowerData.RInputs.prelim_aux_phi T.pl m s h0
        hτabs, hAup, hτpos, hτu⟩
  have hvw : v ≤ w := hw.1
  have hF : (0 : ℝ) ≤ (1 + 1e-5) * Real.exp 1e-7 := by positivity
  have hres := TowerEstimates.TowerData.torque_increment_of_factor T.pl m v w
      ((1 + 1e-5) * Real.exp 1e-7)
      hκ hF hψ.1.le hN
    (hcont.mono (Icc_subset_Icc hv.1 hw.2))
    (fun s hs ↦ hode s ⟨by linarith [hSR.ramp_end m hm1 (by omega), (hfacts s hs).1.1, hs.1, hv.1],
      lt_of_lt_of_le hs.2 (hw.2.trans hu.2)⟩)
    (fun s hs ↦ ⟨(hfacts s hs).2.2.1, (hfacts s hs).2.2.2.1⟩)
    (fun s hs ↦ (hfacts s hs).2.1)
    (fun s hs ↦ (hfacts s hs).2.2.2.2.1)
    (fun s hs ↦ (hfacts s hs).2.2.2.2.2)
  exact hres w ⟨hvw, le_rfl⟩

/-- The same increasing, rate-bounded behaviour of the base shear `Ω₀` on `[t_k, u]`. -/
private theorem RInputsRing.torque_aux_base {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (u : ℝ)
    (hu : u ∈ Icc (T.pl.t k) t) :
    ContinuousOn (T.pl.Omega 0) (Icc (T.pl.t k) u) ∧
    ∀ v ∈ Icc (T.pl.t k) u, ∀ w ∈ Icc v u, 0 ≤ T.pl.Omega 0 w - T.pl.Omega 0 v ∧
      T.pl.Omega 0 w - T.pl.Omega 0 v ≤
        ((1 + 1e-5) * Real.exp 1e-7) *
          (Real.exp 0.123 * 0.312 * (κc * T.pl.Aflat 0) * T.pl.psi0 (0 + 1)) * (w - v) := by
  have hSR := H.state.1
  have hk := H.hk
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨_, hle, _, _⟩ := RInputsRing.prelim_aux_times H
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have htk0 : 0 ≤ T.pl.t k := by rw [← ht0]; exact hle 0 k (by omega) le_rfl
  obtain ⟨hwf1, -⟩ := H.wfAt 1 le_rfl hk
  have hψc : ContinuousOn T.pl.ψ (Icc 0 u) := by
    have h := hwf1.smoothψ.continuousOn
    have htin : (T.nbg 1 t).tIn = 0 := by cas
    have hτ : (T.nbg 1 t).τ = t := rfl
    rw [htin, hτ] at h
    refine ((h.mono (Icc_subset_Icc_right hu.2)).congr fun s hs ↦ ?_)
    change T.pl.ψ s = T.pl.ψ (min s t)
    rw [min_eq_left (hs.2.trans hu.2)]
  have hsinc : ContinuousOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (Icc 0 u) :=
    Real.continuous_sin.comp_continuousOn hψc
  have hΩdef : T.pl.Omega 0 = fun s ↦ κc * T.pl.base.A0 * ∫ τ in (0 : ℝ)..s,
      Real.sin (T.pl.ψ τ) := by
    rfl
  have hint : ∀ a b', a ∈ Icc 0 u → b' ∈ Icc 0 u →
      IntervalIntegrable (fun τ ↦ Real.sin (T.pl.ψ τ)) MeasureTheory.volume a b' := fun a b' ha hb ↦
    (hsinc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0u : (0 : ℝ) ≤ u := htk0.trans hu.1
  have hFc : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (T.pl.ψ τ)) (Icc 0 u) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (μ := MeasureTheory.volume)
      (hint 0 u ⟨le_rfl, h0u⟩ ⟨h0u, le_rfl⟩) (by rw [Set.uIcc_of_le h0u]; exact ⟨le_rfl, h0u⟩)
    rwa [Set.uIcc_of_le h0u] at h
  have hcont : ContinuousOn (T.pl.Omega 0) (Icc (T.pl.t k) u) := by
    rw [hΩdef]
    exact (hFc.mono (Icc_subset_Icc_left htk0)).const_smul (κc * T.pl.base.A0) |>.congr
     (fun s _ ↦ by simp [smul_eq_mul])
  have hderiv : ∀ s ∈ Ioo (T.pl.t k) u,
      HasDerivAt (T.pl.Omega 0) (κc * (T.pl.xi 0 s) 0 * T.pl.Theta 0 s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt htk0 hs.1
    have hF : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (T.pl.ψ τ))
        (Real.sin (T.pl.ψ s)) s := by
      apply intervalIntegral.integral_hasDerivAt_right
          (hint 0 s ⟨le_rfl, htk0.trans hu.1⟩ ⟨hs0.le, hs.2.le⟩)
      · exact (hsinc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
            isOpen_Ioo _ ⟨hs0, hs.2⟩
      · exact hsinc.continuousAt (Icc_mem_nhds hs0 hs.2)
    obtain ⟨-, hΘ0, -, hx0⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl s
    have hN := T.pl.base.N0_pos
    have hval : κc * (T.pl.xi 0 s) 0 * T.pl.Theta 0 s =
        κc * T.pl.base.A0 * Real.sin (T.pl.ψ s) := by
      grind
    rw [hΩdef, hval]
    exact hF.const_mul (κc * T.pl.base.A0)
  obtain ⟨-, hfan⟩ := H.fan
  have hψ1 := H.durations.2.2.2.2.1 1 le_rfl hk
  have hN0 : 0 < T.pl.N 0 := by unfold Tower.TowerData.N; simpa using T.pl.base.N0_pos
  have hF1 : (0 : ℝ) ≤ (1 + 1e-5) * Real.exp 1e-7 := by positivity
  have hF1' : (1 : ℝ) ≤ (1 + 1e-5) * Real.exp 1e-7 := by cega
  refine ⟨hcont, fun v hv w hw ↦ ?_⟩
  have hvw : v ≤ w := hw.1
  have hres := TowerEstimates.TowerData.torque_increment_of_factor T.pl 0 v w
      ((1 + 1e-5) * Real.exp 1e-7) hκ
      hF1 hψ1.1.le hN0
    (hcont.mono (Icc_subset_Icc hv.1 hw.2))
    (fun s hs ↦ ⟨1, zero_le_one, hF1', by grind⟩)
    (fun s hs ↦ by grind)
    (fun s _ ↦ by
      rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl s).2.1]
      exact neg_neg_of_pos (div_pos (by linarith [T.pl.base.A0_ge]) T.pl.base.N0_pos))
    (fun s _ ↦ by
      rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl s).2.2.1,
          ← TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl]
      have : (1 : ℝ) ≤ Real.exp 0.123 := Real.one_le_exp (by norm_num)
      nlinarith [hSR.Aflat_pos 0 (by omega)])
    (fun s hs ↦ by
      have hsI : s ∈ Ico (T.pl.t k) t := ⟨hv.1.trans hs.1.le, lt_of_lt_of_le hs.2 (hw.2.trans hu.2)⟩
      obtain ⟨-, -, -, -, hτb⟩ := hfan s hsI
      obtain ⟨hlo, -⟩ := hτb 0 (by omega)
      have hcar := (RInputsRing.prelim_aux_carried H s hsI 0 (by omega)).2.1
      have hpk := (H.durations.2.2.2.2.1 k hk le_rfl).1
      exact ⟨by nlinarith, hcar⟩)
  exact hres w ⟨hvw, le_rfl⟩

/-- The torque bound of Theorem R: for every finished layer the shear `Ω_m` is positive and
increasing in the stage, and the clock increment is at most `(1 + 1.1·10⁻⁵)` times the planar
increment, with the clock in `[clock(t_{m+1}), 2.42 + 0.003(1 + 1.1·10⁻⁵) + 10⁻⁷]`. -/
theorem RInputsRing.torque {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, m + 1 ≤ k → ∀ u ∈ Icc (T.pl.t k) t,
      (∀ v ∈ Icc (T.pl.t k) u, T.pl.Omega m v ≤ T.pl.Omega m u) ∧
      T.pl.clock m u - T.pl.clock m (T.pl.t k) ≤ (1 + 1.1e-5) * T.pl.incrC m k ∧
      T.pl.clock m (T.pl.t (m + 1)) ≤ T.pl.clock m u ∧
      T.pl.clock m u ≤ 2.42 + 0.003 * (1 + 1.1e-5) + 1e-7 ∧
      0 < T.pl.Omega m u := by
  intro m hm u hu
  have hSR := H.state.1
  have hk := H.hk
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨_, hle, _, _⟩ := RInputsRing.prelim_aux_times H
  have hrow : ContinuousOn (T.pl.Omega m) (Icc (T.pl.t k) u) ∧
      ∀ v ∈ Icc (T.pl.t k) u, ∀ w ∈ Icc v u, 0 ≤ T.pl.Omega m w - T.pl.Omega m v ∧
        T.pl.Omega m w - T.pl.Omega m v ≤
          ((1 + 1e-5) * Real.exp 1e-7) *
            (Real.exp 0.123 * 0.312 * (κc * T.pl.Aflat m) * T.pl.psi0 (m + 1)) * (w - v) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact RInputsRing.torque_aux_base H u hu
    · exact RInputsRing.torque_aux_layer H m h0 hm u hu
  obtain ⟨-, hvw⟩ := hrow
  have hmono : ∀ v ∈ Icc (T.pl.t k) u, T.pl.Omega m v ≤ T.pl.Omega m u := fun v hv ↦ by
    linarith [(hvw v hv u ⟨hv.2, le_rfl⟩).1]
  have hAf := hSR.Aflat_pos m (by omega)
  have hm1k : T.pl.t (m + 1) ≤ T.pl.t k := hle (m + 1) k hm le_rfl
  have hS4 := hSR.S4_grad m (by omega) (T.pl.t (m + 1)) ⟨hle m (m + 1) (by omega) hm, hm1k⟩
  have hApos : 0 < T.pl.Agrad m (T.pl.t (m + 1)) := by
    have := lt_of_lt_of_le (Real.exp_pos _) hS4.1
    rw [lt_div_iff₀ hAf] at this; linarith
  have hσS2pos : 0 < T.pl.sigmaS2 m := by
    unfold Tower.TowerData.sigmaS2; exact Real.sqrt_pos.2 (mul_pos hκ hApos)
  have hσF : T.pl.sigmaFlat m = Real.sqrt (κc * T.pl.Aflat m) := rfl
  have hσFpos : 0 < T.pl.sigmaFlat m := by rw [hσF]; exact Real.sqrt_pos.2 (mul_pos hκ hAf)
  have hratio : κc * T.pl.Aflat m ≤ Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m := by
    have h1 : Real.exp (-(1e-6 : ℝ)) * (κc * T.pl.Aflat m) ≤
        κc * T.pl.Agrad m (T.pl.t (m + 1)) := by
      have := hS4.1; rw [le_div_iff₀ hAf] at this; nlinarith
    have h2 : Real.sqrt (Real.exp (-(1e-6 : ℝ)) * (κc * T.pl.Aflat m)) ≤ T.pl.sigmaS2 m := by
      unfold Tower.TowerData.sigmaS2; exact Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (Real.exp_pos _).le, ← hσF,
      show Real.sqrt (Real.exp (-(1e-6 : ℝ))) = Real.exp (-(5e-7 : ℝ)) by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num] at h2
    have h3 : κc * T.pl.Aflat m = T.pl.sigmaFlat m * T.pl.sigmaFlat m := by
      rw [hσF, Real.mul_self_sqrt (mul_pos hκ hAf).le]
    have h4 : T.pl.sigmaFlat m ≤ Real.exp 5e-7 * T.pl.sigmaS2 m := by
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (5e-7 : ℝ)).le
      rw [← mul_assoc, ← Real.exp_add, show (5e-7 : ℝ) + -(5e-7) = 0 by norm_num,
          Real.exp_zero, one_mul] at this
      exact this
    rw [h3]; nlinarith
  have hdur := H.durations.2.1
  have hsizes := schedule_sizes_ring pde T Cg k H.state
  have hψ := hsizes.1 (m + 1) (by omega) hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ := hsizes
  have hςpos := (hlast k hk le_rfl).1
  have hinc := (hvw (T.pl.t k) ⟨le_rfl, hu.1⟩ u ⟨hu.1, le_rfl⟩).2
  have hclock_diff : T.pl.clock m u - T.pl.clock m (T.pl.t k) =
      (T.pl.Omega m u - T.pl.Omega m (T.pl.t k)) / T.pl.sigmaS2 m := by
    unfold Tower.TowerData.clock; rw [sub_div]
  have hut : u - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k := by linarith [hu.2]
  have hexp : Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7 + 1e-7) ≤ 1.1334 := by cega
  have hsteer : T.pl.steer (m + 1) = T.pl.steerSched (m + 1) := (hSR.sched (m + 1) (by omega) hm).1
  have hincrC : T.pl.incrC m k = 0.356 * (T.pl.psi0Sched (m + 1) * T.pl.sigmaFlat m) *
      T.pl.varsigma k := by
    unfold Tower.TowerData.incrC Tower.TowerData.psi0Sched
    rw [hsteer, hσF, Nat.add_sub_cancel, Real.sqrt_eq_rpow]
    have hf : 0 < T.pl.frakA m := mul_pos hκ hAf
    have : T.pl.frakA m ^ (1 / 6 : ℝ) = T.pl.frakA m ^ (-(1 / 3 : ℝ)) * T.pl.frakA m ^
        (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hf]; norm_num
    change 0.356 * T.pl.steerSched (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ) * T.pl.varsigma k =
      0.356 * (T.pl.steerSched (m + 1) * T.pl.frakA m ^ (-(1 / 3 : ℝ)) *
        (κc * T.pl.Aflat m) ^ (1 / 2 : ℝ)) * T.pl.varsigma k
    rw [this]; unfold Tower.TowerData.frakA; ring
  have hSpos : 0 < T.pl.psi0Sched (m + 1) :=
    ((schedule_sizes_ring pde T Cg k H.state).2.1 (m + 1) (by omega) (by omega)).1
  have hFpos : (0 : ℝ) ≤ (1 + 1e-5) * Real.exp 1e-7 := by positivity
  have hΔ : T.pl.clock m u - T.pl.clock m (T.pl.t k) ≤ (1 + 1.1e-5) * T.pl.incrC m k := by
    rw [hclock_diff, div_le_iff₀ hσS2pos, hincrC]
    have h1 : T.pl.Omega m u - T.pl.Omega m (T.pl.t k) ≤
        ((1 + 1e-5) * Real.exp 1e-7) *
          (Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
          (Real.exp 4e-7 * T.pl.psi0Sched (m + 1))) * (Real.exp 0.0022 * T.pl.varsigma k) := by
      refine hinc.trans ?_
      have ha : 0 ≤ Real.exp 0.123 * 0.312 := by positivity
      have hd0 : 0 ≤ u - T.pl.t k := by linarith [hu.1]
      have hψ0 : 0 ≤ T.pl.psi0 (m + 1) := hψ.1.le
      have hX0 : 0 ≤ Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m := by positivity
      have s1 : Real.exp 0.123 * 0.312 * (κc * T.pl.Aflat m) * T.pl.psi0 (m + 1) ≤
          Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
            T.pl.psi0 (m + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio ha) hψ0
      have s2 : Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
          T.pl.psi0 (m + 1) ≤
          Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
            (Real.exp 4e-7 * T.pl.psi0Sched (m + 1)) :=
        mul_le_mul_of_nonneg_left hψ.2.2.2 (mul_nonneg ha hX0)
      have s12 := s1.trans s2
      have s3 : ((1 + 1e-5) * Real.exp 1e-7) *
          (Real.exp 0.123 * 0.312 * (κc * T.pl.Aflat m) * T.pl.psi0 (m + 1)) * (u - T.pl.t k) ≤
          ((1 + 1e-5) * Real.exp 1e-7) *
            (Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
            (Real.exp 4e-7 * T.pl.psi0Sched (m + 1))) * (u - T.pl.t k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s12 hFpos) hd0
      have s4 : ((1 + 1e-5) * Real.exp 1e-7) *
          (Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
            (Real.exp 4e-7 * T.pl.psi0Sched (m + 1))) * (u - T.pl.t k) ≤
          ((1 + 1e-5) * Real.exp 1e-7) *
            (Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
            (Real.exp 4e-7 * T.pl.psi0Sched (m + 1))) * (Real.exp 0.0022 * T.pl.varsigma k) :=
        mul_le_mul_of_nonneg_left hut (by positivity)
      linarith only [s3, s4]
    have h2 : ((1 + 1e-5) * Real.exp 1e-7) *
        (Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.pl.sigmaFlat m * T.pl.sigmaS2 m) *
          (Real.exp 4e-7 * T.pl.psi0Sched (m + 1))) * (Real.exp 0.0022 * T.pl.varsigma k) =
        ((1 + 1e-5) * Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7 + 1e-7) * 0.312) *
          (T.pl.psi0Sched (m + 1) * T.pl.sigmaFlat m * T.pl.varsigma k) * T.pl.sigmaS2 m := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [h2] at h1
    refine h1.trans ?_
    have hP : 0 ≤ T.pl.psi0Sched (m + 1) * T.pl.sigmaFlat m * T.pl.varsigma k * T.pl.sigmaS2 m := by
      positivity
    have hnum : (1 + 1e-5) * Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7 + 1e-7) * 0.312 ≤
        (1 + 1.1e-5) * 0.356 := by
      linarith
    have key := mul_le_mul_of_nonneg_right hnum hP
    have e3 : (1 + 1e-5) * Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7 + 1e-7) * 0.312 *
          (T.pl.psi0Sched (m + 1) * T.pl.sigmaFlat m * T.pl.varsigma k) * T.pl.sigmaS2 m =
        (1 + 1e-5) * Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7 + 1e-7) * 0.312 *
          (T.pl.psi0Sched (m + 1) * T.pl.sigmaFlat m * T.pl.varsigma k * T.pl.sigmaS2 m) := by ring
    have e4 :
        (1 + 1.1e-5) * (0.356 * (T.pl.psi0Sched (m + 1) * T.pl.sigmaFlat m) * T.pl.varsigma k) *
        T.pl.sigmaS2 m =
        (1 + 1.1e-5) * 0.356 * (T.pl.psi0Sched (m + 1) * T.pl.sigmaFlat m *
          T.pl.varsigma k * T.pl.sigmaS2 m) := by ring
    rw [e3, e4]; exact key
  have hm_lt : m < k := by omega
  have hland := hSR.S2_land m hm_lt
  have hpast := hSR.S2_incr m hm_lt (T.pl.t k) ⟨hm1k, le_rfl⟩
  have hc_tk : T.pl.clock m (T.pl.t k) ≤ T.pl.clock m u := by
    unfold Tower.TowerData.clock
    exact div_le_div_of_nonneg_right (hmono (T.pl.t k) ⟨le_rfl, hu.1⟩) hσS2pos.le
  have htotal := (schedule_sizes_ring pde T Cg k H.state).2.2.2.2.1 m hm
  have hsplit : ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.pl.incrC m k' =
      (∑ k' ∈ Finset.Ico (m + 1) k, T.pl.incrC m k') + T.pl.incrC m k :=
        Finset.sum_Ico_succ_top hm _
  have hcu : T.pl.clock m u ≤ 2.42 + 0.003 * (1 + 1.1e-5) + 1e-7 := by
    have e1 : T.pl.clock m u = T.pl.clock m (T.pl.t (m + 1)) +
        (T.pl.clock m (T.pl.t k) - T.pl.clock m (T.pl.t (m + 1))) +
        (T.pl.clock m u - T.pl.clock m (T.pl.t k)) := by ring
    rw [e1]
    have hl2 := hland.2
    have hp2 := hpast.2
    rw [hsplit, mul_add] at htotal
    unfold TowerData.ηrelR at hp2
    linarith only [hl2, hp2, htotal, hΔ]
  refine ⟨hmono, hΔ, by linarith only [hpast.1, hc_tk], hcu, ?_⟩
  have hc : 2.12 ≤ T.pl.clock m u := by linarith only [hland.1, hpast.1, hc_tk]
  unfold Tower.TowerData.clock at hc
  rw [le_div_iff₀ hσS2pos] at hc
  nlinarith

/-- The flat amplitudes below layer `m` sum to at most `(1 + 2·10⁻¹⁰) A_flat(m - 1)`. -/
theorem feed_ring_aux_sumA {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, 1 ≤ m → m ≤ k → ∑ i ∈ Finset.range m, T.pl.Aflat i ≤ (1 + 2e-10) * T.pl.Aflat (m - 1) := by
  have hSR := H.state.1
  obtain ⟨hchain, -, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  intro m hm hmk
  induction m, hm using Nat.le_induction with
  | base => simp; linarith [hSR.Aflat_pos 0 (by omega)]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have h1 := ih (by omega)
    have h2 := hchain (m - 1) m (by omega) (by omega)
    rw [show m - (m - 1) = 1 by omega, pow_one] at h2
    have h0 := hSR.Aflat_pos m (by omega)
    nlinarith

/-- The gradients of the landed layers stay within `[e^(-10⁻⁶), e^(0.123)] A_flat` from their
landing to `t_k`. -/
theorem feed_ring_aux_Apast {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ i, i ≤ k → ∀ s ∈ Icc (T.pl.t i) (T.pl.t k),
      Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat i ≤ T.pl.Agrad i s ∧
      T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat i := by
  have hSR := H.state.1
  have hκ := RInputsRing.prelim_aux_kpos H
  intro i hi s hs
  obtain ⟨hlo, hhi⟩ := hSR.S4_grad i hi s hs
  have hAf := hSR.Aflat_pos i hi
  rw [le_div_iff₀ hAf] at hlo
  rw [div_le_iff₀ hAf] at hhi
  refine ⟨by linarith, hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hAf.le)⟩
  obtain ⟨_, _, _, _, _, hA, -, -, -, -, hlast⟩ := schedule_sizes_ring pde T Cg k H.state
  rcases Nat.eq_zero_or_pos i with h0 | h1
  · subst h0
    have : ∑ k' ∈ Finset.Ico 0 k, T.pl.incrA 0 k' = 0 :=
      Finset.sum_eq_zero (fun k' _ ↦ by unfold Tower.TowerData.incrA; simp)
    rw [this]; unfold Tower.TowerData.ηabs TowerData.ηrelR; norm_num
  · have htot := hA i h1 hi
    obtain ⟨fA, ρ, hG, -, -, hst⟩ :=
      TowerEstimates.TowerData.schedule_prefix T.pl k hSR.toStateCore
    have hnn : ∀ k' ∈ Finset.Ico i (k + 1), 0 ≤ T.pl.incrA i k' := by
      intro k' hk'
      have hk'' := Finset.mem_Ico.1 hk'
      unfold Tower.TowerData.incrA
      rw [ite_eq_right (by omega)]
      have hst' : 0 < T.pl.steer i := by
        change 0 < (T.pl.P i).steer
        rw [(hSR.sched i h1 hi).1, ← hst i (by omega)]
        exact (Tower.Schedule.Lm_le_pos_aux fA ρ hG).1 i
      have hς := (hlast k' (by omega) (by omega)).1
      have hf : 0 ≤ T.pl.frakA (i - 1) ^ (1 / 6 : ℝ) :=
        Real.rpow_nonneg (mul_pos hκ (hSR.Aflat_pos (i - 1) (by omega))).le _
      positivity
    have hsub : ∑ k' ∈ Finset.Ico i k, T.pl.incrA i k' ≤ ∑ k' ∈ Finset.Ico i (k + 1),
        T.pl.incrA i k' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        (fun k' hk' _ ↦ hnn k' hk')
    unfold Tower.TowerData.ηabs TowerData.ηrelR
    have hη : (0 : ℝ) ≤ 1 + 1.1e-5 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hsub hη]

/-- A landed layer `m` lives at most `e^(0.0022)(1.2 ρ_m^(1/2) + 1.21)` in units of `1/σ_m`. -/
theorem feed_ring_aux_life {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, 1 ≤ m → m ≤ k →
      T.pl.sigmaFlat m * (t - T.pl.t m) ≤
        Real.exp 0.0022 * (1.2 * T.pl.rho m ^ (1 / 2 : ℝ) + 1.21) :=
  (RInputsRing.toCore H).feed_aux_life (RInputsRing.durations H).2.1

/-- Grönwall for the logarithm: if `|f'/f| ≤ K` on `(a, b)` with `K (b - a) ≤ B`, then `f` stays
nonzero and within the factor `e^(±B)` of `|f(a)|`. -/
private theorem feed_ring_aux_logincr (f : ℝ → ℝ) (a b K B : ℝ) (hK : 0 ≤ K) (hKB : K * (b - a) ≤ B)
    (hcont : ContinuousOn f (Icc a b)) (hfa : f a ≠ 0)
    (hder : ∀ s ∈ Ioo a b, f s ≠ 0 ∧ ∃ r, HasDerivAt f r s ∧ |r / f s| ≤ K) :
    ∀ u ∈ Icc a b, f u ≠ 0 ∧ Real.exp (-B) * |f a| ≤ |f u| ∧ |f u| ≤ Real.exp B * |f a| := by
  have hbefore : ∀ u' ∈ Ico a b, |Real.log (f u') - Real.log (f a)| ≤ B := by
    intro u' hu'
    have hne : ∀ s ∈ Icc a u', f s ≠ 0 := by grind
    have hcont' : ContinuousOn (fun s ↦ Real.log (f s)) (Icc a u') :=
      (hcont.mono (Icc_subset_Icc_right hu'.2.le)).log hne
    have hinc := TowerEstimates.increment_of_rate (fun s ↦ Real.log (f s)) a u' (-K) K hcont'
      (fun s hs ↦ by
        obtain ⟨hfs, r, hd, hr⟩ := hder s ⟨hs.1, lt_of_lt_of_le hs.2 hu'.2.le⟩
        exact ⟨_, hd.log hfs, (abs_le.1 hr).1, (abs_le.1 hr).2⟩)
      u' ⟨hu'.1, le_rfl⟩
    have hlen : K * (u' - a) ≤ B := (mul_le_mul_of_nonneg_left (by linarith [hu'.2]) hK).trans hKB
    rw [abs_le]; constructor <;> nlinarith [hinc.1, hinc.2]
  have hratio : ∀ u' ∈ Ico a b, f u' ≠ 0 ∧ Real.exp (-B) * |f a| ≤ |f u'| ∧
      |f u'| ≤ Real.exp B * |f a| := by
    intro u' hu'
    have hne : f u' ≠ 0 := by grind
    have hb := abs_le.1 (hbefore u' hu')
    have e1 : |f u'| = Real.exp (Real.log (f u') - Real.log (f a)) * |f a| := by
      rw [Real.exp_sub, Real.exp_log_eq_abs hne, Real.exp_log_eq_abs hfa]
      field_simp
    refine ⟨hne, ?_, ?_⟩
    · rw [e1]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb.1) (abs_nonneg _)
    · rw [e1]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb.2) (abs_nonneg _)
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hut | hut
  · exact hratio u ⟨hu.1, hut⟩
  · subst hut
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      have hB0 : 0 ≤ B := le_trans (mul_nonneg hK (by linarith)) hKB
      refine ⟨hfa, ?_, ?_⟩
      · have : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith [abs_nonneg (f a)]
      · have : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB0
        nlinarith [abs_nonneg (f a)]
    · have hcw : ContinuousWithinAt (fun s ↦ |f s|) (Ico a u) u :=
        ((continuous_abs.comp_continuousOn hcont) u ⟨hu.1, le_rfl⟩).mono
          (fun s hs ↦ ⟨hs.1, hs.2.le⟩)
      have : (nhdsWithin u (Ico a u)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h0.ne]; exact ⟨hu.1, le_rfl⟩
      have hev : ∀ᶠ s in nhdsWithin u (Ico a u),
          Real.exp (-B) * |f a| ≤ |f s| ∧ |f s| ≤ Real.exp B * |f a| :=
        eventually_nhdsWithin_of_forall fun s hs ↦ (hratio s hs).2
      have hlo := ge_of_tendsto hcw (hev.mono fun s hs ↦ hs.1)
      have hhi := le_of_tendsto hcw (hev.mono fun s hs ↦ hs.2)
      have hpos : 0 < |f u| := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (abs_pos.2 hfa)) hlo
      exact ⟨abs_pos.1 hpos, hlo, hhi⟩

/-- The accumulated relative rate of `Θ_m` over its life is small, from the life bound and the
gauges. -/
private theorem feed_ring_aux_total {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (3.75 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) +
      1.000012 * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m) *
        (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)))) * (t -
        T.pl.t m) ≤ 1e-8 := by
  have hoffT := (H.offSmall m hm1 hmk).2.1
  obtain ⟨-, -, _, -⟩ := RInputsRing.prelim_aux_times H
  suffices hmain : 3.75 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) *
      (t - T.pl.t m) ≤ 5e-9 by
    linarith
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨-, -, -, -, -, -, -, -, -, hρ, -⟩ := schedule_sizes_ring pde T Cg k H.state
  have hρm := hρ m hm1 hmk
  have hlife := feed_ring_aux_life H m hm1 hmk
  have hrho : T.pl.Aflat (m - 1) / T.pl.Aflat m = (T.pl.rho m)⁻¹ := by
    unfold Tower.TowerData.rho; rw [inv_div]
  have hρpos : 0 < T.pl.rho m := by linarith
  have hsq : (5.2e11 : ℝ) ≤ T.pl.rho m ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)] <;> nlinarith
  have hy : 0 < T.pl.rho m ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
  have hysq : T.pl.rho m ^ (1 / 2 : ℝ) * T.pl.rho m ^ (1 / 2 : ℝ) = T.pl.rho m := by cas
  have he : Real.exp 0.0022 ≤ 1.0023 := by cega
  have e1 : 3.75 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) * (t - T.pl.t m)
      = 3.75 * (T.pl.sigmaFlat m * (t - T.pl.t m)) * (T.pl.rho m)⁻¹ := by rw [hrho]; ring
  rw [e1]
  have h1 : 3.75 * (T.pl.sigmaFlat m * (t - T.pl.t m)) * (T.pl.rho m)⁻¹ ≤
      3.75 * (Real.exp 0.0022 * (1.2 * T.pl.rho m ^ (1 / 2 : ℝ) + 1.21)) * (T.pl.rho m)⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlife (by norm_num)) (inv_pos.2 hρpos).le
  refine h1.trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ hρpos]
  nlinarith [mul_le_mul hsq hsq (by norm_num) hy.le, hysq, he, Real.exp_pos (0.0022 : ℝ)]

/-- Under the Theorem R inputs the frequencies are positive and `N_m⁻¹ P_m ≥ 0`. -/
theorem RInputsRing.N_pos_gauge_nonneg {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, m ≤ k → 0 < T.pl.N m ∧ 0 ≤ Real.log (T.pl.N m) ∧
    0 ≤ T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m := by
  have hSR := H.state.1
  have hlog : ∀ m, m ≤ k → 0 < T.pl.N m ∧ 0 ≤ Real.log (T.pl.N m) := by
    intro m hm
    induction m with
    | zero =>
      have h1 := H.base.N0_ge
      have h2 := hSR.S7_base
      have h3 : (100 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
        rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hN0 : (1 : ℝ) ≤ T.pl.N 0 := by unfold Tower.TowerData.N; simp only [ite_true]; linarith
      exact ⟨by linarith, Real.log_nonneg hN0⟩
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        have hr := H.r0_small.1
        have hr0 : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos
        have hpos : 0 < T.pl.N 1 := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1
        exact ⟨hpos, by simpa using (hr0.le.trans hr)⟩
      · obtain ⟨-, hl⟩ := ih (by omega)
        have hg := (hSR.S7_gauge n hn (by omega)).2.2.2
        exact ⟨TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (n + 1), by linarith⟩
  intro m hm
  obtain ⟨hN, hl⟩ := hlog m hm
  refine ⟨hN, hl, mul_nonneg (Real.rpow_nonneg hN.le _) ?_⟩
  unfold Tower.TowerData.gaugeJ
  exact Real.rpow_nonneg hl _

/-- With base tolerance at most `10⁻¹⁰`, the ring jet tolerances are nonnegative and their
cumulative sums are at most `1.6·10⁻⁸`. -/
theorem RInputsRing.epsJRing_nonneg_sum_le {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hε0 : T.epsJRing Cε 0 ≤ 1e-10) :
    (∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i) ∧
    ∀ m, m ≤ k + 1 → 0 ≤ TowerEstimates.epsUpTo (T.epsJRing Cε) m ∧
    TowerEstimates.epsUpTo (T.epsJRing Cε) m ≤ 1.6e-8 := by
  have heq : ∀ i, 1 ≤ i → T.epsJRing Cε i = T.pl.epsJ Cε i := by
    intro i hi
    unfold TowerData.epsJRing Tower.TowerData.epsJ TowerData.gaugeL Tower.TowerData.gaugeJ
        Layer.LayerParams.gauge Tower.TowerData.N
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have h00 : 0 ≤ T.epsJRing Cε 0 := by
    obtain ⟨hN1, -, hl1⟩ := (RInputsRing.N_pos_gauge_nonneg H 1 H.hk)
    unfold TowerData.epsJRing TowerData.gaugeL Layer.LayerParams.gauge
    rw [ite_eq_left rfl]
    refine mul_nonneg (Real.rpow_nonneg hN1.le _) (Real.rpow_nonneg ?_ _)
    have : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [← this]
    unfold Tower.TowerData.gaugeJ at hl1
    by_contra hneg
    push Not at hneg
    have hr := H.r0_small.1
    have hr0 : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos
    linarith
  have hnn : ∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0; exact h00
    · rw [heq i h1]; exact (H.abs.2.1 i (by omega)).1
  refine ⟨hnn, fun m hm ↦ ?_⟩
  obtain ⟨hε0', hε1, hε2⟩ := TowerEstimates.epsUpTo_le (T.pl.epsJ Cε) _ (k + 1) H.abs m hm
  have hsplit : TowerEstimates.epsUpTo (T.epsJRing Cε) m ≤ T.epsJRing Cε 0 / 1.84 +
      TowerEstimates.epsUpTo (T.pl.epsJ Cε) m := by
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · subst h0; unfold TowerEstimates.epsUpTo; simp only [Finset.range_zero,
          Finset.sum_empty, add_zero]; positivity
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      unfold TowerEstimates.epsUpTo
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h2 : ∑ i ∈ Finset.range n, T.epsJRing Cε (i + 1) / 1.84 = ∑ i ∈ Finset.range n,
          T.pl.epsJ Cε (i + 1) / 1.84 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [heq (i + 1) (by omega)]
      have h3 : 0 ≤ T.pl.epsJ Cε 0 / 1.84 := by unfold Tower.TowerData.epsJ; simp
      rw [h2]; linarith
  refine ⟨?_, hsplit.trans ?_⟩
  · unfold TowerEstimates.epsUpTo
    exact Finset.sum_nonneg fun i hi ↦
        div_nonneg (hnn i (by have := Finset.mem_range.1 hi; omega)) (by norm_num)
  · have h4 : T.epsJRing Cε 0 / 1.84 ≤ 0.6e-8 := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.84)).2
      linarith only [hε0]
    linarith

/-- The gauge `P_m` and the node offset scale `P_m N_m^(-2+2β) P_m` are nonnegative. -/
private theorem feed_ring_aux_off0 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    0 ≤ T.gaugeL Cg m ∧ 0 ≤ T.gaugeL Cg m *
      (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) := by
  have hSR := H.state.1
  have hl : 0 ≤ Real.log (T.pl.N m) := by
    induction m with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        have hr := H.r0_small.1
        have hr0 : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos
        simpa using (hr0.le.trans hr)
      · have hg := (hSR.S7_gauge n hn (by omega)).2.2.2
        have := ih hn (by omega)
        linarith
  have hN : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hg : 0 ≤ T.gaugeL Cg m := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    have : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [← this]; exact Real.rpow_nonneg hl _
  exact ⟨hg, mul_nonneg hg (mul_nonneg (Real.rpow_nonneg hN.le _) hg)⟩

/-- Under the Theorem R inputs, each layer `1 ≤ m ≤ k` has a dressed recipe with the tower
kinematics on a well-formed node background with `A_flat = A_flat4(m) ≥ 1`, continuous generator,
matching nonzero wave vectors, and `0 ≤ t_in ≤ t_m ≤ t`. -/
private theorem feed_ring_aux_kin {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∃ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t), T.IsKinOnRing m t R ∧
    Layer.DressHyp R εring ∧ (T.nbg m t).WellFormed ∧
      1 ≤ (T.nbg m t).Aflat ∧ (T.nbg m t).Aflat = T.pl.Aflat4 m ∧ 0 < T.pl.Aflat4 m ∧
      ContinuousOn (fun u ↦ (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u))
        (Icc (T.pl.tIn m) t) ∧
      (∀ u ∈ Icc (T.pl.tIn m) t, T.pl.xi m u = R.xi (T.pl.N m) u ∧ T.pl.xi m u ≠ 0 ∧ R.xiN u ≠ 0) ∧
      0 ≤ T.pl.tIn m ∧ T.pl.tIn m ≤ T.pl.t m ∧ T.pl.t m ≤ t := by
  have hSR := H.state.1
  obtain ⟨_, hle, htk, _⟩ := RInputsRing.prelim_aux_times H
  have htin0 : 0 ≤ T.pl.tIn m := by
    have := hle 0 (m - 1) (by omega) (by omega); rw [hSR.t_zero] at this; exact this
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  obtain ⟨R, hK, hD, hcad, hcbd⟩ := H.kin t ⟨htk, le_rfl⟩ m hm1 hmk
  obtain ⟨hwf, hAfl⟩ := H.wfAt m hm1 hmk
  have hc := (H.core (T.pl.tIn m) ⟨htin0, htin.trans htm⟩).1
  have hA4eq := (K0e_nbg_Aflat T m t (htin.trans htm) hc.fderiv hc.differentiableAt
    (fun i hi ↦
      (H.jets i (by omega) (T.pl.tIn m)
        ⟨hle i (m - 1) (by omega) (by omega), htin.trans htm⟩).diffθ)
    (hSR.node_ins m hm1 (by omega))).1
  have hA4 : 0 < T.pl.Aflat4 m := by rw [← hA4eq]; linarith
  have hxiN := (K1_xiN_transport_ring T m t R hK hwf).2.2
  have hxi := K0b_xi_eq T m t R hK
  have hNpos := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨-, -, hac, hbc⟩ := K2_amp_ode_ring T m hm1 t R hK hwf ⟨hcad, hcbd⟩
  refine ⟨R, hK, hD, hwf, hAfl, hA4eq, hA4, Layer.continuousOn_smul_ampGen _ hac hbc, fun u hu ↦
      ⟨hxi u hu, ?_, ?_⟩, htin0, htin, htm⟩
  · intro h0
    apply hxiN u hu
    have : T.pl.xi m u = T.pl.N m • T.pl.xiN m u := rfl
    rw [this] at h0
    exact (smul_eq_zero.1 h0).resolve_left hNpos.ne'
  · intro h0
    apply hxiN u hu
    have h1 := hxi u hu
    rw [Layer.NodeRecipeKin.xi, h0, smul_zero] at h1
    have : T.pl.xi m u = T.pl.N m • T.pl.xiN m u := rfl
    rw [this] at h1
    exact (smul_eq_zero.1 h1).resolve_left hNpos.ne'

/-- Numerical step of the rate bound of `Θ_m`. -/
private theorem feed_ring_aux_ratenum (Ω A σ Af Af1 S E εr G0 : ℝ) (hAf : 0 < Af)
    (hAf1 : 0 < Af1) (hσ : 0 ≤ σ)
    (hA : Real.exp (-(1e-6 : ℝ)) * Af ≤ A) (hΩ : |Ω| ≤ 3.3 * σ) (hS0 : 0 ≤ S)
    (hS : S ≤ Real.exp 0.123 * ((1 + 2e-10) * Af1)) (hE0 : 0 ≤ E) (hE : E ≤ 2e-8)
    (hεr : 0 ≤ εr ∧ εr ≤ 1e-5)
    (hG00 : 0 ≤ G0) (X : ℝ) (hX : 0 ≤ X) (hG0 : G0 ≤ |Ω| / A * X) :
    (1 + εr) * Real.exp 1e-7 * (|Ω| / A * (S + 1.84 * E * (Real.exp 0.123 * Af1)) + G0) ≤
      3.75 * σ * (Af1 / Af) + 1.000012 * (3.3 * σ / (Real.exp (-(1e-6 : ℝ)) * Af) * X) := by
  have hApos : 0 < A := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hA
  have hq0 : 0 ≤ σ * (Af1 / Af) := mul_nonneg hσ (div_nonneg hAf1.le hAf.le)
  have hbr : S + 1.84 * E * (Real.exp 0.123 * Af1) ≤
      Real.exp 0.123 * (1 + 2e-10 + 3.68e-8) * Af1 := by
    nlinarith
  have hbr0 : 0 ≤ S + 1.84 * E * (Real.exp 0.123 * Af1) := by positivity
  have hΩA : |Ω| / A ≤ 3.3 * σ / (Real.exp (-(1e-6 : ℝ)) * Af) := by
    rw [div_le_div_iff₀ hApos (mul_pos (Real.exp_pos _) hAf)]
    calc |Ω| * (Real.exp (-(1e-6 : ℝ)) * Af) ≤ (3.3 * σ) * (Real.exp (-(1e-6 : ℝ)) * Af) :=
          mul_le_mul_of_nonneg_right hΩ (by positivity)
      _ ≤ 3.3 * σ * A := mul_le_mul_of_nonneg_left hA (by positivity)
  have hexp : Real.exp 0.123 / Real.exp (-(1e-6 : ℝ)) ≤ 1.1309 := by cega
  have hplanar : |Ω| / A * (S + 1.84 * E * (Real.exp 0.123 * Af1)) ≤ 3.733 * σ * (Af1 / Af) := by
    calc |Ω| / A * (S + 1.84 * E * (Real.exp 0.123 * Af1))
        ≤ (3.3 * σ / (Real.exp (-(1e-6 : ℝ)) * Af)) *
          (Real.exp 0.123 * (1 + 2e-10 + 3.68e-8) * Af1) :=
          mul_le_mul hΩA hbr hbr0 (div_nonneg (mul_nonneg (by norm_num) hσ)
            (mul_pos (Real.exp_pos _) hAf).le)
      _ = (3.3 * (1 + 2e-10 + 3.68e-8)) * (Real.exp 0.123 / Real.exp (-(1e-6 : ℝ))) * σ *
          (Af1 / Af) := by
          ring
      _ ≤ (3.3 * (1 + 2e-10 + 3.68e-8)) * 1.1309 * σ * (Af1 / Af) := by nlinarith
      _ ≤ 3.733 * σ * (Af1 / Af) := by nlinarith
  have hex : Real.exp (1e-7 : ℝ) ≤ 1.000001 := by cega
  have hdress : (1 + εr) * Real.exp 1e-7 ≤ (1 + 1e-5) * 1.000001 :=
    mul_le_mul (by linarith [hεr.2]) hex (Real.exp_pos _).le (by norm_num)
  have hG0' : G0 ≤ 3.3 * σ / (Real.exp (-(1e-6 : ℝ)) * Af) * X :=
    hG0.trans (mul_le_mul_of_nonneg_right hΩA hX)
  have hX0 : 0 ≤ 3.3 * σ / (Real.exp (-(1e-6 : ℝ)) * Af) * X := by positivity
  calc (1 + εr) * Real.exp 1e-7 * (|Ω| / A * (S + 1.84 * E * (Real.exp 0.123 * Af1)) + G0)
      ≤ ((1 + 1e-5) * 1.000001) *
        (3.733 * σ * (Af1 / Af) + 3.3 * σ / (Real.exp (-(1e-6 : ℝ)) * Af) * X) :=
        mul_le_mul hdress (add_le_add hplanar hG0')
          (add_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) hApos.le) hbr0) hG00) (by norm_num)
    _ ≤ 3.75 * σ * (Af1 / Af) + 1.000012 * (3.3 * σ / (Real.exp (-(1e-6 : ℝ)) * Af) * X) := by
      nlinarith [hq0, hX0]

/-- Numerical step: `|(-p)/x² · Ω/Θ| ≤ |Ω|/(|Θ| x) · X` when `|p| ≤ x n_E` and `n_E ≤ X`. -/
private theorem feed_ring_aux_offnum (p Ω Θ x nE X : ℝ) (hx : 0 < x) (hΘ : Θ ≠ 0)
    (hp : |p| ≤ x * nE)
    (hE : nE ≤ X) :
    |(-p) / x ^ 2 * Ω / Θ| ≤ |Ω| / (|Θ| * x) * X := by
  have hΘn : 0 < |Θ| := abs_pos.2 hΘ
  have hb : |p| ≤ x * X := hp.trans (mul_le_mul_of_nonneg_left hE hx.le)
  have e1 : |(-p) / x ^ 2 * Ω / Θ| = |p| * |Ω| / (x ^ 2 * |Θ|) := by
    rw [abs_div, abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hx 2)]
    field_simp
  have e2 : |Ω| / (|Θ| * x) * X = |Ω| * X / (|Θ| * x) := by field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have hΩ0 := abs_nonneg Ω
  nlinarith [mul_le_mul_of_nonneg_right hb (mul_nonneg hΩ0 (mul_nonneg hΘn.le hx.le))]

/-- After landing `Θ_m` does not vanish and its logarithmic derivative is at most
`3.75 σ_m A_flat(m-1)/A_flat(m)` plus a gauge term from the node offset. -/
private theorem feed_ring_aux_rate {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∀ s ∈ Ioo (T.pl.t m) t, T.pl.Theta m s ≠ 0 ∧ ∃ r : ℝ, HasDerivAt (T.pl.Theta m) r s ∧
      |r / T.pl.Theta m s| ≤ 3.75 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) +
        1.000012 * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m) *
          (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m))) := by
  intro s hs
  have hSR := H.state.1
  have hκ := RInputsRing.prelim_aux_kpos H
  obtain ⟨ht, hle, htk, hlt⟩ := RInputsRing.prelim_aux_times H
  obtain ⟨hchain, -, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  obtain ⟨R, hK, hD, _, hAfl, _, hA4, hgen, hxiall, htin0, htinm, _⟩ :=
    feed_ring_aux_kin H m hm1 hmk
  have htin : T.pl.tIn m ≤ s := htinm.trans hs.1.le
  have hwin : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m ≤ T.pl.Agrad m s ∧
      |T.pl.Omega m s| ≤ 3.3 * T.pl.sigmaFlat m ∧
      ∀ i < m, T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat i := by
    rcases lt_or_ge s (T.pl.t k) with hsk | hsk
    · refine ⟨(feed_ring_aux_Apast H m hmk s ⟨hs.1.le, hsk.le⟩).1,
        (H.state.2.L m hm1 hmk).Omega_le s ⟨htin, hsk.le⟩ hs.1.le, fun i hi ↦ ?_⟩
      exact (feed_ring_aux_Apast H i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hsk.le⟩).2
    · have hsI : s ∈ Ico (T.pl.t k) t := ⟨hsk, hs.2⟩
      obtain ⟨-, -, hL, -, hAk, -⟩ := H.weak s hsI
      refine ⟨?_, (hL m hm1 hmk).1.Omega_le s ⟨htin, le_rfl⟩ hs.1.le, fun i hi ↦ ?_⟩
      · rcases Nat.lt_or_ge m k with hmk' | hmk'
        · have := (RInputsRing.prelim_aux_carried H s hsI m hmk').1.1
          rwa [le_div_iff₀ hAf] at this
        · have hmk2 : m = k := le_antisymm hmk hmk'
          subst hmk2
          have := (hAk s ⟨by rw [← ht m le_rfl]; exact hsk, le_rfl⟩).1
          rwa [le_div_iff₀ hAf] at this
      · have := (RInputsRing.prelim_aux_carried H s hsI i (by omega)).1.2
        rw [div_le_iff₀ (hSR.Aflat_pos i (by omega))] at this; linarith
  obtain ⟨hAlo, hΩ, hAi⟩ := hwin
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hApos : 0 < T.pl.Agrad m s := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hAlo
  have hne : T.pl.Theta m s ≠ 0 ∧ T.pl.xi m s ≠ 0 := by
    unfold Tower.TowerData.Agrad at hApos
    exact ⟨fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hApos; exact lt_irrefl _ hApos,
      fun h0 ↦ by rw [h0, norm_zero, mul_zero] at hApos; exact lt_irrefl _ hApos⟩
  refine ⟨hne.1, ?_⟩
  have hode := (reduced_exact_ring T m hm1 hκ hA4 t R hK hD.mu_cont
    (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (m - 1))
    (fun u hu ↦ (hxiall u hu).2.1) (fun u hu ↦
      (H.core u ⟨htin0.trans hu.1, hu.2⟩).2 m (by omega) hu.1)
    (hSR.node_ins m hm1 (by omega)) s ⟨lt_of_le_of_lt (hSR.ramp_end m hm1 hmk) hs.1, hs.2⟩).1
  refine ⟨_, hode, ?_⟩
  obtain ⟨hxiEq, -, hxiN⟩ := hxiall s ⟨htin, hs.2.le⟩
  obtain ⟨himu, εa, εb, hεa, -, hac, -⟩ :=
    dressed_site_coefficients T m t εring R hD hκ (by linarith [hAfl])
      (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m) s
      ⟨htin, hs.2.le⟩ hxiN
  have hjd : ∀ i < m, SiteJetBoundsRing T (T.epsJRing Cε) i s := fun i hi ↦
    H.jets i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hs.2.le⟩
  have hcs := (H.core s ⟨htin0.trans htin, hs.2.le⟩).1
  obtain ⟨hgL0, hoff0⟩ := feed_ring_aux_off0 H m hm1 hmk
  obtain ⟨E, hGE, hE⟩ := K0d_nbg_G T m t s htin hs.2.le hcs.fderiv hcs.differentiableAt
      (fun i hi ↦ (hjd i hi).diffθ)
    (T.gaugeL Cg m) (fun x hx ↦ (H.hess m hm1 hmk s ⟨htin, hs.2.le⟩ x hx).1)
  have hSΓ : T.gaugeL Cg m * ‖T.nodeRel m s‖ ≤
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) :=
    mul_le_mul_of_nonneg_left (H.nodeOff m hm1 hmk s ⟨htin, hs.2.le⟩) hgL0
  rw [hac, ← hxiEq, hGE]
  have hp : Layer.pCoef 1 (T.pl.xi m s) (T.pl.Glt m s + E) =
      -(inner ℝ (Layer.perp (T.pl.xi m s)) (T.pl.Glt m s)) / ‖T.pl.xi m s‖ ^ 2 +
        -(inner ℝ (Layer.perp (T.pl.xi m s)) E) / ‖T.pl.xi m s‖ ^ 2 := by
    unfold Layer.pCoef; simp [inner_add_right]; ring
  have hquot : Layer.pCoef 1 (T.pl.xi m s) (T.pl.Glt m s + E) * (1 + εa) *
      Real.exp ((T.nbg m t).imu s) * T.pl.Omega m s /
        T.pl.Theta m s
      = ((-(inner ℝ (Layer.perp (T.pl.xi m s)) (T.pl.Glt m s)) / ‖T.pl.xi m s‖ ^ 2 *
        T.pl.Omega m s / T.pl.Theta m s) +
          (-(inner ℝ (Layer.perp (T.pl.xi m s)) E) / ‖T.pl.xi m s‖ ^ 2 *
            T.pl.Omega m s / T.pl.Theta m s)) *
          ((1 + εa) * Real.exp ((T.nbg m t).imu s)) := by rw [hp]; ring
  rw [hquot, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hG0 : |(-(inner ℝ (Layer.perp (T.pl.xi m s)) E) / ‖T.pl.xi m s‖ ^ 2 *
      T.pl.Omega m s / T.pl.Theta m s)| ≤
      |T.pl.Omega m s| / T.pl.Agrad m s *
          (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)) := by
    have hin : |inner ℝ (Layer.perp (T.pl.xi m s)) E| ≤ ‖T.pl.xi m s‖ * ‖E‖ := by
      have h1 := abs_real_inner_le_norm (Layer.perp (T.pl.xi m s)) E
      rw [Tower.frame2D_facts_aux_norm_perp] at h1; exact h1
    have h := feed_ring_aux_offnum _ (T.pl.Omega m s) (T.pl.Theta m s) _ _ _ (norm_pos_iff.2 hne.2)
        hne.1 hin (hE.trans hSΓ)
    unfold Tower.TowerData.Agrad
    exact h
  have hjets : ∀ i < m, SiteJetBoundsRing T (T.epsJRing Cε) i s := fun i hi ↦
    H.jets i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hs.2.le⟩
  obtain ⟨hεnn, hεup⟩ := RInputsRing.epsJRing_nonneg_sum_le H H.eps0.2.1
  have heps : ∀ i < m, 0 ≤ T.epsJRing Cε i := fun i hi ↦ hεnn i (by omega)
  obtain ⟨hεu0, hεu1⟩ := hεup m (by omega)
  set Λ := Real.exp 0.123 * T.pl.Aflat (m - 1)
  have hmono : ∀ i < m, T.pl.Aflat i ≤ T.pl.Aflat (m - 1) := by
    intro i hi
    have h := hchain i (m - 1) (by omega) (by omega)
    have h1 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (m - 1 - i) := one_le_pow₀ (by norm_num)
    nlinarith [hSR.Aflat_pos i (by omega)]
  have hAΛ : ∀ i < m, T.pl.Agrad i s ≤ Λ := fun i hi ↦
    (hAi i hi).trans (mul_le_mul_of_nonneg_left (hmono i hi) (Real.exp_pos _).le)
  have hrate := K11_logTheta_rate_bound_ring T m (T.epsJRing Cε) s Λ hne.1 hne.2 hjets heps hAΛ
  have hεr := H.εring_le
  have h1ε : |1 + εa| ≤ 1 + εring := by
    have := abs_le.1 hεa; rw [abs_le]; constructor <;> linarith [hεr.1]
  have hex : Real.exp ((T.nbg m t).imu s) ≤ Real.exp (1e-7 : ℝ) :=
    Real.exp_le_exp.2 (abs_le.1 himu).2
  have hR0 : 0 ≤ |T.pl.Omega m s| / T.pl.Agrad m s *
      ((∑ i ∈ Finset.range m, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
        (Tower.unitVec (T.pl.xi i s))|) +
        1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * Λ) := by
    apply mul_nonneg (div_nonneg (abs_nonneg _) hApos.le)
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by unfold Tower.TowerData.Agrad; positivity) (abs_nonneg _)
    · positivity
  have hstep : |(-(inner ℝ (Layer.perp (T.pl.xi m s)) (T.pl.Glt m s)) / ‖T.pl.xi m s‖ ^ 2 *
      T.pl.Omega m s / T.pl.Theta m s) +
        (-(inner ℝ (Layer.perp (T.pl.xi m s)) E) / ‖T.pl.xi m s‖ ^ 2 *
          T.pl.Omega m s / T.pl.Theta m s)| *
      (|1 + εa| * Real.exp ((T.nbg m t).imu s)) ≤
        (1 + εring) * Real.exp 1e-7 * (|T.pl.Omega m s| / T.pl.Agrad m s *
        ((∑ i ∈ Finset.range m, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
          (Tower.unitVec (T.pl.xi i s))|) +
          1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * Λ) + |T.pl.Omega m s| / T.pl.Agrad m s *
            (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m))) := by
    have hd : |1 + εa| * Real.exp ((T.nbg m t).imu s) ≤ (1 + εring) * Real.exp 1e-7 :=
      mul_le_mul h1ε hex (Real.exp_pos _).le (by linarith [hεr.1])
    have h2 : |(-(inner ℝ (Layer.perp (T.pl.xi m s)) (T.pl.Glt m s)) / ‖T.pl.xi m s‖ ^ 2 *
        T.pl.Omega m s / T.pl.Theta m s)|
        ≤ |T.pl.Omega m s| / T.pl.Agrad m s *
          ((∑ i ∈ Finset.range m, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
            (Tower.unitVec (T.pl.xi i s))|) +
            1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * Λ) := by linarith
    have h3 := (abs_add_le _ _).trans (add_le_add h2 hG0)
    have hG00 : 0 ≤ |T.pl.Omega m s| / T.pl.Agrad m s *
        (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)) :=
      mul_nonneg (div_nonneg (abs_nonneg _) hApos.le) hoff0
    calc _ ≤ (|T.pl.Omega m s| / T.pl.Agrad m s *
          ((∑ i ∈ Finset.range m, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
            (Tower.unitVec (T.pl.xi i s))|) +
            1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * Λ) +
              |T.pl.Omega m s| / T.pl.Agrad m s *
              (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m))) *
            ((1 + εring) * Real.exp 1e-7) :=
          mul_le_mul h3 hd (by positivity) (add_nonneg hR0 hG00)
      _ = _ := by ring
  refine hstep.trans ?_
  have hsum : ∑ i ∈ Finset.range m,
      T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s)) (Tower.unitVec (T.pl.xi i s))| ≤
      Real.exp 0.123 * ((1 + 2e-10) * T.pl.Aflat (m - 1)) := by
    calc ∑ i ∈ Finset.range m,
          T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s)) (Tower.unitVec (T.pl.xi i s))|
        ≤ ∑ i ∈ Finset.range m, Real.exp 0.123 * T.pl.Aflat i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_range.1 hi
          have hA0 : 0 ≤ T.pl.Agrad i s := by unfold Tower.TowerData.Agrad; positivity
          calc T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s))
                (Tower.unitVec (T.pl.xi i s))| ≤
                T.pl.Agrad i s * 1 :=
                mul_le_mul_of_nonneg_left (TowerEstimates.TowerData.RInputs.feed_aux_det _ _) hA0
            _ ≤ Real.exp 0.123 * T.pl.Aflat i := by rw [mul_one]; exact hAi i hi'
      _ = Real.exp 0.123 * ∑ i ∈ Finset.range m, T.pl.Aflat i := by rw [Finset.mul_sum]
      _ ≤ Real.exp 0.123 * ((1 + 2e-10) * T.pl.Aflat (m - 1)) :=
          mul_le_mul_of_nonneg_left (feed_ring_aux_sumA H m hm1 hmk) (Real.exp_pos _).le
  have hS0 : 0 ≤ ∑ i ∈ Finset.range m,
      T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi m s)) (Tower.unitVec (T.pl.xi i s))| :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by unfold Tower.TowerData.Agrad; positivity) (abs_nonneg _)
  exact feed_ring_aux_ratenum _ _ _ _ _ _ _ _ _ hAf hAf1 hσ0 hAlo hΩ hS0 hsum hεu0
      (hεu1.trans (by norm_num)) H.εring_le
      (mul_nonneg (div_nonneg (abs_nonneg _) hApos.le) hoff0) _ hoff0 le_rfl

/-- `Θ_m` is continuous after landing. -/
private theorem feed_ring_aux_Theta_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ContinuousOn (T.pl.Theta m) (Icc (T.pl.t m) t) := by
  obtain ⟨R, hK, hD, hwf, _, _, _, _, _, _, htinm, _⟩ := feed_ring_aux_kin H m hm1 hmk
  exact (K3_reduced_continuity_ring T m hm1 t R hK hwf hD.mu_cont).2.2.2.1.mono
      (Icc_subset_Icc htinm le_rfl)

/-- With invertible amplitude propagators and `Θ_m ≠ 0` after landing, `Θ_m < 0` there. -/
private theorem feed_ring_aux_theta_sign {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hunit : ∀ m, 1 ≤ m → m ≤ k → IsUnit (T.pl.Rhat m (T.pl.t m) (T.pl.tIn m))) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hne : ∀ u ∈ Icc (T.pl.t m) t, T.pl.Theta m u ≠ 0) :
    ∀ u ∈ Icc (T.pl.t m) t, T.pl.Theta m u < 0 := by
  have hSR := H.state.1
  obtain ⟨R, hK, _, hwf, _, _, _, _, _, _, _, htm⟩ := feed_ring_aux_kin H m hm1 hmk
  intro u hu
  exact (K4_theta_sign_ring T m t (C m) (fun _ ↦ ⟨R, hK, hwf⟩) (fun _ ↦ H.H1own m hm1 hmk)
    (fun _ ↦ hSR.ramp_end m hm1 hmk) htm hne (fun _ ↦ hunit m hm1 hmk) u hu).1

/-- Under the Theorem R inputs the amplitude propagators of the landed layers are invertible at
landing. -/
private theorem feed_ring_aux_hunit {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, 1 ≤ m → m ≤ k → IsUnit (T.pl.Rhat m (T.pl.t m) (T.pl.tIn m)) := by
  intro m hm1 hmk
  obtain ⟨-, hle, htk, -⟩ := RInputsRing.prelim_aux_times H
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have h13 := H.run.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm1 (by omega)
  exact ((h13.2.2 (T.pl.t m) ⟨htin, htm⟩ (T.pl.t m) ⟨htin, htm⟩).2.2.1)

/-- After landing `|Θ_m|` stays within the factor `e^(±10⁻⁸)` of its landing value. -/
private theorem feed_ring_aux_layer {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∀ u ∈ Icc (T.pl.t m) t, T.pl.Theta m u ≠ 0 ∧
      Real.exp (-(1e-8 : ℝ)) * |T.pl.Theta m (T.pl.t m)| ≤ |T.pl.Theta m u| ∧
      |T.pl.Theta m u| ≤ Real.exp 1e-8 * |T.pl.Theta m (T.pl.t m)| := by
  have hSR := H.state.1
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  obtain ⟨-, hoff0⟩ := feed_ring_aux_off0 H m hm1 hmk
  have hK0 : 0 ≤ 3.75 * T.pl.sigmaFlat m * (T.pl.Aflat (m - 1) / T.pl.Aflat m) +
      1.000012 * (3.3 * T.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat m) *
        (T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m))) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (div_nonneg hAf1.le hAf.le))
      (mul_nonneg (by norm_num)
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_pos (Real.exp_pos _) hAf).le) hoff0))
  exact feed_ring_aux_logincr (T.pl.Theta m) (T.pl.t m) t _ 1e-8 hK0
      (feed_ring_aux_total H m hm1 hmk)
    (feed_ring_aux_Theta_cont H m hm1 hmk) (hSR.Theta_ne m hmk) (feed_ring_aux_rate H m hm1 hmk)

/-- The feed bound of Theorem R: for every layer `m ≤ k`, `Θ_m < 0` after landing and
`|Θ_m|/|Θ_m(t_m)|` stays within `exp(±(10⁻⁸(1 + 1.1·10⁻⁵) + N_m⁻¹ P_m))`. -/
theorem RInputsRing.feed {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, T.pl.Theta m u < 0 ∧
      Real.exp (-(1e-8 * (1 + 1.1e-5) +
        (if m = 0 then 0 else T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m))) ≤
        |T.pl.Theta m u| / |T.pl.Theta m (T.pl.t m)| ∧
      |T.pl.Theta m u| / |T.pl.Theta m (T.pl.t m)| ≤
        Real.exp (1e-8 * (1 + 1.1e-5) +
          (if m = 0 then 0 else T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) := by
  have hunit := feed_ring_aux_hunit H
  intro m hm u hu
  have hSR := H.state.1
  obtain ⟨-, -, hslot0⟩ := RInputsRing.N_pos_gauge_nonneg H m hm
  have hslot : 0 ≤ (if m = 0 then 0 else T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m) := by positivity
  have hB0 :
      Real.exp (-(1e-8 * (1 + 1.1e-5) +
        (if m = 0 then 0 else T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m))) ≤
      Real.exp (-(1e-8 : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hB1 : Real.exp (1e-8 : ℝ) ≤
      Real.exp (1e-8 * (1 + 1.1e-5) +
        (if m = 0 then 0 else T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) :=
    Real.exp_le_exp.2 (by nlinarith)
  rcases Nat.eq_zero_or_pos m with h0 | hm1
  · subst h0
    obtain ⟨-, hΘu, -, -⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u
    obtain ⟨-, hΘ0, -, -⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl (T.pl.t 0)
    have hneg : T.pl.Theta 0 u < 0 := by
      rw [hΘu]; exact neg_neg_of_pos (div_pos (by linarith [T.pl.base.A0_ge]) T.pl.base.N0_pos)
    have hr : |T.pl.Theta 0 u| / |T.pl.Theta 0 (T.pl.t 0)| = 1 := by grind
    refine ⟨hneg, ?_, ?_⟩
    · rw [hr]; exact hB0.trans (Real.exp_le_one_iff.2 (by norm_num))
    · rw [hr]; exact (Real.one_le_exp (by norm_num)).trans hB1
  · have hlay := feed_ring_aux_layer H m hm1 hm
    obtain ⟨_, hlo, hhi⟩ := hlay u hu
    have hΘ0 := hSR.Theta_ne m hm
    have hpos := abs_pos.2 hΘ0
    have hsign := feed_ring_aux_theta_sign H hunit m hm1 hm (fun u' hu' ↦ (hlay u' hu').1) u hu
    refine ⟨hsign, ?_, ?_⟩
    · rw [le_div_iff₀ hpos]; linarith [mul_le_mul_of_nonneg_right hB0 hpos.le]
    · rw [div_le_iff₀ hpos]; linarith [mul_le_mul_of_nonneg_right hB1 hpos.le]

end Tower
end EulerBlowup.Ring
