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

public import EulerBlowup.TowerEstimates.Inputs.Construction

/-!
# The lever window, the durations and the fan

From the inputs `RInputsRing` of the ring Theorem R, before the manoeuvre the gradient of layer `k`
stays within `e^(±0.0066)` of `A_flat` and the manoeuvre amplitude is pinned
(`RInputsRing.leverWindow`). The time since `t_{m-1}` is at most `e^(0.0022) ∑ ς_j`
(`RInputsRing.durations`), and the older layers keep their fan shape during the stage
(`RInputsRing.fan`). The construction of the inputs and the preliminary bounds are in
`EulerBlowup.TowerEstimates.Inputs.Construction`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- The ring jet tolerances are nonnegative with cumulative sum at most `2·10⁻⁸`. -/
private theorem RInputsRing.leverWindow_aux_epsR {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (Cε : ℝ → ℝ) (ψ : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (habs : Tower.Abs10UpTo (k + 1) (T.pl.epsJ Cε) ψ)
    (hN1 : 1 < T.pl.N 1) :
    (∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i) ∧ 0 ≤ TowerEstimates.epsUpTo (T.epsJRing Cε) k ∧
    TowerEstimates.epsUpTo (T.epsJRing Cε) k ≤ 2e-8 := by
  have hsucc : ∀ i, 1 ≤ i → T.epsJRing Cε i = T.pl.epsJ Cε i := by
    intro i hi
    have hi0 : i ≠ 0 := by omega
    simp only [TowerData.epsJRing, Tower.TowerData.epsJ, hi0, ite_false, TowerData.gaugeL,
        Tower.TowerData.gaugeJ,
      Layer.LayerParams.gauge, Tower.TowerData.N]
  have hN1' : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
  have hlog : 0 ≤ Real.log (T.pl.P 1).N := by rw [← hN1']; exact (Real.log_pos hN1).le
  have hg0 : 0 ≤ T.gaugeL Cε 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_nonneg hlog _
  have hβ := (T.pl.P 1).β_le
  have hβ0 := (T.pl.P 1).β_pos
  have h0le : T.epsJRing Cε 0 ≤ T.pl.epsJ Cε 1 := by
    have h1 : T.pl.epsJ Cε 1 = T.pl.N 1 ^ (-(3 * (T.pl.P 1).β / 2)) * T.gaugeL Cε 1 := by rfl
    have h0 : T.epsJRing Cε 0 = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.gaugeL Cε 1 := by rfl
    rw [h0, h1]
    apply mul_le_mul_of_nonneg_right _ hg0
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  obtain ⟨_, hnn, hsum⟩ := habs
  have hnn' : ∀ i, i ≤ k → 0 ≤ T.pl.epsJ Cε i := fun i hi ↦ (hnn i (by omega)).1
  have hR0 : 0 ≤ T.epsJRing Cε 0 := by
    have : T.epsJRing Cε 0 = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.gaugeL Cε 1 := by rfl
    rw [this]; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) hg0
  have hnnR : ∀ i, i ≤ k → 0 ≤ T.epsJRing Cε i := by grind
  refine ⟨hnnR, ?_, ?_⟩
  · unfold TowerEstimates.epsUpTo
    exact Finset.sum_nonneg fun i hi ↦ div_nonneg (hnnR i (Finset.mem_range.1 hi).le) (by norm_num)
  · have hsplit : ∑ i ∈ Finset.range k, T.epsJRing Cε i =
        T.epsJRing Cε 0 + ∑ i ∈ Finset.Ico 1 k, T.epsJRing Cε i := by
      rw [Finset.range_eq_Ico, ← Finset.sum_eq_sum_Ico_succ_bot hk]
    have hIco : ∑ i ∈ Finset.Ico 1 k, T.epsJRing Cε i = ∑ i ∈ Finset.Ico 1 k, T.pl.epsJ Cε i :=
      Finset.sum_congr rfl fun i hi ↦ hsucc i (Finset.mem_Ico.1 hi).1
    have hIco' : ∑ i ∈ Finset.Ico 1 k, T.pl.epsJ Cε i ≤ ∑ i ∈ Finset.range (k + 1),
        T.pl.epsJ Cε i :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by grind)
        fun i hi _ ↦ hnn' i (by have := Finset.mem_range.1 hi; omega)
    have hone : T.pl.epsJ Cε 1 ≤ ∑ i ∈ Finset.range (k + 1), T.pl.epsJ Cε i :=
      Finset.single_le_sum (fun i hi ↦ hnn' i (by have := Finset.mem_range.1 hi; omega))
        (Finset.mem_range.2 (by omega))
    unfold TowerEstimates.epsUpTo
    rw [← Finset.sum_div, hsplit, hIco]
    have : (T.epsJRing Cε 0 + ∑ i ∈ Finset.Ico 1 k, T.pl.epsJ Cε i) ≤
        2 * ∑ i ∈ Finset.range (k + 1), T.pl.epsJ Cε i := by linarith
    calc (T.epsJRing Cε 0 + ∑ i ∈ Finset.Ico 1 k, T.pl.epsJ Cε i) / 1.84
        ≤ (2 * ∑ i ∈ Finset.range (k + 1), T.pl.epsJ Cε i) / 1.84 :=
          div_le_div_of_nonneg_right this (by norm_num)
      _ = 2 * ((∑ i ∈ Finset.range (k + 1), T.pl.epsJ Cε i) / 1.84) := by ring
      _ ≤ 2e-8 := by linarith

/-- From the explicit conditions, `N ≥ 1` and the node offset scale `P N^(-2+2β) P ≤ 2.2·10⁻⁶`. -/
private theorem RInputsRing.leverWindow_aux_absNode (β P N : ℝ) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80) (hN : 0 < N)
    (hP : 1 ≤ N → 0 ≤ P) (h5 : N ^ (-2 + 2 * β) * P ≤ N ^ (-2 + 9 * β / 4))
    (h8 : 2 * N ^ (-β) ≤ 0.026) :
    1 ≤ N ∧ P * (N ^ (-2 + 2 * β) * P) ≤ 2.2e-6 := by
  have hN1 : 1 ≤ N := by
    by_contra hlt
    push Not at hlt
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hN hlt.le (by linarith : -β ≤ 0)
    linarith
  have hP0 := hP hN1
  have e1 : N ^ (-2 + 2 * β) * N ^ (β / 4) = N ^ (-2 + 9 * β / 4) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have hpow0 : 0 < N ^ (-2 + 2 * β) := Real.rpow_pos_of_pos hN _
  have hPle : P ≤ N ^ (β / 4) := by nlinarith
  have r1 : N ^ (-2 + 9 * β / 4) * N ^ (β / 4) = N ^ (-2 + 5 * β / 2) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have r2 : N ^ (-β) * N ^ (-β) * N ^ (-β) * N ^ (-2 + 11 * β / 2) = N ^ (-2 + 5 * β / 2) := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN]; congr 1; ring
  have hlast : N ^ (-2 + 11 * β / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hx : N ^ (-β) ≤ 0.013 := by linarith
  have hx0 : 0 ≤ N ^ (-β) := Real.rpow_nonneg hN.le _
  have hl0 : 0 ≤ N ^ (-2 + 11 * β / 2) := Real.rpow_nonneg hN.le _
  refine ⟨hN1, ?_⟩
  calc P * (N ^ (-2 + 2 * β) * P) = (N ^ (-2 + 2 * β) * P) * P := by ring
    _ ≤ N ^ (-2 + 9 * β / 4) * N ^ (β / 4) := mul_le_mul h5 hPle hP0 (Real.rpow_nonneg hN.le _)
    _ = N ^ (-β) * N ^ (-β) * N ^ (-β) * N ^ (-2 + 11 * β / 2) := by rw [r1, r2]
    _ ≤ 0.013 * 0.013 * 0.013 * 1 := by
        have h2 : N ^ (-β) * N ^ (-β) ≤ 0.013 * 0.013 := mul_le_mul hx hx hx0 (by norm_num)
        have h3 : N ^ (-β) * N ^ (-β) * N ^ (-β) ≤ 0.013 * 0.013 * 0.013 :=
          mul_le_mul h2 hx hx0 (by norm_num)
        exact mul_le_mul h3 hlast hl0 (by norm_num)
    _ ≤ 2.2e-6 := by norm_num

/-- Rate of `Θ_k` in the lever window: it has a one-sided derivative `θ'` whose ratio to `Θ_k` is at
most `(1 + 10⁻⁵) e^(10⁻⁷)` times the cross term of `K11_logTheta_rate_bound_ring` plus the offset
term. -/
private theorem RInputsRing.leverWindow_aux_kinTheta {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (SΓ : ℝ)
    (hC2 : ∀ s ∈ Icc (T.pl.t k) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel k s),
      DifferentiableAt ℝ (T.GamFlat k s) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat k s)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat k s)) x‖ ≤ SΓ)
    (hoffG : ∀ s ∈ Icc (T.pl.t k) t, SΓ * ‖T.nodeRel k s‖ ≤ T.pl.Aflat (k - 1)) :
    ContinuousOn (T.pl.Agrad k) (Icc (T.pl.tIn k) t) ∧
    (∀ s ∈ Icc (T.pl.tIn k) t, T.pl.xiN k s ≠ 0) ∧
    ∀ s, T.pl.t k < s → s < t →
      ∃ θ' : ℝ, HasDerivWithinAt (T.pl.Theta k) θ' (Icc (T.pl.tIn k) t) s ∧
        ∀ (eps : ℕ → ℝ) (Λ : ℝ), (∀ i < k, SiteJetBoundsRing T eps i s) → (∀ i < k, 0 ≤ eps i) →
          (∀ i < k, T.pl.Agrad i s ≤ Λ) → T.pl.Theta k s ≠ 0 → T.pl.xi k s ≠ 0 →
          |θ' / T.pl.Theta k s| ≤ (1 + 1e-5) * Real.exp 1e-7 * (|T.pl.Omega k s| / T.pl.Agrad k s *
            ((∑ i ∈ Finset.range k, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
              (Tower.unitVec (T.pl.xi i s))|) +
              1.84 * TowerEstimates.epsUpTo eps k * Λ) + T.pl.Aflat (k - 1) * (|T.pl.Omega k s| /
                T.pl.Agrad k s)) := by
  have hR : T.StateRed Cg k := H.state.1
  have hk : 1 ≤ k := H.hk
  have htk : T.pl.t k ≤ t := H.cls.elapsed.1
  have hκ : 0 < κc := hR.toStateCore.kappa_pos
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htIn : T.pl.tIn k ≤ T.pl.t k := htmono (k - 1) k (by omega) le_rfl
  have htIn0 : 0 ≤ T.pl.tIn k := by
    have h := htmono 0 (k - 1) (by omega) (by omega); rw [hR.t_zero] at h; exact h
  obtain ⟨hwf, hAf1⟩ := H.wfAt k hk le_rfl
  obtain ⟨R, hK, hdress, hcad, hcbd⟩ := H.kin t ⟨htk, le_rfl⟩ k hk le_rfl
  have hcoreAt : ∀ u ∈ Icc (T.pl.tIn k) t, HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u) :=
    fun u hu ↦ (H.core u ⟨htIn0.trans hu.1, hu.2⟩).1
  have hcoreN : ∀ u ∈ Icc (T.pl.tIn k) t, HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.node k u) :=
    fun u hu ↦ (H.core u ⟨htIn0.trans hu.1, hu.2⟩).2 k (by omega) hu.1
  have hdiffθ : ∀ u ∈ Icc (T.pl.tIn k) t, ∀ i < k, DifferentiableAt ℝ (T.pl.θL i u) 0 :=
    fun u hu i hi ↦
    (H.jets i hi.le u ⟨(htmono i (k - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).diffθ
  have htInt : T.pl.tIn k ∈ Icc (T.pl.tIn k) t := ⟨le_rfl, htIn.trans htk⟩
  obtain ⟨hA4eq, -, -⟩ := K0e_nbg_Aflat T k t (htIn.trans htk) (hcoreAt _ htInt).fderiv
    (hcoreAt _ htInt).differentiableAt (hdiffθ _ htInt) (hR.node_ins k hk (by omega))
  have hA4 : 0 < T.pl.Aflat4 k := by rw [← hA4eq]; linarith
  have hAnbg : 0 < (T.nbg k t).Aflat := by linarith
  obtain ⟨-, -, hAc, -, -, -⟩ := K3_reduced_continuity_ring T k hk t R hK hwf hdress.mu_cont
  obtain ⟨-, -, hξN⟩ := K1_xiN_transport_ring T k t R hK hwf
  have hNk := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hxi : ∀ u ∈ Icc (T.pl.tIn k) t, T.pl.xi k u ≠ 0 := fun u hu ↦ by
    simp only [Tower.TowerData.xi]; exact smul_ne_zero hNk.ne' (hξN u hu)
  refine ⟨hAc, hξN, fun s hs1 hs2 ↦ ?_⟩
  have hsJ : s ∈ Icc (T.pl.tIn k) t := ⟨htIn.trans hs1.le, hs2.le⟩
  obtain ⟨-, -, _, _⟩ := K2_amp_ode_ring T k hk t R hK hwf ⟨hcad, hcbd⟩
  have hramp := hR.ramp_end k hk le_rfl
  obtain ⟨hΘ', -⟩ := reduced_exact_ring T k hk hκ hA4 t R hK hdress.mu_cont
    (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (k - 1)) hxi hcoreN
      (hR.node_ins k hk (by omega)) s
      ⟨lt_of_le_of_lt hramp hs1, hs2⟩
  refine ⟨_, hΘ'.hasDerivWithinAt, fun eps Λ hjets heps hA hΘ0 hxi0 ↦ ?_⟩
  have hxiNs : R.xiN s ≠ 0 := by rw [← hK.xiN_eq s hsJ]; exact hξN s hsJ
  obtain ⟨hI, εa, εb, hεa, -, hac, -⟩ :=
    dressed_site_coefficients T k t εring R hdress hκ hAnbg hNk s hsJ hxiNs
  obtain ⟨E, hE, hEn⟩ := K0d_nbg_G T k t s hsJ.1 hs2.le (hcoreAt s hsJ).fderiv
      (hcoreAt s hsJ).differentiableAt
    (hdiffθ s hsJ) SΓ (hC2 s ⟨hs1.le, hs2.le⟩)
  have hxiR : R.xi (T.pl.N k) s = T.pl.xi k s := (K0b_xi_eq T k t R hK s hsJ).symm
  have hεr := H.εring_le
  have hF0 : 0 ≤ (1 + εa) * Real.exp ((T.nbg k t).imu s) :=
    mul_nonneg (by linarith [(abs_le.1 hεa).1]) (Real.exp_pos _).le
  have hF1 : (1 + εa) * Real.exp ((T.nbg k t).imu s) ≤ (1 + 1e-5) * Real.exp 1e-7 :=
    mul_le_mul (by linarith [(abs_le.1 hεa).2]) (Real.exp_le_exp.2 (abs_le.1 hI).2)
      (Real.exp_pos _).le (by norm_num)
  have hp : Layer.pCoef 1 (R.xi (T.pl.N k) s) ((T.nbg k t).G s) =
      -(inner ℝ (Layer.perp (T.pl.xi k s)) (T.pl.Glt k s)) / ‖T.pl.xi k s‖ ^ 2 +
        -(inner ℝ (Layer.perp (T.pl.xi k s)) E) / ‖T.pl.xi k s‖ ^ 2 := by
    rw [hxiR, hE]; unfold Layer.pCoef; simp only [Nat.cast_one, one_smul, inner_add_right]; ring
  have hθeq : (T.nbg k t).sigma κc * R.ac s / (T.nbg k t).nu κc (T.pl.N k) * T.pl.Omega k s /
      T.pl.Theta k s =
      ((-(inner ℝ (Layer.perp (T.pl.xi k s)) (T.pl.Glt k s)) / ‖T.pl.xi k s‖ ^ 2 * T.pl.Omega k s) /
        T.pl.Theta k s) *
          ((1 + εa) * Real.exp ((T.nbg k t).imu s)) +
        ((-(inner ℝ (Layer.perp (T.pl.xi k s)) E) / ‖T.pl.xi k s‖ ^ 2 * T.pl.Omega k s) /
          T.pl.Theta k s) *
          ((1 + εa) * Real.exp ((T.nbg k t).imu s)) := by grind
  have hK11 := K11_logTheta_rate_bound_ring T k eps s Λ hΘ0 hxi0 hjets heps hA
  have hξpos : 0 < ‖T.pl.xi k s‖ := norm_pos_iff.2 hxi0
  have hin : |inner ℝ (Layer.perp (T.pl.xi k s)) E| ≤ ‖T.pl.xi k s‖ * T.pl.Aflat (k - 1) := by
    calc |inner ℝ (Layer.perp (T.pl.xi k s)) E| ≤
          ‖Layer.perp (T.pl.xi k s)‖ * ‖E‖ := abs_real_inner_le_norm _ _
      _ = ‖T.pl.xi k s‖ * ‖E‖ := by rw [Tower.frame2D_facts_aux_norm_perp]
      _ ≤ ‖T.pl.xi k s‖ * T.pl.Aflat (k - 1) :=
          mul_le_mul_of_nonneg_left (hEn.trans (hoffG s ⟨hs1.le, hs2.le⟩)) (norm_nonneg _)
  have hAgr : T.pl.Agrad k s = |T.pl.Theta k s| * ‖T.pl.xi k s‖ := rfl
  have hoff : |(-(inner ℝ (Layer.perp (T.pl.xi k s)) E) / ‖T.pl.xi k s‖ ^ 2 * T.pl.Omega k s) /
      T.pl.Theta k s| ≤
      T.pl.Aflat (k - 1) * (|T.pl.Omega k s| / T.pl.Agrad k s) := by
    have key : |(-(inner ℝ (Layer.perp (T.pl.xi k s)) E) / ‖T.pl.xi k s‖ ^ 2 * T.pl.Omega k s) /
        T.pl.Theta k s| =
        |inner ℝ (Layer.perp (T.pl.xi k s)) E| *
            (|T.pl.Omega k s| / (‖T.pl.xi k s‖ ^ 2 * |T.pl.Theta k s|)) := by
      rw [abs_div, abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hξpos 2)]
      field_simp
    have key2 : T.pl.Aflat (k - 1) * (|T.pl.Omega k s| / T.pl.Agrad k s) =
        (‖T.pl.xi k s‖ * T.pl.Aflat (k - 1)) *
          (|T.pl.Omega k s| / (‖T.pl.xi k s‖ ^ 2 * |T.pl.Theta k s|)) := by
      rw [hAgr]; field_simp
    rw [key, key2]
    exact mul_le_mul_of_nonneg_right hin (by positivity)
  have hΛ0 : 0 ≤ Λ := (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hA 0 (by omega))
  have hE0 : 0 ≤ TowerEstimates.epsUpTo eps k := by
    unfold TowerEstimates.epsUpTo
    exact Finset.sum_nonneg fun i hi ↦ div_nonneg (heps i (Finset.mem_range.1 hi)) (by norm_num)
  have hrhs0 : 0 ≤ |T.pl.Omega k s| / T.pl.Agrad k s *
      ((∑ i ∈ Finset.range k, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
        (Tower.unitVec (T.pl.xi i s))|) +
        1.84 * TowerEstimates.epsUpTo eps k * Λ) := by
    refine mul_nonneg (div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
        (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    · positivity
  have hoff0 : 0 ≤ T.pl.Aflat (k - 1) * (|T.pl.Omega k s| / T.pl.Agrad k s) :=
    mul_nonneg (hR.Aflat_pos _ (by omega)).le
      (div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  rw [hθeq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul _ ((1 + εa) * Real.exp ((T.nbg k t).imu s)),
      abs_mul _ ((1 + εa) * Real.exp ((T.nbg k t).imu s)),
    abs_of_nonneg hF0]
  calc |(-(inner ℝ (Layer.perp (T.pl.xi k s)) (T.pl.Glt k s)) /
        ‖T.pl.xi k s‖ ^ 2 * T.pl.Omega k s) /
        T.pl.Theta k s| *
          ((1 + εa) * Real.exp ((T.nbg k t).imu s)) +
        |(-(inner ℝ (Layer.perp (T.pl.xi k s)) E) / ‖T.pl.xi k s‖ ^ 2 * T.pl.Omega k s) /
            T.pl.Theta k s| *
          ((1 + εa) * Real.exp ((T.nbg k t).imu s))
      ≤ (|T.pl.Omega k s| / T.pl.Agrad k s *
            ((∑ i ∈ Finset.range k, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
              (Tower.unitVec (T.pl.xi i s))|) +
              1.84 * TowerEstimates.epsUpTo eps k * Λ)) * ((1 + 1e-5) * Real.exp 1e-7) +
        (T.pl.Aflat (k - 1) * (|T.pl.Omega k s| / T.pl.Agrad k s)) * ((1 + 1e-5) * Real.exp 1e-7) :=
        add_le_add (mul_le_mul hK11 hF1 hF0 hrhs0) (mul_le_mul hoff hF1 hF0 hoff0)
    _ = (1 + 1e-5) * Real.exp 1e-7 * (|T.pl.Omega k s| / T.pl.Agrad k s *
            ((∑ i ∈ Finset.range k, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
              (Tower.unitVec (T.pl.xi i s))|) +
              1.84 * TowerEstimates.epsUpTo eps k * Λ) + T.pl.Aflat (k - 1) * (|T.pl.Omega k s| /
                T.pl.Agrad k s)) := by ring

/-- Rate of `log A_grad` of layer `k` in the lever window, between `θ'/Θ` minus small errors and
`θ'/Θ` plus `(1 + 2·10⁻⁷) ∑ Ω_i sin(φ_i - φ_k)` plus small errors. -/
private theorem RInputsRing.leverWindow_aux_kinRate {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ s, T.pl.t k < s → s < t →
    ∀ θ' : ℝ, HasDerivWithinAt (T.pl.Theta k) θ' (Icc (T.pl.tIn k) t) s →
      ∀ (eps : ℕ → ℝ), (∀ i < k, SiteJetBoundsRing T eps i s) → (∀ i < k, 0 ≤ eps i) →
        (∀ i < k, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (k - 1)) → T.pl.Theta k s ≠ 0 →
        T.pl.xiN k s ≠ 0 →
        T.pl.phiAng k s ∈ Ioo 0 Real.pi →
        (∀ i < k, T.pl.xiN i s ≠ 0 ∧ T.pl.phiAng i s ∈ Ioo 0 Real.pi ∧
          T.pl.phiAng k s ≤ T.pl.phiAng i s ∧ T.pl.phiAng i s - T.pl.phiAng k s ≤ Real.pi / 2) →
        (∀ i < k, 0 ≤ T.pl.Omega i s) →
        ∃ r, HasDerivWithinAt (fun s ↦ Real.log (T.pl.Agrad k s)) r (Icc (T.pl.tIn k) t) s ∧
          θ' / T.pl.Theta k s - 1.84 * TowerEstimates.epsUpTo eps k * T.pl.sigmaFlat (k - 1) -
            (3.5e-9 + 1e-7 * T.pl.sigmaFlat (k - 1)) ≤ r ∧
          r ≤ θ' / T.pl.Theta k s +
            (1 + 2e-7) * (∑ i ∈ Finset.range k,
              T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s)) +
            1.84 * TowerEstimates.epsUpTo eps k * T.pl.sigmaFlat (k - 1) +
              (3.5e-9 + 1e-7 * T.pl.sigmaFlat (k - 1)) := by
  intro s hs1 hs2 θ' hΘd eps hjets heps hσ hΘ0 hξN0 hφ hang hΩ
  have hR : T.StateRed Cg k := H.state.1
  have hk : 1 ≤ k := H.hk
  have htk : T.pl.t k ≤ t := H.cls.elapsed.1
  have hκ : 0 < κc := hR.toStateCore.kappa_pos
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htIn : T.pl.tIn k ≤ T.pl.t k := htmono (k - 1) k (by omega) le_rfl
  have htIn0 : 0 ≤ T.pl.tIn k := by
    have h := htmono 0 (k - 1) (by omega) (by omega); rw [hR.t_zero] at h; exact h
  obtain ⟨hwf, -⟩ := H.wfAt k hk le_rfl
  obtain ⟨R, hK, -, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ k hk le_rfl
  have hsJ : s ∈ Icc (T.pl.tIn k) t := ⟨htIn.trans hs1.le, hs2.le⟩
  have hξ := (K1_xiN_transport_ring T k t R hK hwf).1 s hsJ
  obtain ⟨E, hE, hEn⟩ :=
    K0f'_nbg_D_eq_Dlt T k s s hsJ.1 le_rfl (H.steerJet s ⟨htIn0.trans hsJ.1, hs2.le⟩)
    (fun i hi ↦ (hjets i hi).diffu) (T.gaugeL Cg k) (fun x hx ↦ (H.hess k hk le_rfl s hsJ x hx).2)
  have hB : ‖(T.nbg k s).D s - T.pl.Dlt k s‖ ≤ T.gaugeL Cg k * ‖T.nodeRel k s‖ := by cas
  have hNk' := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hc : ∀ i < k, 0 < T.conjFactor i s :=
    fun i hi ↦ lt_of_lt_of_le (Real.exp_pos _) (hjets i hi).conj.1
  obtain ⟨r, hr, hlo, hhi⟩ :=
    KC10_logAgrad_rate_bounds_hat T k eps (fun i ↦ T.conjFactor i s) ((T.nbg k s).D s)
    hξ hB hΘd hΘ0 hNk' hξN0 hjets heps hc (fun i hi ↦ (hjets i hi).vel) hσ hφ hang hΩ
  have he7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
  have hsumc : ∑ i ∈ Finset.range k,
      T.conjFactor i s * T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s) ≤
      (1 + 2e-7) * ∑ i ∈ Finset.range k,
        T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨-, -, hφ1, hφ2⟩ := hang i hi'
      have h0 : 0 ≤ T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s) :=
        mul_nonneg (hΩ i hi') (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos]))
      calc T.conjFactor i s * T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s)
          = T.conjFactor i s * (T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s)) := by
            ring
        _ ≤ (1 + 2e-7) * (T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s)) :=
            mul_le_mul_of_nonneg_right ((hjets i hi').conj.2.trans he7) h0
  have hk0 : k ≠ 0 := by omega
  have hNk : T.pl.N k = (T.pl.P k).N := by simp [Tower.TowerData.N, hk0]
  have hPg : T.gaugeL Cg k = Tower.gaugeP (Cg (T.pl.P k).β) (T.pl.N k) := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge Tower.gaugeP; rw [hNk]
  have hthr := H.thr k hk le_rfl
  obtain ⟨hN1, hPN⟩ := RInputsRing.leverWindow_aux_absNode (T.pl.P k).β (T.gaugeL Cg k) (T.pl.N k)
      (T.pl.P k).β_pos
    (T.pl.P k).β_le hNk' (fun h1 ↦ by
      rw [hPg]; unfold Tower.gaugeP; exact Real.rpow_nonneg (Real.log_nonneg h1) _)
    (by rw [hPg]; exact hthr.abs5R_drift.1) hthr.abs8
  have hP0 : 0 ≤ T.gaugeL Cg k := by
    rw [hPg]; unfold Tower.gaugeP; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hδ : T.gaugeL Cg k * ‖T.nodeRel k s‖ ≤ 2.2e-6 :=
    (mul_le_mul_of_nonneg_left (H.nodeOff k hk le_rfl s hsJ) hP0).trans hPN
  obtain ⟨-, -, -, -, -, hσ316⟩ := RInputsRing.leverWindow_aux_chain T Cg k hk hR
  exact ⟨r, hr, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
-- 394607 heartbeats: 25 `norm_num`, 24 `omega`, 17 `linarith`; 304-line proof, 17-line statement
/-- Main lever window bound: before the manoeuvre the gradient of layer `k` stays within
`e^(±0.0066)` of `A_flat`, and the manoeuvre amplitude lies in `[e^(-10⁻⁶) 𝔄_k, e^(0.0066) 𝔄_k]`. -/
private theorem RInputsRing.leverWindow_aux_main {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (SΓ : ℝ)
    (hC2 : ∀ s ∈ Icc (T.pl.t k) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel k s),
      DifferentiableAt ℝ (T.GamFlat k s) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat k s)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat k s)) x‖ ≤ SΓ)
    (hoffG : ∀ s ∈ Icc (T.pl.t k) t, SΓ * ‖T.nodeRel k s‖ ≤ T.pl.Aflat (k - 1)) :
    (∀ u ∈ Icc (T.pl.t k) (min t (T.pl.manStart (k + 1))),
      Real.exp (-0.0066) ≤ T.pl.Agrad k u / T.pl.Aflat k ∧ T.pl.Agrad k u / T.pl.Aflat k ≤
        Real.exp 0.0066) ∧
    (T.pl.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤ T.pl.frakAman k ∧
      T.pl.frakAman k ≤ Real.exp 0.0066 * T.pl.frakA k) := by
  have hR : T.StateRed Cg k := H.state.1
  have hk : 1 ≤ k := H.hk
  have hagreeR := H.run.1
  have htk₀ : T₀.pl.t k ≤ t := H.run.2.2.2.1
  have hman₀ : T₀.pl.t k < T.pl.manStart (k + 1) := H.run.2.2.2.2.1
  have hagree := hagreeR.pl
  have httk : T.pl.t k = T₀.pl.t k := (hagree.times k le_rfl).1
  have htk : T.pl.t k ≤ t := by rw [httk]; exact htk₀
  have hman : T.pl.t k < T.pl.manStart (k + 1) := by rw [httk]; exact hman₀
  have hκ : 0 < κc := RInputsRing.prelim_aux_kpos H
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htIn : T.pl.tIn k ≤ T.pl.t k := htmono (k - 1) k (by omega) le_rfl
  obtain ⟨hAc, -, hkinΘ⟩ := RInputsRing.leverWindow_aux_kinTheta H SΓ hC2 hoffG
  have hkinR := RInputsRing.leverWindow_aux_kinRate H
  obtain ⟨hψ, -, -, -, hpre⟩ := RInputsRing.prelim H
  have hρ := (schedule_sizes_ring pde T Cg k H.state).2.2.2.2.2.2.2.2.2.1
  obtain ⟨hAsum, hAle, hσstep, hσpos, hσsq, hσ1⟩ :=
    RInputsRing.leverWindow_aux_chain T Cg k hk hR
  obtain ⟨-, hσmono, hσsum⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hR.toStateCore
  have hApos := hR.Aflat_pos
  have hN1 : 1 < T.pl.N 1 := by
    have hr := H.r0_small.1
    have hr0 : 0 < g.r₀⁻¹ := inv_pos.2 g.r₀_pos
    by_contra hle
    push Not at hle
    have := Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1).le hle
    linarith
  obtain ⟨hepsR0, hεk0, hεk⟩ := RInputsRing.leverWindow_aux_epsR T Cε _ k hk H.abs hN1
  set σ := T.pl.sigmaFlat (k - 1) with hσdef
  have hψk := hψ k hk le_rfl
  set HI := σ * (0.826 * T.pl.psi0 k + 1e-6) with hHI
  set LO := σ * 7e-7 with hLO
  have hrate : ∀ s, T.pl.t k < s → s < t → s ≤ T.pl.manStart (k + 1) →
      ∃ r, HasDerivAt (fun s ↦ Real.log (T.pl.Agrad k s)) r s ∧ -LO ≤ r ∧ r ≤ HI := by
    intro s hs1 hs2 hs3
    have hsI : s ∈ Ico (T.pl.t k) t := ⟨hs1.le, hs2⟩
    have hws := H.weak s hsI
    obtain ⟨hnz, hτ0, hfan⟩ := hpre s hsI
    have hτk : T.pl.tauTilt k s = 0 := hτ0 hs3
    obtain ⟨hang, hτ⟩ := hfan (by rw [hτk, abs_zero]; exact mul_nonneg (by norm_num) hψk.1.le)
    have hWc : ∀ i, i + 1 ≤ k → T.pl.WindowsBcore i (T.pl.tIn i) s := by
      intro i hi
      by_cases h2 : i + 2 ≤ k
      · exact (hws.1 i h2).toWindowsBcore
      · exact hws.2.1 i (by omega)
    have htis : ∀ i, i ≤ k → T.pl.t i ≤ s := fun i hi ↦ (htmono i k hi le_rfl).trans hs1.le
    have htIns : ∀ i, i ≤ k → T.pl.tIn i ≤ s :=
      fun i hi ↦ (htmono (i - 1) k (by omega) le_rfl).trans hs1.le
    have hgrad : ∀ i, i + 1 ≤ k → T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat i := by
      intro i hi
      have h := ((hWc i hi).grad s ⟨htIns i (by omega), le_rfl⟩ (htis i (by omega))).2
      exact (div_le_iff₀ (hApos i (by omega))).1 h
    have hclk : ∀ i, i + 1 ≤ k → 0 < T.pl.Omega i s ∧
        T.pl.Omega i s ≤ 2.467 * Real.exp 0.0615 * T.pl.sigmaFlat i := by
      intro i hi
      have hc := (hWc i hi).clock s ⟨htIns i (by omega), le_rfl⟩ (htis (i + 1) hi)
      obtain ⟨_, hΩ, hΩle⟩ := TowerEstimates.TowerData.RInputs.leverWindow_aux_clock T.pl i s hc
      have hg :=
        ((hWc i hi).grad (T.pl.t (i + 1)) ⟨htmono (i - 1) (i + 1) (by omega) hi, htis (i + 1) hi⟩
        (htmono i (i + 1) (by omega) hi)).2
      have hS2le := TowerEstimates.TowerData.RInputs.leverWindow_aux_sigmaS2 T.pl i hκ
          (hApos i (by omega)) hg
      exact ⟨hΩ,
          hΩle.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS2le (by norm_num))⟩
    have hlev : Real.exp (-(1e-6 : ℝ)) ≤ T.pl.Agrad k s / T.pl.Aflat k :=
      (hws.2.2.2.2.1 s ⟨by rw [← httk]; exact hs1.le, le_rfl⟩).1
    obtain ⟨hΩk0, hΩk⟩ := H.cls.leverClock s ⟨hs1.le, hs2.le⟩
    have h30 : (3.0 : ℝ) = 3 := by norm_num
    rw [h30] at hΩk
    have hΩkabs : |T.pl.Omega k s| ≤ 3 * T.pl.sigmaFlat k := by
      exact abs_le.2 ⟨by linarith, hΩk⟩
    obtain ⟨hξN0, hξ0, hΘ0⟩ := hnz k le_rfl
    have hjets : ∀ i < k, SiteJetBoundsRing T (T.epsJRing Cε) i s := fun i hi ↦
      H.jets i hi.le s ⟨htis i hi.le, hs2.le⟩
    have heps : ∀ i < k, 0 ≤ T.epsJRing Cε i := fun i hi ↦ hepsR0 i hi.le
    have hσ' : ∀ i < k, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (k - 1) :=
      fun i hi ↦ hσmono i (k - 1) (by omega) (by omega)
    obtain ⟨θ', hΘd, hΘbd⟩ := hkinΘ s hs1 hs2
    have hφk := (hang k le_rfl)
    have hangs : ∀ i < k, T.pl.xiN i s ≠ 0 ∧ T.pl.phiAng i s ∈ Ioo 0 Real.pi ∧
        T.pl.phiAng k s ≤ T.pl.phiAng i s ∧ T.pl.phiAng i s - T.pl.phiAng k s ≤ Real.pi / 2 := by
      intro i hi
      obtain ⟨hφi, hφi', -⟩ := hang i hi.le
      obtain ⟨hτlo, hτhi⟩ := hτ i hi
      have hψi := hψ (i + 1) (by omega) hi
      refine ⟨(hnz i hi.le).1, hφi, ?_, ?_⟩
      · rw [hφi', hφk.2.1, hτk]; linarith
      · rw [hφi', hφk.2.1, hτk]; linarith [Real.pi_gt_three]
    have hΩs : ∀ i < k, 0 ≤ T.pl.Omega i s := fun i hi ↦ (hclk i hi).1.le
    obtain ⟨r, hr, hrlo, hrhi⟩ :=
      hkinR s hs1 hs2 θ' hΘd (T.epsJRing Cε) hjets heps hσ' hΘ0 hξN0 hφk.1 hangs hΩs
    set Λ := Real.exp 0.123 * T.pl.Aflat (k - 1) with hΛ
    have hAΛ : ∀ i < k, T.pl.Agrad i s ≤ Λ := fun i hi ↦
      (hgrad i hi).trans (mul_le_mul_of_nonneg_left (hAle i hi) (Real.exp_pos _).le)
    have hΘrate := hΘbd (T.epsJRing Cε) Λ hjets heps hAΛ hΘ0 hξ0
    have hlev' : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T.pl.Agrad k s :=
      (le_div_iff₀ (hApos k le_rfl)).1 hlev
    have hsumA : ∑ i ∈ Finset.range k,
        T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s)) (Tower.unitVec (T.pl.xi i s))| ≤
        Real.exp 0.123 * ((1 + 2e-5) * T.pl.Aflat (k - 1)) := by
      calc ∑ i ∈ Finset.range k,
            T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
              (Tower.unitVec (T.pl.xi i s))|
          ≤ ∑ i ∈ Finset.range k, Real.exp 0.123 * T.pl.Aflat i := Finset.sum_le_sum fun i hi ↦ by
            have hi' := Finset.mem_range.1 hi
            have hd : |Tower.det2 (Tower.unitVec (T.pl.xi k s))
                (Tower.unitVec (T.pl.xi i s))| ≤ 1 := by
              refine (_root_.BoussinesqBlowup.Tower.abs_det2_le _ _).trans ?_
              rw [Tower.frame2D_facts_aux_unit_norm _ hξ0,
                  Tower.frame2D_facts_aux_unit_norm _ (hnz i hi'.le).2.1]
              norm_num
            have hA0 : 0 ≤ T.pl.Agrad i s := mul_nonneg (abs_nonneg _) (norm_nonneg _)
            have h1 := mul_le_mul_of_nonneg_left hd hA0
            have h2 := hgrad i hi'
            rw [mul_one] at h1
            exact h1.trans h2
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range k, T.pl.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-5) * T.pl.Aflat (k - 1)) :=
            mul_le_mul_of_nonneg_left hAsum (Real.exp_pos _).le
    have he123 : Real.exp 0.123 ≤ 1.1403 := by cega
    have hρk := hρ k hk le_rfl
    have hAkk : T.pl.Aflat k = T.pl.rho k * T.pl.Aflat (k - 1) := by
      rw [Tower.TowerData.rho, div_mul_cancel₀ _ (hApos (k - 1) (by omega)).ne']
    have hσk : T.pl.sigmaFlat k = Real.sqrt (T.pl.rho k) * σ := by
      rw [hσdef]; unfold Tower.TowerData.sigmaFlat
      rw [hAkk, show κc * (T.pl.rho k * T.pl.Aflat (k - 1)) =
          T.pl.rho k * (κc * T.pl.Aflat (k - 1)) by ring,
        Real.sqrt_mul (by linarith)]
    have hsqrtρ : (500000000000 : ℝ) ≤ Real.sqrt (T.pl.rho k) := by
      apply Real.le_sqrt_of_sq_le
      have h25 : ((500000000000 : ℝ)) ^ 2 = 250000000000000000000000 := by norm_num
      rw [h25]; linarith [hρk]
    have hΩA : |T.pl.Omega k s| / T.pl.Agrad k s ≤
        3 * T.pl.sigmaFlat k / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) :=
      div_le_div₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hΩkabs
        (mul_pos (Real.exp_pos _) (hApos k le_rfl)) hlev'
    have hexp6 : (Real.exp (-(1e-6 : ℝ)))⁻¹ ≤ 1.000002 := by cega
    have hρ0 : (0 : ℝ) < T.pl.rho k := by linarith
    have hΘoff : T.pl.Aflat (k - 1) * (|T.pl.Omega k s| / T.pl.Agrad k s) ≤ σ * 7e-12 := by
      calc T.pl.Aflat (k - 1) * (|T.pl.Omega k s| / T.pl.Agrad k s)
          ≤ T.pl.Aflat (k - 1) * (3 * T.pl.sigmaFlat k / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) :=
            mul_le_mul_of_nonneg_left hΩA (hApos _ (by omega)).le
        _ = 3 * (Real.exp (-(1e-6 : ℝ)))⁻¹ * (σ / Real.sqrt (T.pl.rho k)) := by
            have hA0 : T.pl.Aflat (k - 1) ≠ 0 := (hApos (k - 1) (by omega)).ne'
            have he0 : Real.exp (-(1e-6 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
            set q := Real.sqrt (T.pl.rho k)
            have hq0 : q ≠ 0 := (Real.sqrt_pos.2 hρ0).ne'
            have hqq : q * q = T.pl.rho k := Real.mul_self_sqrt hρ0.le
            rw [hσk, hAkk, ← hqq]
            field_simp
        _ ≤ 3 * 1.000002 * (σ / 500000000000) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hexp6 (by norm_num)) _ (by positivity)
                (by positivity)
            exact div_le_div_of_nonneg_left hσpos.le (by norm_num) hsqrtρ
        _ ≤ σ * 7e-12 := by nlinarith [hσpos]
    have hΘpart : |T.pl.Omega k s| / T.pl.Agrad k s *
        ((∑ i ∈ Finset.range k, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
          (Tower.unitVec (T.pl.xi i s))|) +
          1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) k * Λ) ≤ σ * 7e-12 := by
      have hnum : (∑ i ∈ Finset.range k,
          T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
            (Tower.unitVec (T.pl.xi i s))|) +
          1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) k * Λ ≤ 1.1404 * T.pl.Aflat (k - 1) := by
        rw [hΛ]
        have hA0 := (hApos (k - 1) (by omega)).le
        have hA1 : 0 ≤ (1 + 2e-5) * T.pl.Aflat (k - 1) := by positivity
        have h1 := mul_le_mul_of_nonneg_right he123 hA1
        have h2 : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) k *
            (Real.exp 0.123 * T.pl.Aflat (k - 1)) ≤
            1.84 * 2e-8 * (1.1403 * T.pl.Aflat (k - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hεk (by norm_num))
            (mul_le_mul_of_nonneg_right he123 hA0)
            (by positivity) (by norm_num)
        linarith
      have hnn2 : 0 ≤ (∑ i ∈ Finset.range k,
          T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
            (Tower.unitVec (T.pl.xi i s))|) +
          1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) k * Λ := by
        refine add_nonneg (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (abs_nonneg _)) ?_
        exact mul_nonneg (mul_nonneg (by norm_num) hεk0)
            (mul_nonneg (Real.exp_pos _).le (hApos _ (by omega)).le)
      calc |T.pl.Omega k s| / T.pl.Agrad k s *
            ((∑ i ∈ Finset.range k, T.pl.Agrad i s * |Tower.det2 (Tower.unitVec (T.pl.xi k s))
              (Tower.unitVec (T.pl.xi i s))|) +
              1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) k * Λ)
          ≤ (3 * T.pl.sigmaFlat k / (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k)) *
            (1.1404 * T.pl.Aflat (k - 1)) :=
            mul_le_mul hΩA hnum hnn2
              (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
                (mul_pos (Real.exp_pos _) (hApos k le_rfl)).le)
        _ = 3 * 1.1404 * (Real.exp (-(1e-6 : ℝ)))⁻¹ * (σ / Real.sqrt (T.pl.rho k)) := by
            have hA0 : T.pl.Aflat (k - 1) ≠ 0 := (hApos (k - 1) (by omega)).ne'
            have he0 : Real.exp (-(1e-6 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
            set q := Real.sqrt (T.pl.rho k)
            have hq0 : q ≠ 0 := (Real.sqrt_pos.2 hρ0).ne'
            have hqq : q * q = T.pl.rho k := Real.mul_self_sqrt hρ0.le
            rw [hσk, hAkk, ← hqq]
            field_simp
        _ ≤ 3 * 1.1404 * 1.000002 * (σ / 500000000000) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hexp6 (by norm_num)) _ (by positivity)
                (by positivity)
            exact div_le_div_of_nonneg_left hσpos.le (by norm_num) hsqrtρ
        _ = (3 * 1.1404 * 1.000002 / 500000000000) * σ := by ring
        _ ≤ 7e-12 * σ := mul_le_mul_of_nonneg_right (by norm_num) hσpos.le
        _ = σ * 7e-12 := by ring
    have hF2 : (1 + 1e-5) * Real.exp 1e-7 ≤ 1.00002 := by cega
    have hΘabs : |θ' / T.pl.Theta k s| ≤ σ * 2e-11 := by
      have hF0 : 0 ≤ (1 + 1e-5) * Real.exp 1e-7 := by positivity
      calc |θ' / T.pl.Theta k s| ≤ (1 + 1e-5) * Real.exp 1e-7 * (σ * 7e-12 + σ * 7e-12) :=
            hΘrate.trans (mul_le_mul_of_nonneg_left (add_le_add hΘpart hΘoff) hF0)
        _ ≤ 1.00002 * (σ * 7e-12 + σ * 7e-12) := mul_le_mul_of_nonneg_right hF2 (by positivity)
        _ ≤ σ * 2e-11 := by nlinarith [hσpos]
    obtain ⟨hΘlo, hΘhi⟩ := abs_le.1 hΘabs
    have he0615 : Real.exp 0.0615 ≤ 1.0656 := by cega
    have hstretch : ∑ i ∈ Finset.range k,
        T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s) ≤
        σ * (0.826 * T.pl.psi0 k + 5.8e-8) := by
      have hterm : ∀ i ∈ Finset.range k,
          T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s) ≤
          (2.467 * 1.0656 * 0.314) * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1)) := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        obtain ⟨_, hφi', -⟩ := hang i hi'.le
        obtain ⟨hτlo, hτhi⟩ := hτ i hi'
        have hdiff : T.pl.phiAng i s - T.pl.phiAng k s = T.pl.tauTilt i s := by
          rw [hφi', hφk.2.1, hτk]; ring
        rw [hdiff]
        have hψi := hψ (i + 1) (by omega) hi'
        have hτnn : 0 ≤ T.pl.tauTilt i s := by linarith
        have hsin : Real.sin (T.pl.tauTilt i s) ≤ 0.314 * T.pl.psi0 (i + 1) :=
          (Real.sin_le hτnn).trans hτhi
        have hsin0 : 0 ≤ Real.sin (T.pl.tauTilt i s) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hτnn (by linarith [Real.pi_gt_three])
        obtain ⟨_, hΩi⟩ := hclk i hi'
        have hσi0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
        calc T.pl.Omega i s * Real.sin (T.pl.tauTilt i s)
            ≤ (2.467 * Real.exp 0.0615 * T.pl.sigmaFlat i) * (0.314 * T.pl.psi0 (i + 1)) :=
              mul_le_mul hΩi hsin hsin0 (by positivity)
          _ ≤ (2.467 * 1.0656 * T.pl.sigmaFlat i) * (0.314 * T.pl.psi0 (i + 1)) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) hψi.1.le)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he0615 (by norm_num)) hσi0
          _ = (2.467 * 1.0656 * 0.314) * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1)) := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hts := TowerEstimates.TowerData.RInputs.leverWindow_aux_tiltsum
          T.pl.sigmaFlat T.pl.psi0 k hk
          (fun i ↦ Real.sqrt_nonneg _)
        (fun i h1 h2 ↦ ⟨(hψ i h1 h2).1.le, (hψ i h1 h2).2⟩)
        (fun hk2 ↦ by
          have := hσsum (k - 1) (by omega) (by omega);
              rwa [show k - 1 - 1 = k - 2 by omega] at this)
        hσstep
      rw [← hσdef] at hts
      have h1 := mul_le_mul_of_nonneg_left hts (by norm_num : (0 : ℝ) ≤ 2.467 * 1.0656 * 0.314)
      have h2 : (2.467 * 1.0656 * 0.314) * (σ * (T.pl.psi0 k + 7e-8)) ≤
          σ * (0.826 * T.pl.psi0 k + 5.8e-8) := by
        have e1 : (2.467 * 1.0656 * 0.314) * (σ * (T.pl.psi0 k + 7e-8)) =
            σ * ((2.467 * 1.0656 * 0.314) * T.pl.psi0 k +
              (2.467 * 1.0656 * 0.314) * 7e-8) := by ring
        rw [e1]
        apply mul_le_mul_of_nonneg_left _ hσpos.le
        have := hψk.1.le
        norm_num
        linarith
      exact h1.trans h2
    refine ⟨r, hr.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt htIn hs1) hs2), ?_, ?_⟩
    · have hεσ : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) k * σ ≤ 1.84 * 2e-8 * σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεk (by norm_num)) hσpos.le
      have h3 : -(σ * 7e-7) ≤ -(σ * 2e-11) - 1.84 * 2e-8 * σ - 3.5e-9 * σ - 1e-7 * σ := by
        linarith [hσpos]
      rw [hLO]
      exact h3.trans (by linarith [hrlo, hΘlo, hεσ])
    · have hεσ : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) k * σ ≤ 1.84 * 2e-8 * σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεk (by norm_num)) hσpos.le
      have hst2 : (1 + 2e-7) * (∑ i ∈ Finset.range k,
          T.pl.Omega i s * Real.sin (T.pl.phiAng i s - T.pl.phiAng k s)) ≤
          (1 + 2e-7) * (σ * (0.826 * T.pl.psi0 k + 5.8e-8)) :=
            mul_le_mul_of_nonneg_left hstretch (by norm_num)
      have hσψ : σ * T.pl.psi0 k ≤ σ * 0.0069 := mul_le_mul_of_nonneg_left hψk.2 hσpos.le
      have h3 : σ * 2e-11 + (1 + 2e-7) * (σ * (0.826 * T.pl.psi0 k + 5.8e-8)) + 1.84 * 2e-8 * σ +
          3.5e-9 * σ + 1e-7 * σ ≤
          σ * (0.826 * T.pl.psi0 k + 1e-6) := by linarith
      rw [hHI]
      refine hrhi.trans (le_trans ?_ h3)
      linarith [hΘhi, hst2, hεσ]
  have hd : min t (T.pl.manStart (k + 1)) - T.pl.t k ≤ 1.09 / σ := by rw [hσdef]; exact H.cls.window
  have hσ0 : σ ≠ 0 := hσpos.ne'
  have hLO0 : 0 ≤ LO := by rw [hLO]; positivity
  have hHI0 : 0 ≤ HI := by
    rw [hHI]; exact mul_nonneg hσpos.le
        (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.826) hψk.1.le])
  have hLOw : LO * (1.09 / σ) = 7.63e-7 := by rw [hLO]; field_simp; norm_num
  have hHIw : HI * (1.09 / σ) = 1.09 * (0.826 * T.pl.psi0 k + 1e-6) := by rw [hHI]; field_simp
  refine TowerEstimates.TowerData.leverWindow_of_rate T.pl k t LO HI hκ (hApos k le_rfl)
      htIn htk hman hAc
      (fun s hs ↦ ?_) hrate hLO0 hHI0
    ((mul_le_mul_of_nonneg_left hd hLO0).trans (by rw [hLOw]; norm_num))
    ((mul_le_mul_of_nonneg_left hd hHI0).trans (by rw [hHIw]; linarith [hψk.2]))
  obtain ⟨-, hx, hΘ⟩ := (hpre s hs).1 k le_rfl
  exact mul_ne_zero (abs_ne_zero.2 hΘ) (norm_ne_zero_iff.2 hx)

/-- The lever window of Theorem R: before the manoeuvre
`A_grad(k)/A_flat(k) ∈ [e^(-0.0066), e^(0.0066)]`, the manoeuvre amplitude is within
`[e^(-10⁻⁶), e^(0.0066)]` of `𝔄_k`, and `Ω_k ≥ -σ_k N_k⁻¹ P_k`. -/
theorem RInputsRing.leverWindow {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ u ∈ Icc (T.pl.t k) (min t (T.pl.manStart (k + 1))),
      Real.exp (-0.0066) ≤ T.pl.Agrad k u / T.pl.Aflat k ∧ T.pl.Agrad k u / T.pl.Aflat k ≤
        Real.exp 0.0066) ∧
    (T.pl.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤ T.pl.frakAman k ∧
      T.pl.frakAman k ≤ Real.exp 0.0066 * T.pl.frakA k) ∧
    (∀ u ∈ Icc (T.pl.t k) t, -(T₀.pl.sigmaFlat k * (T.pl.N k ^ (-1 : ℝ) * T.gaugeL Cg k)) ≤
      T.pl.Omega k u) := by
  have hR : T.StateRed Cg k := H.state.1
  have hk : 1 ≤ k := H.hk
  have hκ : 0 < κc := hR.toStateCore.kappa_pos
  have htIn : T.pl.tIn k ≤ T.pl.t k :=
    hR.t_mono.monotoneOn (show k - 1 ≤ k by omega) (show k ≤ k from le_rfl) (by omega)
  have hN := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hk0 : k ≠ 0 := by omega
  have hNk : T.pl.N k = (T.pl.P k).N := by simp [Tower.TowerData.N, hk0]
  have hPg : T.gaugeL Cg k = Tower.gaugeP (Cg (T.pl.P k).β) (T.pl.N k) := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge Tower.gaugeP; rw [hNk]
  have hthr := H.thr k hk le_rfl
  obtain ⟨hN1, hPN⟩ := RInputsRing.leverWindow_aux_absNode (T.pl.P k).β (T.gaugeL Cg k) (T.pl.N k)
      (T.pl.P k).β_pos
    (T.pl.P k).β_le hN (fun h1 ↦ by
      rw [hPg]; unfold Tower.gaugeP; exact Real.rpow_nonneg (Real.log_nonneg h1) _)
    (by rw [hPg]; exact hthr.abs5R_drift.1) hthr.abs8
  have hP0 : 0 ≤ T.gaugeL Cg k := by
    rw [hPg]; unfold Tower.gaugeP; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hA1 : 1 ≤ T.pl.Aflat (k - 1) := by
    obtain ⟨hA, -, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hR.toStateCore
    have h := hA 0 (k - 1) (by omega) (by omega)
    rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0] at h
    have h1 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (k - 1 - 0) := one_le_pow₀ (by norm_num)
    nlinarith [T.pl.base.A0_ge]
  have hC2 : ∀ s ∈ Icc (T.pl.t k) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel k s),
      DifferentiableAt ℝ (T.GamFlat k s) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat k s)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat k s)) x‖ ≤ T.gaugeL Cg k := fun s hs x hx ↦
    (H.hess k hk le_rfl s ⟨htIn.trans hs.1, hs.2⟩ x hx).1
  have hoffG : ∀ s ∈ Icc (T.pl.t k) t, T.gaugeL Cg k * ‖T.nodeRel k s‖ ≤ T.pl.Aflat (k - 1) :=
    fun s hs ↦
    ((mul_le_mul_of_nonneg_left (H.nodeOff k hk le_rfl s ⟨htIn.trans hs.1, hs.2⟩) hP0).trans
      hPN).trans (by linarith)
  obtain ⟨h1, h2⟩ := RInputsRing.leverWindow_aux_main H _ hC2 hoffG
  have hsign : ∀ u ∈ Icc (T.pl.t k) t,
      -(T₀.pl.sigmaFlat k * (T.pl.N k ^ (-1 : ℝ) * T.gaugeL Cg k)) ≤ T.pl.Omega k u := by
    intro u hu
    have hΩ := (H.cls.leverClock u hu).1
    have hσ0 : 0 ≤ T₀.pl.sigmaFlat k := Real.sqrt_nonneg _
    have h0 : 0 ≤ T₀.pl.sigmaFlat k * (T.pl.N k ^ (-1 : ℝ) * T.gaugeL Cg k) :=
      mul_nonneg hσ0 (mul_nonneg (Real.rpow_nonneg hN.le _) hP0)
    linarith
  exact ⟨h1, h2, hsign⟩

/-- The elapsed time of the stage is at most
`1.09 𝔄_{k-1}^(-1/2) + e^(0.0022) 3.8 steerSched⁻¹ 𝔄_k^(-1/6)`. -/
private theorem RInputsRing.durations_aux_stage_elapsed {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hfine : T.pl.manStart (k + 1) ≤ t → T.pl.frakAman k ≤ Real.exp 0.0066 * T.pl.frakA k) :
    t - T.pl.t k ≤ 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
      Real.exp 0.0022 * (3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ))) := by
  have hrun := H.run
  have hS := H.state
  have hclass := H.cls
  have haman := H.aman
  obtain ⟨hSR, _⟩ := hS
  have hA0 := T.pl.base.A0_ge
  have hκ : 0 < κc := by
    have h := hSR.S7_base
    by_contra hn
    push Not at hn
    have : κc * T.pl.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (by linarith)
    linarith
  have hposA := hSR.Aflat_pos
  have hfk1 : 0 < T.pl.frakA (k - 1) := mul_pos hκ (hposA (k - 1) (by omega))
  have hfk : 0 < T.pl.frakA k := mul_pos hκ (hposA k le_rfl)
  obtain ⟨fA, ρ, hG, _, _, hst⟩ :=
    TowerEstimates.TowerData.schedule_prefix T.pl k hSR.toStateCore
  have hθpos : 0 < T.pl.steerSched (k + 1) := by
    rw [← hst (k + 1) le_rfl]
    exact (Tower.Schedule.Lm_le_pos_aux fA ρ hG).1 (k + 1)
  have hw := hclass.window
  have hσ : T.pl.sigmaFlat (k - 1) = Real.sqrt (T.pl.frakA (k - 1)) := rfl
  have hwin' : min t (T.pl.manStart (k + 1)) - T.pl.t k ≤
      1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
    rw [hσ, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hfk1.le] at hw
    exact hw
  set W := 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) with hW
  set M := 3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have he1 : 1 ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
  rcases le_or_gt t (T.pl.manStart (k + 1)) with hle | hgt
  · rw [min_eq_left hle] at hwin'
    nlinarith
  · rw [min_eq_right hgt.le] at hwin'
    have hel := hclass.elapsed.2 hgt.le
    obtain ⟨hagreeR, -, hsteer, -, -, -, -, haPrevN, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hrun
    have hagree := hagreeR.pl
    have haPrev : (T.pl.P (k + 1)).aPrev = T.pl.frakAman k := haPrevN.trans (haman hgt.le)
    have htimes : ∀ i, i ≤ k → T.pl.t i = T₀.pl.t i := fun i hi ↦ (hagree.times i hi).1
    have hmono : StrictMonoOn T₀.pl.t {i | i ≤ k} := by
      intro a ha b hb hab
      rw [← htimes a ha, ← htimes b hb]
      exact hSR.t_mono ha hb hab
    have hss : T.pl.steerSched (k + 1) = T₀.pl.steerSched (k + 1) :=
      ((TowerEstimates.TowerData.agrees_scalars T₀.pl T.pl k hagree hmono).2.1 (k + 1) le_rfl).1
    have hψ : T.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * T.pl.frakAman k ^ (-(1 / 3 : ℝ)) := by
      change (T.pl.P (k + 1)).psi0 = _
      unfold Layer.LayerParams.psi0
      rw [hsteer, haPrev, hss]
    have hAmpos : 0 < T.pl.frakAman k := by rw [← haPrev]; exact (T.pl.P (k + 1)).aPrev_pos
    have hfine' := hfine hgt.le
    have hroot : Real.exp (-0.0022) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) ≤
        T.pl.frakAman k ^ (-(1 / 3 : ℝ)) := by
      have h1 : T.pl.frakAman k ^ (-(1 / 3 : ℝ)) ≥
          (Real.exp 0.0066 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hAmpos hfine' (by norm_num)
      have h2 : (Real.exp 0.0066 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) =
          Real.exp (-0.0022) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) := by
        rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]
        norm_num
      linarith
    have hσk : T.pl.sigmaFlat k = T.pl.frakA k ^ (1 / 2 : ℝ) := by
      change Real.sqrt (κc * T.pl.Aflat k) = _
      rw [Real.sqrt_eq_rpow]; rfl
    have hprod : Real.exp (-0.0022) * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) ≤
        T.pl.psi0 (k + 1) * T.pl.sigmaFlat k := by
      rw [hψ, hσk]
      have h16 : T.pl.frakA k ^ (1 / 6 : ℝ) = T.pl.frakA k ^ (-(1 / 3 : ℝ)) * T.pl.frakA k ^
          (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hfk]; norm_num
      rw [h16]
      have hh := mul_le_mul_of_nonneg_left hroot
        (mul_nonneg hθpos.le (Real.rpow_nonneg hfk.le (1 / 2 : ℝ)))
      nlinarith [hh]
    have hpos2 : 0 < Real.exp (-0.0022) *
        (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) := by
      positivity
    have hppos : 0 < T.pl.psi0 (k + 1) * T.pl.sigmaFlat k := lt_of_lt_of_le hpos2 hprod
    have hman1 : t - T.pl.manStart (k + 1) ≤ 3.8 / (T.pl.psi0 (k + 1) * T.pl.sigmaFlat k) := by
      rw [le_div_iff₀ hppos]; exact hel
    have hman2 : 3.8 / (T.pl.psi0 (k + 1) * T.pl.sigmaFlat k) ≤
        3.8 / (Real.exp (-0.0022) * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) hpos2 hprod
    have hman3 :
        3.8 / (Real.exp (-0.0022) * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ))) =
        Real.exp 0.0022 * M := by
      rw [hMdef, Real.rpow_neg hfk.le, Real.exp_neg]
      field_simp
    linarith

/-- Durations of Theorem R: the time since `t_{m-1}` is at most `e^(0.0022) ∑ ς_j`, the manoeuvre
amplitude and the next angle `ψ₀(k + 1) ≤ 4.65·10⁻⁴ e^(0.05) ψ₀(k)` are controlled, and all angles
satisfy `0 < ψ₀ ≤ 0.0069` with the same ratio between consecutive ones. -/
theorem RInputsRing.durations {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    t - T.pl.t k ≤ 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
        Real.exp 0.0022 * (3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ))) ∧
    t - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k ∧
    (∀ m, 2 ≤ m → m ≤ k + 1 →
      t - T.pl.t (m - 1) ≤ Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.pl.varsigma j) ∧
    (T.pl.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤ T.pl.frakAman k ∧
      T.pl.frakAman k ≤ Real.exp 0.0066 * T.pl.frakA k ∧
      0 < T.pl.psi0 (k + 1) ∧ T.pl.psi0 (k + 1) ≤ 4.65e-4 * Real.exp 0.05 * T.pl.psi0 k) ∧
    (∀ m, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 0.0069) ∧
    (∀ m, 1 ≤ m → m + 1 ≤ k → T.pl.psi0 (m + 1) ≤ 4.65e-4 * Real.exp 0.05 * T.pl.psi0 m) := by
  have hSR := H.state.1
  have hκ : 0 < κc := hSR.toStateCore.kappa_pos
  obtain ⟨-, hLW2, -⟩ := H.leverWindow
  have hfine : T.pl.manStart (k + 1) ≤ t → T.pl.frakAman k ≤ Real.exp 0.0066 * T.pl.frakA k :=
    fun h ↦ (hLW2 h).2
  have hA := RInputsRing.durations_aux_stage_elapsed H hfine
  obtain ⟨hψ, _, hratS, hk1, -, -, -, -, -, -, -⟩ := schedule_sizes_ring _ T Cg k H.state
  have hposF : 0 < T.pl.frakA (k - 1) := mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega))
  have he1 : 1 ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
  have hW0 : 0 ≤ 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by positivity
  have hB : t - T.pl.t k ≤ Real.exp 0.0022 * T.pl.varsigma k := by
    have hv : T.pl.varsigma k = 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
        3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)) := rfl
    rw [hv, mul_add]
    nlinarith
  have hC := TowerEstimates.TowerData.era_length T.pl k t hSR.toStateCore hB
  have hD : T.pl.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤ T.pl.frakAman k ∧
      T.pl.frakAman k ≤ Real.exp 0.0066 * T.pl.frakA k ∧
      0 < T.pl.psi0 (k + 1) ∧ T.pl.psi0 (k + 1) ≤ 4.65e-4 * Real.exp 0.05 * T.pl.psi0 k := by
    intro hms
    obtain ⟨hlo, hhi⟩ := hLW2 hms
    obtain ⟨hagreeR, -, hsteer, -, -, -, -, haPrevN, -, -, -, -, -, -, -, -, -, -, -, -⟩ := H.run
    have hagree := hagreeR.pl
    have haPrev : (T.pl.P (k + 1)).aPrev = T.pl.frakAman k := haPrevN.trans (H.aman hms)
    have htimes : ∀ i, i ≤ k → T.pl.t i = T₀.pl.t i := fun i hi ↦ (hagree.times i hi).1
    have hmono : StrictMonoOn T₀.pl.t {i | i ≤ k} := by
      intro a ha b hb hab
      rw [← htimes a ha, ← htimes b hb]
      exact hSR.t_mono ha hb hab
    have hss : T.pl.steerSched (k + 1) = T₀.pl.steerSched (k + 1) :=
      ((TowerEstimates.TowerData.agrees_scalars T₀.pl T.pl k hagree hmono).2.1 (k + 1) le_rfl).1
    have hsteer' : (T.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) := by rw [hsteer, hss]
    have hhi' : T.pl.frakAman k ≤ Real.exp 0.123 * T.pl.frakA k :=
      hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num))
        (mul_pos hκ (hSR.Aflat_pos k le_rfl)).le)
    obtain ⟨hp, _, hhi2⟩ := hk1 hsteer' haPrev hlo hhi'
    refine ⟨hlo, hhi, hp, ?_⟩
    have hk1' := H.hk
    have hrat := hratS k hk1' le_rfl
    obtain ⟨_, _, hconv, _⟩ := hψ k hk1' le_rfl
    have hSk : T.pl.psi0Sched k ≤ Real.exp 0.042 * T.pl.psi0 k := by
      have h := mul_le_mul_of_nonneg_left hconv (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h
      exact h
    have he : Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) ≤ 4.65e-4 * Real.exp 0.05 := by cega
    have hp0 := (hψ k hk1' le_rfl).1
    calc T.pl.psi0 (k + 1) ≤ Real.exp 4e-7 * T.pl.psi0Sched (k + 1) := hhi2
      _ ≤ Real.exp 4e-7 * (4.65e-4 * T.pl.psi0Sched k) :=
        mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
      _ ≤ Real.exp 4e-7 * (4.65e-4 * (Real.exp 0.042 * T.pl.psi0 k)) := by gcongr
      _ = Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) * T.pl.psi0 k := by ring
      _ ≤ 4.65e-4 * Real.exp 0.05 * T.pl.psi0 k := mul_le_mul_of_nonneg_right he hp0.le
  refine ⟨hA, hB, hC, hD, fun m hm hmk ↦ ⟨(hψ m hm hmk).1, (hψ m hm hmk).2.1⟩, ?_⟩
  intro m hm hmk
  obtain ⟨_, _, hconv, _⟩ := hψ m hm (by omega)
  obtain ⟨_, _, _, hhi1⟩ := hψ (m + 1) (by omega) hmk
  have hrat := hratS m hm (by omega)
  have hSm : T.pl.psi0Sched m ≤ Real.exp 0.042 * T.pl.psi0 m := by
    have h := mul_le_mul_of_nonneg_left hconv (Real.exp_pos 0.042).le
    rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
        Real.exp_zero, one_mul] at h
    exact h
  have he : Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) ≤ 4.65e-4 * Real.exp 0.05 := by cega
  have hp0 := (hψ m hm (by omega)).1
  calc T.pl.psi0 (m + 1) ≤ Real.exp 4e-7 * T.pl.psi0Sched (m + 1) := hhi1
    _ ≤ Real.exp 4e-7 * (4.65e-4 * T.pl.psi0Sched m) :=
      mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
    _ ≤ Real.exp 4e-7 * (4.65e-4 * (Real.exp 0.042 * T.pl.psi0 m)) := by gcongr
    _ = Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) * T.pl.psi0 m := by ring
    _ ≤ 4.65e-4 * Real.exp 0.05 * T.pl.psi0 m := mul_le_mul_of_nonneg_right he hp0.le

/-- The fan of the older layers during the stage: wave vectors and amplitudes do not vanish, the
tilt of layer `k` is 0 before the manoeuvre and at most `7·10⁻⁴ ψ₀(k)`, all angles lie in `(0, π)`
with tilts adding the gaps, and the older tilts lie in `[0.153 ψ₀(k), 0.314 ψ₀(m + 1)]`. -/
theorem RInputsRing.fan {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ m, m + 1 ≤ k → ∑ j ∈ Finset.Ico m k, T.pl.psi0 (j + 1) ≤ 1.001 * T.pl.psi0 (m + 1)) ∧
    ∀ s ∈ Ico (T.pl.t k) t,
      (∀ i, i ≤ k → T.pl.xiN i s ≠ 0 ∧ T.pl.xi i s ≠ 0 ∧ T.pl.Theta i s ≠ 0) ∧
      (s ≤ T.pl.manStart (k + 1) → T.pl.tauTilt k s = 0) ∧ |T.pl.tauTilt k s| ≤ 7e-4 * T.pl.psi0 k ∧
      (∀ m, m ≤ k → T.pl.phiAng m s ∈ Ioo 0 Real.pi ∧
        T.pl.phiAng m s = T.pl.tauTilt m s + Real.pi / 2 ∧
        T.pl.tauTilt m s = T.pl.tauTilt k s + ∑ j ∈ Finset.Ico m k, T.pl.delta j s) ∧
      (∀ m, m + 1 ≤ k → 0.153 * T.pl.psi0 k ≤ T.pl.tauTilt m s ∧
        T.pl.tauTilt m s ≤ 0.314 * T.pl.psi0 (m + 1)) := by
  obtain ⟨hE, _, _, htail, hmain⟩ := H.prelim
  obtain ⟨-, -, -, hD, -, -⟩ := H.durations
  have hk := H.hk
  refine ⟨htail, fun s hs ↦ ?_⟩
  obtain ⟨hnz, hwin, hcore⟩ := hmain s hs
  have hexc := H.cls.excursion s ⟨hs.1, hs.2.le⟩
  have hψk := hE k hk le_rfl
  have hτk : |T.pl.tauTilt k s| ≤ 7e-4 * T.pl.psi0 k := by
    rcases le_or_gt s (T.pl.manStart (k + 1)) with h1 | h1
    · rw [hexc.1 h1, abs_zero]; nlinarith [hψk.1]
    · have h2 := hexc.2 h1.le
      obtain ⟨-, -, -, h3⟩ := hD (h1.le.trans hs.2.le)
      have hb := Real.exp_bound (x := 0.05) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb; rw [abs_le] at hb
      nlinarith [hψk.1, hb.2]
  exact ⟨hnz, hwin, hτk, (hcore hτk).1, (hcore hτk).2⟩

end Tower
end EulerBlowup.Ring
