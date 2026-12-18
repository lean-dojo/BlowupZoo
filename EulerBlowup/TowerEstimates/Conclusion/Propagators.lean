/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.PropagatorBound

public import EulerBlowup.TowerEstimates.StrainH2
import CAS.CEGA

/-!
# The H1 bounds on the amplitude propagators

Under the Theorem R inputs the recipe coefficients of a landed layer are small after landing,
`|b_c| ≤ (6.46/ψ₀) |τ_m|` and `|a_c| ≤ 5.6·10⁻⁶` (`RInputsRing.abs_kin_coef_le`), and their
integrals `σ ∫ |a_c|` and `σ ∫ |b_c|` are at most `1.81·10⁻⁴` and `5·10⁻⁴`. A perturbation of the
identity (`RInputsRing.lemma65H1_aux_inf`) then puts every amplitude propagator of a landed layer
within `7.1·10⁻⁴` of the identity, the H1 bound `RInputsRing.h1m_of_landed`. The last lemmas give
the order of the stage times and the continuity of the wave vector lengths, the propagator norms
and the steering angle.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Under the Theorem R inputs the gauge `P_m` is nonnegative. -/
private theorem RInputsRing.lemma65H1_aux_gaugeL_nonneg {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    0 ≤ T.gaugeL Cg m := by
  obtain ⟨-, hlog, -⟩ := RInputsRing.N_pos_gauge_nonneg H m hmk
  have hN : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  unfold TowerData.gaugeL Layer.LayerParams.gauge
  rw [← hN]
  exact Real.rpow_nonneg hlog _

/-- Under the Theorem R inputs `0 ≤ N_m⁻¹ P_m ≤ 10⁻²` for the landed layers. -/
private theorem RInputsRing.lemma65H1_aux_Nsmall {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, 1 ≤ m → m ≤ k → 0 ≤ T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m ∧
    T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m ≤ 1e-2 := by
  intro m hm1 hmk
  obtain ⟨hN, hlog, hnn⟩ := RInputsRing.N_pos_gauge_nonneg H m hmk
  refine ⟨hnn, ?_⟩
  have hthr := (H.thr m hm1 hmk).abs10R_grad
  obtain ⟨hβ0, hβ1, -⟩ := H.state.1.beta_dyadic m m hm1 le_rfl hmk
  have hN1 : 1 ≤ T.pl.N m := by
    by_contra h
    push Not at h
    have := Real.log_neg hN h
    linarith
  have hP : 0 ≤ T.pl.gaugeJ Cg m := by unfold Tower.TowerData.gaugeJ; exact Real.rpow_nonneg hlog _
  have hmono : T.pl.N m ^ (-(1 : ℝ)) ≤ T.pl.N m ^ (-(T.pl.P m).β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hPJ : Tower.gaugeP (Cg (T.pl.P m).β) (T.pl.N m) = T.pl.gaugeJ Cg m := rfl
  rw [hPJ] at hthr
  calc T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m ≤ T.pl.N m ^ (-(T.pl.P m).β) * T.pl.gaugeJ Cg m :=
        mul_le_mul_of_nonneg_right hmono hP
    _ = T.pl.gaugeJ Cg m * T.pl.N m ^ (-(T.pl.P m).β) := mul_comm _ _
    _ ≤ 1e-2 := hthr

/-- The flat amplitude of the node background of layer `m` is `A_flat4(m)`. -/
private theorem RInputsRing.lemma65H1_aux_nbgAflat {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (T.nbg m t).Aflat = T.pl.Aflat4 m := by
  have hSR := H.state.1
  obtain ⟨_, hle, htk, _⟩ := RInputsRing.prelim_aux_times H
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have h0 : (0 : ℝ) ≤ T.pl.tIn m := by
    have h := hle 0 (m - 1) (Nat.zero_le _) (by omega); rw [hSR.t_zero] at h; exact h
  have hc := (H.core (T.pl.tIn m) ⟨h0, htin.trans htm⟩).1
  exact (K0e_nbg_Aflat T m t (htin.trans htm) hc.fderiv hc.differentiableAt
    (fun i hi ↦
      (H.jets i (by omega) (T.pl.tIn m)
        ⟨hle i (m - 1) (by omega) (by omega), htin.trans htm⟩).diffθ)
    (hSR.node_ins m hm1 (by omega))).1

/-- The node offset scale `P_m N_m^(-2+2β) P_m` is at most `3·10⁻⁵ A_flat(m - 1)`. -/
private theorem RInputsRing.lemma65H1_aux_slot {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hoffsmall : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤ 1e-8) :
    ∀ m, 1 ≤ m → m ≤ k → T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
      3e-5 * T.pl.Aflat (m - 1) := by
  intro m hm1 hmk
  have hSR := H.state.1
  have hκc := RInputsRing.prelim_aux_kpos H
  obtain ⟨hchain, -, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have h0 : T.pl.Aflat 0 = T.pl.base.A0 := TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
  have h1 : (1 : ℝ) ≤ T.pl.Aflat (m - 1) := by
    have hc := hchain 0 (m - 1) (Nat.zero_le _) (by omega)
    have hp : (1 : ℝ) ≤ (1e10 : ℝ) ^ (m - 1 - 0) := one_le_pow₀ (by norm_num)
    have hA0 := T.pl.base.A0_ge
    rw [h0] at hc
    nlinarith
  have h := hoffsmall m hm1 hmk
  linarith

/-- `A_flat4(m)` is within the relative `3.4·10⁻⁸` of `A_flat(m - 1)`, and the rate of the node
background lies in `[0, 1.0000001 σ_{m-1}]`. -/
private theorem RInputsRing.bg_aflat_sigma_bounds {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (1 - 3.4e-8) * T.pl.Aflat (m - 1) ≤ T.pl.Aflat4 m ∧
    T.pl.Aflat4 m ≤ (1 + 3.4e-8) * T.pl.Aflat (m - 1) ∧
    0 ≤ (T.nbg m t).sigma κc ∧ (T.nbg m t).sigma κc ≤ 1.0000001 * T.pl.sigmaFlat (m - 1) ∧
    (T.nbg m t).Aflat = T.pl.Aflat4 m := by
  have hSR := H.state.1
  have hκc := (RInputsRing.prelim_aux_kpos H)
  obtain ⟨_, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have hAf4 : (T.nbg m t).Aflat = T.pl.Aflat4 m := RInputsRing.lemma65H1_aux_nbgAflat H m hm1 hmk
  set s := T.pl.t (m - 1)
  have hsI : ∀ i, i < m → s ∈ Icc (T.pl.t i) t :=
    fun i hi ↦ ⟨hle i (m - 1) (by omega) (by omega), (hle (m-1) k (by omega) (by omega)).trans htk⟩
  have hjets : ∀ i < m, SiteJetBoundsRing T (T.epsJRing Cε) i s :=
    fun i hi ↦ H.jets i (by omega) s (hsI i hi)
  have heps : ∀ i < m, 0 ≤ T.epsJRing Cε i :=
    fun i hi ↦ (RInputsRing.epsJRing_nonneg_sum_le H H.eps0.2.1).1 i (by omega)
  obtain ⟨_, hε2⟩ := (RInputsRing.epsJRing_nonneg_sum_le H H.eps0.2.1).2 m (by omega)
  obtain ⟨hchain, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hApast : ∀ i, i < m → T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat i := fun i hi ↦
    ((feed_ring_aux_Apast H) i (by omega) s ⟨hle i (m-1) (by omega) (by omega),
      hle (m-1) k (by omega) (by omega)⟩).2
  have hmono : ∀ i, i < m → T.pl.Aflat i ≤ T.pl.Aflat (m - 1) := fun i hi ↦ by
    have h := hchain i (m - 1) (by omega) (by omega)
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (n := m - 1 - i),
        hSR.Aflat_pos i (by omega)]
  have hG :=
    (K13_siteErr_le_ring T (T.epsJRing Cε) m s (Real.exp 0.123 * T.pl.Aflat (m - 1)) hjets heps
    (fun i hi ↦ hσmono i (m - 1) (by omega) (by omega))
    (fun i hi ↦ (hApast i hi).trans (mul_le_mul_of_nonneg_left (hmono i hi) (Real.exp_pos _).le))).2
  have hGMdef : TowerEstimates.TowerData.GM T.pl m s = ∑ i ∈ Finset.range m,
      T.pl.Theta i s • T.pl.xi i s := rfl
  have hmain : T.pl.Theta (m - 1) s • T.pl.xi (m - 1) s = TowerEstimates.TowerData.GM T.pl m s -
      ∑ i ∈ Finset.range (m - 1), T.pl.Theta i s • T.pl.xi i s := by
    rw [hGMdef, show m = (m - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]; abel
  have hnormA : ∀ i, ‖T.pl.Theta i s • T.pl.xi i s‖ = T.pl.Agrad i s := fun i ↦ by
    unfold Tower.TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
  have hAm1 : T.pl.Agrad (m - 1) s = T.pl.Aflat (m - 1) := rfl
  have holder : ‖∑ i ∈ Finset.range (m - 1), T.pl.Theta i s • T.pl.xi i s‖ ≤
      1.2e-10 * T.pl.Aflat (m - 1) := by
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : m - 1 = 0 := by omega
      rw [this, Finset.sum_range_zero, norm_zero]; exact mul_nonneg (by norm_num)
          (hSR.Aflat_pos _ (by omega)).le
    · calc ‖∑ i ∈ Finset.range (m - 1), T.pl.Theta i s • T.pl.xi i s‖ ≤ ∑ i ∈ Finset.range (m - 1),
            ‖T.pl.Theta i s • T.pl.xi i s‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (m - 1), Real.exp 0.123 * T.pl.Aflat i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [hnormA]; exact hApast i (by have := Finset.mem_range.1 hi; omega)
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range (m - 1), T.pl.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-10) * T.pl.Aflat (m - 1 - 1)) :=
            mul_le_mul_of_nonneg_left ((feed_ring_aux_sumA H) (m - 1) (by omega) (by omega))
              (Real.exp_pos _).le
        _ ≤ 1.2e-10 * T.pl.Aflat (m - 1) := by
            have h := hchain (m - 1 - 1) (m - 1) (by omega) (by omega)
            rw [show m - 1 - (m - 1 - 1) = 1 by omega, pow_one] at h
            have he : Real.exp 0.123 ≤ 1.1310 := by cega
            nlinarith [hSR.Aflat_pos (m - 1 - 1) (by omega), Real.exp_pos (0.123 : ℝ)]
  have herr : ‖T.pl.Glt m s - TowerEstimates.TowerData.GM T.pl m s‖ ≤
      3.33e-8 * T.pl.Aflat (m - 1) := by
    refine hG.trans ?_
    have he : Real.exp 0.123 ≤ 1.1310 := by cega
    have h1 : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m *
        (Real.exp 0.123 * T.pl.Aflat (m - 1)) ≤
        1.84 * 1.6e-8 * (1.1310 * T.pl.Aflat (m - 1)) :=
      mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right he hAf1.le)
        (by positivity) (by norm_num)
    nlinarith
  have hA4def : T.pl.Aflat4 m = ‖T.pl.Glt m s‖ := by unfold Tower.TowerData.Aflat4; rfl
  have hup : T.pl.Aflat4 m ≤ (1 + 3.4e-8) * T.pl.Aflat (m - 1) := by
    rw [hA4def]
    calc ‖T.pl.Glt m s‖ ≤ ‖TowerEstimates.TowerData.GM T.pl m s‖ + ‖T.pl.Glt m s -
          TowerEstimates.TowerData.GM T.pl m s‖ := by
          have := norm_add_le (TowerEstimates.TowerData.GM T.pl m s)
              (T.pl.Glt m s - TowerEstimates.TowerData.GM T.pl m s);
              rwa [add_sub_cancel] at this
      _ ≤ (‖T.pl.Theta (m - 1) s • T.pl.xi (m - 1) s‖ + ‖∑ i ∈ Finset.range (m - 1),
          T.pl.Theta i s • T.pl.xi i s‖) +
            ‖T.pl.Glt m s - TowerEstimates.TowerData.GM T.pl m s‖ := by
          gcongr
          rw [hGMdef, show m = (m - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]
          calc ‖∑ x ∈ Finset.range (m - 1), T.pl.Theta x s • T.pl.xi x s + T.pl.Theta (m - 1) s •
                T.pl.xi (m - 1) s‖
              ≤ ‖∑ x ∈ Finset.range (m - 1), T.pl.Theta x s • T.pl.xi x s‖ + ‖T.pl.Theta (m - 1) s •
                T.pl.xi (m - 1) s‖ :=
                norm_add_le _ _
            _ = _ := add_comm _ _
      _ ≤ T.pl.Aflat (m - 1) + 1.2e-10 * T.pl.Aflat (m - 1) + 3.33e-8 * T.pl.Aflat (m - 1) := by
          grind
      _ ≤ (1 + 3.4e-8) * T.pl.Aflat (m - 1) := by nlinarith [hAf1]
  have hlo : (1 - 3.4e-8) * T.pl.Aflat (m - 1) ≤ T.pl.Aflat4 m := by
    rw [hA4def]
    have h1 : ‖T.pl.Theta (m - 1) s • T.pl.xi (m - 1) s‖ ≤ ‖T.pl.Glt m s‖ +
        ‖∑ i ∈ Finset.range (m - 1), T.pl.Theta i s • T.pl.xi i s‖ + ‖T.pl.Glt m s -
          TowerEstimates.TowerData.GM T.pl m s‖ := by
      rw [hmain]
      calc ‖TowerEstimates.TowerData.GM T.pl m s - ∑ i ∈ Finset.range (m - 1),
            T.pl.Theta i s • T.pl.xi i s‖
          ≤ ‖TowerEstimates.TowerData.GM T.pl m s‖ + ‖∑ i ∈ Finset.range (m - 1),
            T.pl.Theta i s • T.pl.xi i s‖ := norm_sub_le _ _
        _ ≤ (‖T.pl.Glt m s‖ + ‖T.pl.Glt m s - TowerEstimates.TowerData.GM T.pl m s‖) + ‖∑ i ∈
            Finset.range (m - 1), T.pl.Theta i s • T.pl.xi i s‖ := by
            gcongr
            have :=
              norm_sub_le (T.pl.Glt m s) (T.pl.Glt m s - TowerEstimates.TowerData.GM T.pl m s);
                rwa [sub_sub_cancel] at this
        _ = _ := by ring
    rw [hnormA, hAm1] at h1
    nlinarith [hAf1]
  have hσ0 : 0 ≤ (T.nbg m t).sigma κc := Real.sqrt_nonneg _
  refine ⟨hlo, hup, hσ0, ?_, hAf4⟩
  change Real.sqrt (κc * (T.nbg m t).Aflat) ≤ 1.0000001 * Real.sqrt (κc * T.pl.Aflat (m - 1))
  rw [hAf4, show (1.0000001 : ℝ) = Real.sqrt (1.0000001 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hup hκc.le]

/-- Scalar facts for the `H1` bound: `σ_{m-1} = σ_m ρ_m^(-1/2)` with `ρ_m^(-1/2) ≤ 8.8·10⁻⁶ ψ₀`, and
the elapsed times in units of `σ_{m-1}` are at most `1.2066`, and `1.203 ρ^(-1/2)` after
`t_{m+1}`. -/
private theorem RInputsRing.sigmaFlat_rho_bounds {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    0 < T.pl.sigmaFlat m ∧ 0 ≤ T.pl.sigmaFlat (m - 1) ∧
    T.pl.sigmaFlat (m - 1) = T.pl.sigmaFlat m * T.pl.rho m ^ (-(1 / 2 : ℝ)) ∧
    T.pl.rho m ^ (-(1 / 2 : ℝ)) ≤ 8.8e-6 * T.pl.psi0 m ∧ 0 ≤ T.pl.rho m ^ (-(1 / 2 : ℝ)) ∧
    T.pl.sigmaFlat (m - 1) * (t - T.pl.t m) ≤ 1.2066 ∧
    (m + 1 ≤ k → T.pl.sigmaFlat (m - 1) * (t - T.pl.t (m + 1)) ≤
      1.203 * T.pl.rho m ^ (-(1 / 2 : ℝ))) :=
  (RInputsRing.toCore H).sigmaFlat_rho_bounds (RInputsRing.durations H).2.1 m hm1 hmk

/-- Leading recipe coefficients of layer `m`: `|b₀| ≤ |ξ_m| |τ_m|` and `a₀` is the cross term of the
older gradients up to the site error and the offset slot. -/
private theorem RInputsRing.lemma65H1_aux_coef0 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m)
    (nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hslot : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
        3e-5 * T.pl.Aflat (m - 1)) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t)) (hK : T.IsKinOnRing m t R) (u : ℝ)
    (hu : u ∈ Icc (T.pl.tIn m) t)
    (hut : T.pl.t m ≤ u)
    (h0 : T.pl.xiN m u ≠ 0) (hφ : -(Real.pi / 2) < T.pl.phiAng m u) (hA4 : 0 < T.pl.Aflat4 m)
    (hΘ : ∀ i < m, T.pl.Theta i u < 0) :
    |R.b0 u| ≤ ‖T.pl.xiN m u‖ * |T.pl.tauTilt m u| ∧
      |R.a0 u - (∑ i ∈ Finset.range m,
          T.pl.Agrad i u * Tower.det2 (Tower.unitVec (T.pl.xiN m u))
            (Tower.unitVec (T.pl.xi i u))) /
          (‖T.pl.xiN m u‖ * T.pl.Aflat4 m)| ≤
            (‖T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u‖ + 3e-5 * T.pl.Aflat (m - 1)) /
            (‖T.pl.xiN m u‖ * T.pl.Aflat4 m) := by
  have hxiN : Layer.xiN R.Xt u = T.pl.xiN m u := (hK.xiN_eq u hu).symm
  have hSR := H.state.1
  obtain ⟨-, hle, -, -⟩ := RInputsRing.prelim_aux_times H
  have h0u : (0 : ℝ) ≤ u := by
    have h := hle 0 (m - 1) (Nat.zero_le _) (by omega); rw [hSR.t_zero] at h; exact h.trans hu.1
  have hc := (H.core u ⟨h0u, hu.2⟩).1
  obtain ⟨Eoff, hG, hEoff⟩ := K0d_nbg_G T m t u hu.1 hu.2 hc.fderiv hc.differentiableAt
    (fun i hi ↦
      (H.jets i (by omega) u ⟨(hle i (m - 1) (by omega) (by omega)).trans hu.1, hu.2⟩).diffθ)
    (T.gaugeL Cg m) (hess m hm1 hmk u ⟨hut, hu.2⟩)
  have hEb : ‖Eoff‖ ≤ 3e-5 * T.pl.Aflat (m - 1) :=
    hEoff.trans ((mul_le_mul_of_nonneg_left (nodeOff m hm1 hmk u ⟨hut, hu.2⟩)
      (RInputsRing.lemma65H1_aux_gaugeL_nonneg H m hm1 hmk)).trans (hslot m hm1 hmk))
  have hAf : (T.nbg m t).Aflat = T.pl.Aflat4 m := RInputsRing.lemma65H1_aux_nbgAflat H m hm1 hmk
  have hn : ‖T.pl.xiN m u‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hnpos : 0 < ‖T.pl.xiN m u‖ := norm_pos_iff.2 h0
  set ξ := T.pl.xiN m u
  constructor
  · obtain ⟨hc0, -, htilt⟩ := TowerEstimates.tilt_geometry ξ h0
    have hb : R.b0 u = ξ 0 := by
      change Layer.bCoef R.Xt u = ξ 0
      rw [Layer.bCoef, hxiN]
    have hτ : T.pl.tauTilt m u = T.pl.phiAng m u - Real.pi / 2 := htilt hφ
    have hφ' : T.pl.phiAng m u = T.pl.tauTilt m u + Real.pi / 2 := by rw [hτ]; ring
    have hcos : Real.cos (T.pl.phiAng m u) = -Real.sin (T.pl.tauTilt m u) := by
      rw [hφ', Real.cos_add_pi_div_two]
    have hb' : R.b0 u = -(‖ξ‖ * Real.sin (T.pl.tauTilt m u)) := by
      rw [hb, hc0]
      change ‖ξ‖ * Real.cos (T.pl.phiAng m u) = _
      rw [hcos, mul_neg]
    rw [hb', abs_neg, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (norm_nonneg _)
  · have ha : R.a0 u = -(inner ℝ (Layer.perp ξ) ((T.nbg m t).G u)) / (‖ξ‖ ^ 2 * T.pl.Aflat4 m) := by
      change Layer.aCoef (T.nbg m t).toBackground R.Xt u = _
      rw [Layer.aCoef, hxiN]
      change -(inner ℝ (Layer.perp ξ) ((T.nbg m t).G u)) / (‖ξ‖ ^ 2 * (T.nbg m t).Aflat) = _
      rw [hAf]
    have hkey : -(inner ℝ (Layer.perp ξ) (TowerEstimates.TowerData.GM T.pl m u)) =
        ‖ξ‖ * ∑ i ∈ Finset.range m,
          T.pl.Agrad i u * Tower.det2 (Tower.unitVec ξ) (Tower.unitVec (T.pl.xi i u)) := by
      simp only [TowerEstimates.TowerData.GM, TowerEstimates.TowerData.ThetaS]
      rw [inner_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him := Finset.mem_range.1 hi
      rw [inner_smul_right, Tower.frame2D_facts_aux_inner_perp_left,
          TowerEstimates.TowerData.det2_eq_norm_mul_det2_unitVec,
        Tower.TowerData.Agrad, abs_of_neg (hΘ i him)]
      ring
    have hsplit : inner ℝ (Layer.perp ξ) ((T.nbg m t).G u) =
        inner ℝ (Layer.perp ξ) (TowerEstimates.TowerData.GM T.pl m u) +
          inner ℝ (Layer.perp ξ) (T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u + Eoff) := by
      rw [← inner_add_right, hG]; congr 1; abel
    set S := ∑ i ∈ Finset.range m,
        T.pl.Agrad i u * Tower.det2 (Tower.unitVec ξ) (Tower.unitVec (T.pl.xi i u))
    set E := inner ℝ (Layer.perp ξ) (T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u + Eoff)
    have hA0 : T.pl.Aflat4 m ≠ 0 := hA4.ne'
    have hdiff : R.a0 u - S / (‖ξ‖ * T.pl.Aflat4 m) = -E / (‖ξ‖ ^ 2 * T.pl.Aflat4 m) := by grind
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : 0 < ‖ξ‖ ^ 2 * T.pl.Aflat4 m)]
    have hnE : ‖T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u + Eoff‖ ≤
        ‖T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u‖ + 3e-5 * T.pl.Aflat (m - 1) :=
      (norm_add_le _ _).trans (by linarith)
    calc |E| / (‖ξ‖ ^ 2 * T.pl.Aflat4 m) ≤ ‖Layer.perp ξ‖ * ‖T.pl.Glt m u -
          TowerEstimates.TowerData.GM T.pl m u +
          Eoff‖ / (‖ξ‖ ^ 2 * T.pl.Aflat4 m) :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)
      _ = ‖T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u + Eoff‖ / (‖ξ‖ * T.pl.Aflat4 m) := by
          rw [Tower.frame2D_facts_aux_norm_perp]
          field_simp
      _ ≤ (‖T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u‖ + 3e-5 * T.pl.Aflat (m - 1)) /
          (‖ξ‖ * T.pl.Aflat4 m) :=
          div_le_div_of_nonneg_right hnE (by positivity)

/-- After landing `|b₀| ≤ (6.45/ψ₀) |τ_m|` and `|a₀| ≤ 5.58·10⁻⁶`. -/
private theorem RInputsRing.lemma65H1_aux_coefPl {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m)
    (nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hslot : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
        3e-5 * T.pl.Aflat (m - 1)) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t)) (hK : T.IsKinOnRing m t R) :
    ∀ τ ∈ Ico (T.pl.t m) t, |R.b0 τ| ≤ (6.45 / T.pl.psi0 m) * |T.pl.tauTilt m τ| ∧
    |R.a0 τ| ≤ 5.58e-6 := by
  intro τ hτ
  have hSR := H.state.1
  have hκc := (RInputsRing.prelim_aux_kpos H)
  obtain ⟨_, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have hτI : τ ∈ Icc (T.pl.tIn m) t := ⟨htin.trans hτ.1, hτ.2.le⟩
  obtain ⟨hA4lo, hA4up, -, -, -⟩ := (RInputsRing.bg_aflat_sigma_bounds H) m hm1 hmk
  have hA4 : 0 < T.pl.Aflat4 m := lt_of_lt_of_le (by nlinarith) hA4lo
  obtain ⟨hchain, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  obtain ⟨hψm0, hψm1⟩ := (RInputsRing.prelim H).1 m hm1 hmk
  obtain ⟨h0, hφm, hang⟩ := (RInputsRing.orr_aux_angles H) m hmk τ hτ
  have hN : ∀ i, 0 < T.pl.N i := fun i ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl i
  have hΘneg : ∀ i < m, T.pl.Theta i τ < 0 := fun i hi ↦
    ((RInputsRing.feed H) i (by omega) τ ⟨(hle i m hi.le hmk).trans hτ.1, hτ.2.le⟩).1
  obtain ⟨hb, ha⟩ := RInputsRing.lemma65H1_aux_coef0 H hess nodeOff hslot m hm1 hmk R hK τ hτI hτ.1
      h0 (by linarith [hφm.1, Real.pi_pos]) hA4 hΘneg
  obtain ⟨hlow, hupp⟩ := ((RInputsRing.orr H) m hmk).2 (T.pl.t m) ⟨le_rfl, htm⟩ τ ⟨hτ.1, hτ.2.le⟩
  have hW3 := hSR.W3_stretch m hm1 hmk
  have hxidef : ∀ u, ‖T.pl.xi m u‖ = T.pl.N m * ‖T.pl.xiN m u‖ := fun u ↦ by
    unfold Tower.TowerData.xi; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hN m)]
  rw [hxidef, hxidef] at hlow hupp
  have hNm := hN m
  have he1 : Real.exp (0.1231 + 1e-7) ≤ 1.1311 := by cega
  have he2 : (0.999999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1e-6 : ℝ))]
  have hXup : ‖T.pl.xiN m τ‖ * T.pl.psi0 m ≤ 6.45 := by
    have h1 : ‖T.pl.xiN m τ‖ ≤ Real.exp (0.1231 + 1e-7) * ‖T.pl.xiN m (T.pl.t m)‖ := by nlinarith
    nlinarith [hW3.2, norm_nonneg (T.pl.xiN m (T.pl.t m)), Real.exp_pos (0.1231 + 1e-7:ℝ)]
  have hXlo : 3.2 * 0.999999 ≤ ‖T.pl.xiN m τ‖ * T.pl.psi0 m := by
    have h1 : Real.exp (-(1e-6 : ℝ)) * ‖T.pl.xiN m (T.pl.t m)‖ ≤ ‖T.pl.xiN m τ‖ := by
      have h2 : ‖T.pl.xiN m (T.pl.t m)‖ ≤ Real.exp 1e-6 * ‖T.pl.xiN m τ‖ := by nlinarith
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(1e-6 : ℝ))).le
      rw [← mul_assoc, ← Real.exp_add, show (-(1e-6 : ℝ)) + 1e-6 = 0 by norm_num,
          Real.exp_zero, one_mul] at this
      exact this
    nlinarith [hW3.1, norm_nonneg (T.pl.xiN m (T.pl.t m)), Real.exp_pos (-(1e-6 : ℝ))]
  have hX0 : 0 < ‖T.pl.xiN m τ‖ := norm_pos_iff.2 h0
  refine ⟨hb.trans ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hψm0]
    nlinarith [abs_nonneg (T.pl.tauTilt m τ)]
  · have hden : 0 < ‖T.pl.xiN m τ‖ * T.pl.Aflat4 m := mul_pos hX0 hA4
    have hAi : ∀ i, i < m → T.pl.Agrad i τ ≤ Real.exp 0.123 * T.pl.Aflat i := by
      intro i hi
      rcases lt_or_ge τ (T.pl.t k) with h1 | h1
      · exact ((feed_ring_aux_Apast H) i (by omega) τ ⟨(hle i m hi.le hmk).trans hτ.1, h1.le⟩).2
      · have := ((RInputsRing.prelim_aux_carried H) τ ⟨h1, hτ.2⟩ i (by omega)).1.2
        rw [div_le_iff₀ (hSR.Aflat_pos i (by omega))] at this; linarith
    have hmono : ∀ i, i < m → T.pl.Aflat i ≤ T.pl.Aflat (m - 1) := fun i hi ↦ by
      have h := hchain i (m - 1) (by omega) (by omega)
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (n := m - 1 - i),
          hSR.Aflat_pos i (by omega)]
    have hdet : ∀ i, i < m → |Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
        (Tower.unitVec (T.pl.xi i τ))| ≤
        0.3124 * T.pl.psi0 (i + 1) := by
      intro i hi
      obtain ⟨hi0, hφi, hord, hdiff⟩ := hang i hi
      have hu : Tower.unitVec (T.pl.xiN m τ) = Tower.unitVec (T.pl.xi m τ) := by
        unfold Tower.TowerData.xi;
            rw [TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ (hN m)]
      rw [hu, (TowerEstimates.TowerData.logAgrad_rate_bounds_aux_frame T.pl i m τ hi0 h0 hφi hφm).1]
      exact (Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg (by linarith)]; exact hdiff)
    have hsumA : ∑ i ∈ Finset.range m, T.pl.Aflat i * T.pl.psi0 (i + 1) ≤
        1.0446 * (T.pl.Aflat (m - 1) * T.pl.psi0 m) := by
      have hv := (RInputsRing.orr_aux_varpi H) m hm1 hmk
      have hσsq : ∀ i, i ≤ k → T.pl.sigmaFlat i * T.pl.sigmaFlat i = κc * T.pl.Aflat i :=
        fun i hi ↦ by
        unfold Tower.TowerData.sigmaFlat
        exact Real.mul_self_sqrt (mul_nonneg hκc.le (hSR.Aflat_pos i hi).le)
      have h1 : κc * ∑ i ∈ Finset.range m, T.pl.Aflat i * T.pl.psi0 (i + 1) ≤
          T.pl.sigmaFlat (m - 1) * ∑ i ∈ Finset.range m, T.pl.sigmaFlat i * T.pl.psi0 (i + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.1 hi
        have hp := ((RInputsRing.prelim H).1 (i + 1) (by omega) (by omega)).1.le
        have hs := hσmono i (m - 1) (by omega) (by omega)
        have hs0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
        calc κc * (T.pl.Aflat i * T.pl.psi0 (i + 1)) = (T.pl.sigmaFlat i * T.pl.sigmaFlat i) *
              T.pl.psi0 (i + 1) := by
              rw [hσsq i (by omega)]; ring
          _ ≤ (T.pl.sigmaFlat (m - 1) * T.pl.sigmaFlat i) * T.pl.psi0 (i + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hs0) hp
          _ = T.pl.sigmaFlat (m - 1) * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1)) := by ring
      have hσ0 : 0 ≤ T.pl.sigmaFlat (m - 1) := Real.sqrt_nonneg _
      have h2 := mul_le_mul_of_nonneg_left hv hσ0
      have h3 : T.pl.sigmaFlat (m - 1) * (1.0446 * (T.pl.sigmaFlat (m - 1) * T.pl.psi0 m)) =
          κc * (1.0446 * (T.pl.Aflat (m - 1) * T.pl.psi0 m)) := by
        rw [show κc * (1.0446 * (T.pl.Aflat (m - 1) * T.pl.psi0 m)) =
            1.0446 * ((κc * T.pl.Aflat (m - 1)) * T.pl.psi0 m) by ring,
          ← hσsq (m - 1) (by omega)]; ring
      have h4 : κc * ∑ i ∈ Finset.range m, T.pl.Aflat i * T.pl.psi0 (i + 1) ≤
          κc * (1.0446 * (T.pl.Aflat (m - 1) * T.pl.psi0 m)) := by
        linarith
      exact le_of_mul_le_mul_left h4 hκc
    have hM : |∑ i ∈ Finset.range m,
        T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ)) (Tower.unitVec (T.pl.xi i τ))| ≤
        Real.exp 0.123 * 0.3124 * (1.0446 * (T.pl.Aflat (m - 1) * T.pl.psi0 m)) := by
      calc |∑ i ∈ Finset.range m,
            T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
              (Tower.unitVec (T.pl.xi i τ))|
          ≤ ∑ i ∈ Finset.range m, |T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
            (Tower.unitVec (T.pl.xi i τ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range m, Real.exp 0.123 * 0.3124 * (T.pl.Aflat i * T.pl.psi0 (i + 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := Finset.mem_range.1 hi
            rw [abs_mul, abs_of_nonneg (by unfold Tower.TowerData.Agrad; positivity)]
            calc T.pl.Agrad i τ * |Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
                  (Tower.unitVec (T.pl.xi i τ))|
                ≤ (Real.exp 0.123 * T.pl.Aflat i) * (0.3124 * T.pl.psi0 (i + 1)) :=
                  mul_le_mul (hAi i hi') (hdet i hi') (abs_nonneg _)
                    (mul_nonneg (Real.exp_pos _).le (hSR.Aflat_pos i (by omega)).le)
              _ = Real.exp 0.123 * 0.3124 * (T.pl.Aflat i * T.pl.psi0 (i + 1)) := by ring
        _ = Real.exp 0.123 * 0.3124 * ∑ i ∈ Finset.range m, T.pl.Aflat i * T.pl.psi0 (i + 1) := by
          rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * 0.3124 * (1.0446 * (T.pl.Aflat (m - 1) * T.pl.psi0 m)) :=
            mul_le_mul_of_nonneg_left hsumA (by positivity)
    have hjets : ∀ i < m, SiteJetBoundsRing T (T.epsJRing Cε) i τ := fun i hi ↦
      H.jets i (by omega) τ ⟨(hle i m hi.le hmk).trans hτ.1, hτ.2.le⟩
    have heps : ∀ i < m, 0 ≤ T.epsJRing Cε i :=
      fun i hi ↦ (RInputsRing.epsJRing_nonneg_sum_le H H.eps0.2.1).1 i (by omega)
    obtain ⟨_, hε2⟩ := (RInputsRing.epsJRing_nonneg_sum_le H H.eps0.2.1).2 m (by omega)
    have hG :=
      (K13_siteErr_le_ring T (T.epsJRing Cε) m τ (Real.exp 0.123 * T.pl.Aflat (m - 1)) hjets heps
      (fun i hi ↦ hσmono i (m - 1) (by omega) (by omega))
      (fun i hi ↦ (hAi i hi).trans (mul_le_mul_of_nonneg_left (hmono i hi) (Real.exp_pos _).le))).2
    have hE : ‖T.pl.Glt m τ - TowerEstimates.TowerData.GM T.pl m τ‖ ≤
        Real.exp 0.123 * (2.944e-8 * T.pl.Aflat (m - 1)) := by
      refine hG.trans ?_
      have : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m ≤ 2.944e-8 := by nlinarith
      have h := mul_le_mul_of_nonneg_right this (mul_nonneg (Real.exp_pos (0.123 : ℝ)).le hAf1.le)
      calc 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * (Real.exp 0.123 * T.pl.Aflat (m - 1)) ≤
            2.944e-8 * (Real.exp 0.123 * T.pl.Aflat (m - 1)) := h
        _ = Real.exp 0.123 * (2.944e-8 * T.pl.Aflat (m - 1)) := mul_left_comm _ _ _
    have h1 : |R.a0 τ| * (‖T.pl.xiN m τ‖ * T.pl.Aflat4 m) ≤
        (‖T.pl.Glt m τ - TowerEstimates.TowerData.GM T.pl m τ‖ + 3e-5 * T.pl.Aflat (m - 1)) +
        |∑ i ∈ Finset.range m, T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
          (Tower.unitVec (T.pl.xi i τ))| := by
      set M := ∑ i ∈ Finset.range m,
          T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ)) (Tower.unitVec (T.pl.xi i τ))
      set den := ‖T.pl.xiN m τ‖ * T.pl.Aflat4 m
      have h2 : |R.a0 τ| ≤ |M / den| +
          (‖T.pl.Glt m τ - TowerEstimates.TowerData.GM T.pl m τ‖ + 3e-5 * T.pl.Aflat (m - 1)) /
            den := by
        have := abs_sub_abs_le_abs_sub (R.a0 τ) (M / den); linarith
      rw [abs_div, abs_of_pos hden] at h2
      have := mul_le_mul_of_nonneg_right h2 hden.le
      rw [add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne'] at this
      linarith
    have he3 : Real.exp 0.123 ≤ 1.1310 := by cega
    have hdenlo : 3.2 * 0.999999 * ((1 - 3.4e-8) * T.pl.Aflat (m - 1)) ≤
        (‖T.pl.xiN m τ‖ * T.pl.Aflat4 m) * T.pl.psi0 m := by
      have := mul_le_mul hXlo hA4lo (mul_nonneg (by norm_num) hAf1.le)
          (mul_nonneg (norm_nonneg _) hψm0.le)
      calc 3.2 * 0.999999 * ((1 - 3.4e-8) * T.pl.Aflat (m - 1)) ≤
            ‖T.pl.xiN m τ‖ * T.pl.psi0 m * T.pl.Aflat4 m := this
        _ = (‖T.pl.xiN m τ‖ * T.pl.Aflat4 m) * T.pl.psi0 m := by ring
    have ha0 := abs_nonneg (R.a0 τ)
    have hAψ : 0 ≤ T.pl.Aflat (m - 1) * (2.944e-8 + 0.3124 * 1.0446 * T.pl.psi0 m) := by positivity
    have hnum : (‖T.pl.Glt m τ - TowerEstimates.TowerData.GM T.pl m τ‖ +
        3e-5 * T.pl.Aflat (m - 1)) +
        |∑ i ∈ Finset.range m, T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
          (Tower.unitVec (T.pl.xi i τ))| ≤
        1.1310 * (T.pl.Aflat (m - 1) * (2.944e-8 + 0.3124 * 1.0446 * T.pl.psi0 m)) +
          3e-5 * T.pl.Aflat (m - 1) := by
      suffices h' : ‖T.pl.Glt m τ - TowerEstimates.TowerData.GM T.pl m τ‖ +
          |∑ i ∈ Finset.range m, T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
            (Tower.unitVec (T.pl.xi i τ))| ≤
          1.1310 * (T.pl.Aflat (m - 1) * (2.944e-8 + 0.3124 * 1.0446 * T.pl.psi0 m)) by linarith
      have h := add_le_add hE hM
      have heq : Real.exp 0.123 * (2.944e-8 * T.pl.Aflat (m - 1)) +
          Real.exp 0.123 * 0.3124 * (1.0446 * (T.pl.Aflat (m - 1) * T.pl.psi0 m)) =
          Real.exp 0.123 * (T.pl.Aflat (m - 1) * (2.944e-8 + 0.3124 * 1.0446 * T.pl.psi0 m)) := by
            ring
      rw [heq] at h
      exact h.trans (mul_le_mul_of_nonneg_right he3 hAψ)
    set X := ‖T.pl.xiN m τ‖ * T.pl.Aflat4 m
    set NUM := (‖T.pl.Glt m τ - TowerEstimates.TowerData.GM T.pl m τ‖ + 3e-5 * T.pl.Aflat (m - 1)) +
        |∑ i ∈ Finset.range m, T.pl.Agrad i τ * Tower.det2 (Tower.unitVec (T.pl.xiN m τ))
          (Tower.unitVec (T.pl.xi i τ))| with hNUMdef
    set A := T.pl.Aflat (m - 1)
    set P := T.pl.psi0 m
    set Dn := 3.2 * 0.999999 * ((1 - 3.4e-8) * A) with hDdef
    have hf1 : |R.a0 τ| * Dn ≤ |R.a0 τ| * (X * P) := mul_le_mul_of_nonneg_left hdenlo ha0
    have hf3 : (|R.a0 τ| * X) * P ≤ NUM * P := mul_le_mul_of_nonneg_right h1 hψm0.le
    have hf4 : NUM * P ≤ (1.1310 * (A * (2.944e-8 + 0.3124 * 1.0446 * P)) + 3e-5 * A) * P :=
      mul_le_mul_of_nonneg_right hnum hψm0.le
    have hfin : |R.a0 τ| * Dn ≤
        (1.1310 * (A * (2.944e-8 + 0.3124 * 1.0446 * P)) + 3e-5 * A) * P := by
      linarith
    by_contra hc
    push Not at hc
    have hpos : 0 < Dn := by rw [hDdef]; nlinarith only [hAf1]
    have h5 : 5.58e-6 * Dn < |R.a0 τ| * Dn := mul_lt_mul_of_pos_right hc hpos
    have hAψ1 : A * P ≤ A * 0.0069 := mul_le_mul_of_nonneg_left hψm1 hAf1.le
    have hAψ2 : A * P * P ≤ A * P * 0.0069 :=
      mul_le_mul_of_nonneg_left hψm1 (mul_nonneg hAf1.le hψm0.le)
    have h6 : 5.58e-6 * Dn < (1.1310 * (A * (2.944e-8 + 0.3124 * 1.0446 * P)) + 3e-5 * A) * P :=
      h5.trans_le hfin
    rw [hDdef] at h6
    nlinarith only [h6, hAψ1, hAψ2, hAf1, hψm0]

/-- For a dressed recipe, after landing `|b_c| ≤ (6.46/ψ₀) |τ_m|` and `|a_c| ≤ 5.6·10⁻⁶`. -/
private theorem RInputsRing.abs_kin_coef_le {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m)
    (nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hslot : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
        3e-5 * T.pl.Aflat (m - 1)) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t)) (hK : T.IsKinOnRing m t R)
    (hd : Layer.DressHyp R εring) :
    ∀ τ ∈ Ico (T.pl.t m) t, |R.bc τ| ≤ (6.46 / T.pl.psi0 m) * |T.pl.tauTilt m τ| ∧
    |R.ac τ| ≤ 5.6e-6 := by
  intro τ hτ
  obtain ⟨_, hle, _, _⟩ := RInputsRing.prelim_aux_times H
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have hτI : τ ∈ Icc (T.pl.tIn m) t := ⟨htin.trans hτ.1, hτ.2.le⟩
  have hτB : τ ∈ Icc (T.nbg m t).tIn (T.nbg m t).τ := hτI
  obtain ⟨hb0, ha0⟩ := RInputsRing.lemma65H1_aux_coefPl H hess nodeOff hslot m hm1 hmk R hK τ hτ
  obtain ⟨εa, hεa, hae⟩ := hd.dress_a τ hτB
  obtain ⟨εb, hεb, hbe⟩ := hd.dress_b τ hτB
  obtain ⟨hε0, hε1⟩ := H.εring_le
  obtain ⟨hψm0, -⟩ := (RInputsRing.prelim H).1 m hm1 hmk
  have h0 : T.pl.xiN m τ ≠ 0 := (RInputsRing.orr_aux_angles H m hmk τ hτ).1
  have hxiR : R.xiN τ ≠ 0 := by
    have h := hK.xiN_eq τ hτI
    rw [← h]; exact h0
  obtain ⟨hA4lo, -, -, -, hAf4⟩ := RInputsRing.bg_aflat_sigma_bounds H m hm1 hmk
  have hA : 0 < (T.nbg m t).Aflat := by
    rw [hAf4]; have := H.state.1.Aflat_pos (m - 1) (by omega); nlinarith
  have hN : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have himu :=
    (dressed_site_coefficients T m t εring R hd (RInputsRing.prelim_aux_kpos H) hA hN τ hτI hxiR).1
  have hμ1 : (T.nbg m t).imu τ ≤ 1e-7 := (abs_le.1 himu).2
  have hμ2 : -(T.nbg m t).imu τ ≤ 1e-7 := by linarith [(abs_le.1 himu).1]
  have hexp : Real.exp (1e-7 : ℝ) ≤ 1.0000002 := by cega
  have he1 : Real.exp ((T.nbg m t).imu τ) ≤ 1.0000002 := (Real.exp_le_exp.2 hμ1).trans hexp
  have he2 : Real.exp (-(T.nbg m t).imu τ) ≤ 1.0000002 := (Real.exp_le_exp.2 hμ2).trans hexp
  have h1a : |1 + εa| ≤ 1 + εring := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have h1b : |1 + εb| ≤ 1 + εring := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hbc : |R.bc τ| = |R.b0 τ| * |1 + εb| * Real.exp (-(T.nbg m t).imu τ) := by
    change |R.bd τ * Real.exp (-(T.nbg m t).imu τ)| = _
    have : R.bd τ = R.b τ := rfl
    rw [this, hbe, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hac : |R.ac τ| = |R.a0 τ| * |1 + εa| * Real.exp ((T.nbg m t).imu τ) := by
    change |R.ad τ * Real.exp ((T.nbg m t).imu τ)| = _
    have : R.ad τ = R.a τ := rfl
    rw [this, hae, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  constructor
  · rw [hbc]
    have hq : 0 ≤ |T.pl.tauTilt m τ| / T.pl.psi0 m := div_nonneg (abs_nonneg _) hψm0.le
    have hb0' : |R.b0 τ| ≤ 6.45 * (|T.pl.tauTilt m τ| / T.pl.psi0 m) := by grind
    calc |R.b0 τ| * |1 + εb| * Real.exp (-(T.nbg m t).imu τ)
        ≤ (6.45 * (|T.pl.tauTilt m τ| / T.pl.psi0 m)) * (1 + εring) * 1.0000002 := by
          gcongr
      _ ≤ 6.46 * (|T.pl.tauTilt m τ| / T.pl.psi0 m) := by nlinarith
      _ = 6.46 / T.pl.psi0 m * |T.pl.tauTilt m τ| := by ring
  · rw [hac]
    calc |R.a0 τ| * |1 + εa| * Real.exp ((T.nbg m t).imu τ) ≤
          5.58e-6 * (1 + εring) * 1.0000002 := by gcongr
      _ ≤ 5.6e-6 := by nlinarith

/-- The integrated coefficient `σ ∫ |a_c|` of layer `m` after landing is at most `1.81·10⁻⁴`. -/
private theorem RInputsRing.sigma_integral_abs_a_le {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m)
    (nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hslot : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
        3e-5 * T.pl.Aflat (m - 1)) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t)) (hK : T.IsKinOnRing m t R)
    (hd : Layer.DressHyp R εring)
    (hac : ContinuousOn R.ac (Icc (T.pl.tIn m) t)) :
    (T.nbg m t).sigma κc * ∫ τ in (T.pl.t m)..t, |R.ac τ| ≤ 1.81e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.ac τ|) MeasureTheory.volume (T.pl.t m) t := by
  obtain ⟨_, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  obtain ⟨-, -, _, hσup, -⟩ := (RInputsRing.bg_aflat_sigma_bounds H) m hm1 hmk
  obtain ⟨-, hσ1, -, -, -, hlife, -⟩ := (RInputsRing.sigmaFlat_rho_bounds H) m hm1 hmk
  have hcoef := (RInputsRing.abs_kin_coef_le H hess nodeOff hslot) m hm1 hmk R hK hd
  obtain ⟨hI, h0, hii⟩ := TowerEstimates.TowerData.RInputs.integral_abs_le_mul_of_abs_le R.ac
      (T.pl.tIn m) t (T.pl.t m) t t
      5.6e-6 hac htin htm le_rfl le_rfl
    (fun τ hτ hτt ↦ (hcoef τ ⟨hτ.1, hτt⟩).2)
  refine ⟨?_, hii⟩
  calc (T.nbg m t).sigma κc * ∫ τ in (T.pl.t m)..t, |R.ac τ| ≤
        (1.0000001 * T.pl.sigmaFlat (m - 1)) * (5.6e-6 * (t - T.pl.t m)) :=
        mul_le_mul hσup hI h0 (by positivity)
    _ = 1.0000001 * 5.6e-6 * (T.pl.sigmaFlat (m - 1) * (t - T.pl.t m)) := by ring
    _ ≤ 1.81e-4 := by nlinarith

/-- For the current layer `k`, `σ ∫ |b_c|` after landing is at most `5·10⁻⁴`. -/
private theorem RInputsRing.sigma_integral_abs_b_le_newest {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m)
    (nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hslot : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
        3e-5 * T.pl.Aflat (m - 1))
    (R : Layer.NodeRecipeKin κc (T.pl.P k).M (T.nbg k t)) (hK : T.IsKinOnRing k t R)
    (hd : Layer.DressHyp R εring)
    (hbc : ContinuousOn R.bc (Icc (T.pl.tIn k) t)) :
    (T.nbg k t).sigma κc * ∫ τ in (T.pl.t k)..t, |R.bc τ| ≤ 5e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.bc τ|) MeasureTheory.volume (T.pl.t k) t := by
  have hk := H.hk
  obtain ⟨ht, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  have htin : T.pl.tIn k ≤ T.pl.t k := hle (k - 1) k (by omega) le_rfl
  obtain ⟨-, -, _, hσup, -⟩ := (RInputsRing.bg_aflat_sigma_bounds H) k hk le_rfl
  obtain ⟨hσk, _, hσrel, hx, hr0, -, -⟩ := (RInputsRing.sigmaFlat_rho_bounds H) k hk le_rfl
  obtain ⟨hψk0, _⟩ := (RInputsRing.prelim H).1 k hk le_rfl
  have hcoef := (RInputsRing.abs_kin_coef_le H hess nodeOff hslot) k hk le_rfl R hK hd
  obtain ⟨-, -, -, -, hmain⟩ := (RInputsRing.prelim H)
  set ms := T.pl.manStart (k + 1)
  have hms : T.pl.t k < ms := by
    have := H.run.2.2.2.2.1; rw [← ht k le_rfl] at this; exact this
  have hzero : ∀ τ ∈ Icc (T.pl.t k) t, τ < t → τ ≤ ms → |R.bc τ| ≤ 0 := by
    intro τ hτ hτt hτms
    obtain ⟨-, hwin, -⟩ := hmain τ ⟨hτ.1, hτt⟩
    have := (hcoef τ ⟨hτ.1, hτt⟩).1
    rw [hwin hτms, abs_zero, mul_zero] at this
    exact this
  have hσ'B : (T.nbg k t).sigma κc ≤
      1.0000001 * (T.pl.sigmaFlat k * T.pl.rho k ^ (-(1 / 2 : ℝ))) := by rw [← hσrel]; exact hσup
  rcases lt_or_ge t ms with htms | htms
  · obtain ⟨hI, h0, hii⟩ :=
      TowerEstimates.TowerData.RInputs.integral_abs_le_mul_of_abs_le R.bc
          (T.pl.tIn k) t (T.pl.t k) t
        t 0 hbc htin htk le_rfl le_rfl
      (fun τ hτ hτt ↦ hzero τ hτ hτt (hτ.2.trans htms.le))
    refine ⟨?_, hii⟩
    have : ∫ τ in (T.pl.t k)..t, |R.bc τ| = 0 := le_antisymm (by linarith) h0
    rw [this, mul_zero]; norm_num
  · obtain ⟨-, -, hψ1pos, -⟩ := (RInputsRing.durations H).2.2.2.1 htms
    set B1 := 6.46 / T.pl.psi0 k * (1.35 * T.pl.psi0 (k + 1)) with hB1
    obtain ⟨hI1, h01, hii1⟩ :=
      TowerEstimates.TowerData.RInputs.integral_abs_le_mul_of_abs_le R.bc (T.pl.tIn k) t (T.pl.t k)
        ms t 0 hbc htin
          hms.le htms htms
      (fun τ hτ hτt ↦ hzero τ ⟨hτ.1, hτ.2.trans htms⟩ hτt hτ.2)
    obtain ⟨hI2, h02, hii2⟩ :=
      TowerEstimates.TowerData.RInputs.integral_abs_le_mul_of_abs_le R.bc (T.pl.tIn k)
        t ms t t B1 hbc
          (htin.trans hms.le) htms le_rfl
      le_rfl (fun τ hτ hτt ↦ by
        have h1 := (hcoef τ ⟨hms.le.trans hτ.1, hτt⟩).1
        have h2 := (H.cls.excursion τ ⟨hms.le.trans hτ.1, hτ.2⟩).2 hτ.1
        rw [hB1]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have hsplit : ∫ τ in (T.pl.t k)..t, |R.bc τ| = (∫ τ in (T.pl.t k)..ms, |R.bc τ|) +
        ∫ τ in ms..t, |R.bc τ| :=
      (intervalIntegral.integral_add_adjacent_intervals hii1 hii2).symm
    refine ⟨?_, hii1.trans hii2⟩
    rw [hsplit]
    have hlen : T.pl.psi0 (k + 1) * T.pl.sigmaFlat k * (t - ms) ≤ 3.8 := by
      have := H.cls.elapsed.2 htms; nlinarith
    have hrψ : T.pl.rho k ^ (-(1 / 2 : ℝ)) / T.pl.psi0 k ≤ 8.8e-6 := by
      rw [div_le_iff₀ hψk0]; exact hx
    have hint : (∫ τ in (T.pl.t k)..ms, |R.bc τ|) + ∫ τ in ms..t, |R.bc τ| ≤ B1 * (t - ms) := by
      nlinarith
    have hint0 : 0 ≤ (∫ τ in (T.pl.t k)..ms, |R.bc τ|) + ∫ τ in ms..t, |R.bc τ| := by linarith
    calc (T.nbg k t).sigma κc * ((∫ τ in (T.pl.t k)..ms, |R.bc τ|) + ∫ τ in ms..t, |R.bc τ|)
        ≤ (1.0000001 * (T.pl.sigmaFlat k * T.pl.rho k ^ (-(1 / 2 : ℝ)))) * (B1 * (t - ms)) :=
          mul_le_mul hσ'B hint hint0 (by positivity)
      _ = 1.0000001 * 6.46 * 1.35 * (T.pl.rho k ^ (-(1 / 2 : ℝ)) / T.pl.psi0 k) *
            (T.pl.psi0 (k + 1) * T.pl.sigmaFlat k * (t - ms)) := by ring
      _ ≤ 1.0000001 * 6.46 * 1.35 * 8.8e-6 * 3.8 := by
          have h1 : 0 ≤ T.pl.psi0 (k + 1) * T.pl.sigmaFlat k * (t - ms) := by positivity
          calc _ ≤ 1.0000001 * 6.46 * 1.35 * 8.8e-6 *
                (T.pl.psi0 (k + 1) * T.pl.sigmaFlat k * (t - ms)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrψ (by norm_num)) h1
            _ ≤ _ := mul_le_mul_of_nonneg_left hlen (by norm_num)
      _ ≤ 5e-4 := by norm_num

/-- For a finished layer `m`, `σ ∫ |b_c|` after landing is at most `5·10⁻⁴`. -/
private theorem RInputsRing.sigma_integral_abs_b_le_older {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m)
    (nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hslot : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤
        3e-5 * T.pl.Aflat (m - 1)) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 1 ≤ k)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t)) (hK : T.IsKinOnRing m t R)
    (hd : Layer.DressHyp R εring)
    (hbc : ContinuousOn R.bc (Icc (T.pl.tIn m) t)) :
    (T.nbg m t).sigma κc * ∫ τ in (T.pl.t m)..t, |R.bc τ| ≤ 5e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.bc τ|) MeasureTheory.volume (T.pl.t m) t := by
  have hSR := H.state.1
  have hmk : m ≤ k := by omega
  have hmk : m ≤ k := by omega
  obtain ⟨_, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm1 : T.pl.t (m + 1) ≤ t := (hle (m + 1) k hm2 le_rfl).trans htk
  obtain ⟨-, -, _, hσup, -⟩ := (RInputsRing.bg_aflat_sigma_bounds H) m hm1 hmk
  obtain ⟨hσm, hσ1, hσrel, hx, hr0, -, htail⟩ := (RInputsRing.sigmaFlat_rho_bounds H) m hm1 hmk
  obtain ⟨hE, hF, hdec, htails, _⟩ := (RInputsRing.prelim H)
  obtain ⟨hψm0, hψm1⟩ := hE m hm1 hmk
  obtain ⟨hψ10, hψ11⟩ := hE (m + 1) (by omega) hm2
  have hcoef := (RInputsRing.abs_kin_coef_le H hess nodeOff hslot) m hm1 hmk R hK hd
  set ms := T.pl.manStart (m + 1)
  obtain ⟨hms1, hms2⟩ := hSR.man_mem (m + 1) (by omega) hm2
  simp only [Nat.add_sub_cancel] at hms1
  have hLT := hSR.lever_tilt m hm2
  have habd : ∀ τ, T.pl.t (m + 1) ≤ τ → τ < t → |T.pl.tauTilt m τ| ≤
      0.3121 * T.pl.psi0 (m + 1) := by
    intro τ h1 h2
    rcases lt_or_ge τ (T.pl.t k) with hτk | hτk
    · obtain ⟨hidx, -, hpast, hfanP⟩ := (RInputsRing.past H)
      obtain ⟨j, hj1, hj2, hsj⟩ := hidx (m + 1) τ hm2 ⟨h1, hτk⟩
      obtain ⟨-, hτj, hang, hlow⟩ := hfanP j hj2 τ hsj
      obtain ⟨-, -, hsum⟩ := hang m (by omega)
      have hpos : 0 ≤ T.pl.tauTilt m τ := by
        have := hlow m (by omega); have := (hE j (by omega) (by omega)).1; nlinarith
      rw [abs_of_nonneg hpos, hsum]
      have hτj' := (abs_le.1 hτj).2
      have hδ : ∑ l ∈ Finset.Ico m j, T.pl.delta l τ ≤ 0.3111 * ∑ l ∈ Finset.Ico m j,
          T.pl.psi0 (l + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl ↦ ?_
        obtain ⟨_, hl2⟩ := Finset.mem_Ico.1 hl
        exact (hpast l (by omega) τ
            ⟨(hle (l + 1) j (by omega) (by omega)).trans hsj.1, hτk.le⟩).2.2.2.2.2
      have hsub : ∑ l ∈ Finset.Ico m j, T.pl.psi0 (l + 1) ≤ ∑ l ∈ Finset.Ico m k,
          T.pl.psi0 (l + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
          (fun l hl _ ↦ (hE (l + 1) (by omega) (by have := (Finset.mem_Ico.1 hl).2; omega)).1.le)
      have ht1 := htails m hm2
      have hj3 : T.pl.psi0 (j + 1) ≤ 4.9e-4 * T.pl.psi0 (m + 1) := by
        have := hF j (by omega) hj2
        have := hdec (m + 1) j (by omega) hj1 (by omega)
        nlinarith [(hE j (by omega) (by omega)).1]
      nlinarith
    · obtain ⟨-, htu, htl, -, -⟩ := (RInputsRing.prelim_aux_carried H) τ ⟨hτk, h2⟩ m hm2
      rw [abs_of_nonneg (htl hm1)]; nlinarith
  set B1 := 6.46 / T.pl.psi0 m * (1.35 * T.pl.psi0 (m + 1)) with hB1
  set B2 := 6.46 / T.pl.psi0 m * (0.3121 * T.pl.psi0 (m + 1)) with hB2
  obtain ⟨hI1, h01, hii1⟩ :=
    TowerEstimates.TowerData.RInputs.integral_abs_le_mul_of_abs_le R.bc (T.pl.tIn m) t (T.pl.t m) ms
      t 0 hbc htin hms1.le
    (hms2.le.trans htm1) (hms2.le.trans htm1) (fun τ hτ hτt ↦ by
      have h1 := (hcoef τ ⟨hτ.1, hτt⟩).1
      rw [(hLT τ ⟨hτ.1, hτ.2.trans hms2.le⟩).1 hτ.2, abs_zero, mul_zero] at h1
      exact h1)
  obtain ⟨hI2, h02, hii2⟩ :=
    TowerEstimates.TowerData.RInputs.integral_abs_le_mul_of_abs_le R.bc (T.pl.tIn m) t ms
      (T.pl.t (m + 1)) t B1 hbc
        (htin.trans hms1.le)
    hms2.le htm1 htm1 (fun τ hτ hτt ↦ by
      have h1 := (hcoef τ ⟨hms1.le.trans hτ.1, hτt⟩).1
      have h2 := (hLT τ ⟨hms1.le.trans hτ.1, hτ.2⟩).2 hτ.1
      rw [hB1]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  obtain ⟨hI3, h03, hii3⟩ :=
    TowerEstimates.TowerData.RInputs.integral_abs_le_mul_of_abs_le R.bc (T.pl.tIn m) t
      (T.pl.t (m + 1)) t t B2 hbc
    (htin.trans (hms1.le.trans hms2.le)) htm1 le_rfl le_rfl (fun τ hτ hτt ↦ by
      have h1 := (hcoef τ ⟨(hms1.le.trans hms2.le).trans hτ.1, hτt⟩).1
      rw [hB2]; exact h1.trans (mul_le_mul_of_nonneg_left (habd τ hτ.1 hτt) (by positivity)))
  have hsplit : ∫ τ in (T.pl.t m)..t, |R.bc τ| =
      (∫ τ in (T.pl.t m)..ms, |R.bc τ|) + (∫ τ in ms..(T.pl.t (m + 1)), |R.bc τ|) +
        ∫ τ in (T.pl.t (m + 1))..t, |R.bc τ| := by
    rw [intervalIntegral.integral_add_adjacent_intervals hii1 hii2,
      intervalIntegral.integral_add_adjacent_intervals (hii1.trans hii2) hii3]
  refine ⟨?_, (hii1.trans hii2).trans hii3⟩
  rw [hsplit]
  have hlen2 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m * (T.pl.t (m + 1) - ms) ≤ 3.8 := by
    have h := hSR.man_dur m hm1 hm2
    have hp : 0 < T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := mul_pos hψ10 hσm
    rw [le_div_iff₀ hp] at h; linarith
  have hlen3 := htail hm2
  have hrψ : T.pl.rho m ^ (-(1 / 2 : ℝ)) / T.pl.psi0 m ≤ 8.8e-6 := by
    rw [div_le_iff₀ hψm0]; exact hx
  have hσ'B : (T.nbg m t).sigma κc ≤
      1.0000001 * (T.pl.sigmaFlat m * T.pl.rho m ^ (-(1 / 2 : ℝ))) := by rw [← hσrel]; exact hσup
  have hP2 : (T.nbg m t).sigma κc * ∫ τ in ms..(T.pl.t (m + 1)), |R.bc τ| ≤
      1.0000001 * 6.46 * 1.35 * 8.8e-6 * 3.8 := by
    calc (T.nbg m t).sigma κc * ∫ τ in ms..(T.pl.t (m + 1)), |R.bc τ|
        ≤ (1.0000001 * (T.pl.sigmaFlat m * T.pl.rho m ^ (-(1 / 2 : ℝ)))) *
          (B1 * (T.pl.t (m + 1) - ms)) :=
          mul_le_mul hσ'B hI2 h02 (by positivity)
      _ = 1.0000001 * 6.46 * 1.35 * (T.pl.rho m ^ (-(1 / 2 : ℝ)) / T.pl.psi0 m) *
            (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m * (T.pl.t (m + 1) - ms)) := by
              rw [hB1]; field_simp
      _ ≤ 1.0000001 * 6.46 * 1.35 * 8.8e-6 * 3.8 := by
          have h1 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m * (T.pl.t (m + 1) - ms) :=
            mul_nonneg (mul_nonneg hψ10.le hσm.le) (by linarith)
          calc _ ≤ 1.0000001 * 6.46 * 1.35 * 8.8e-6 *
                (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m * (T.pl.t (m + 1) - ms)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrψ (by norm_num)) h1
            _ ≤ _ := mul_le_mul_of_nonneg_left hlen2 (by norm_num)
  have hP3 : (T.nbg m t).sigma κc * ∫ τ in (T.pl.t (m + 1))..t, |R.bc τ| ≤
      1.0000001 * 6.46 * 0.3121 * 0.0069 * 1.203 * 8.8e-6 := by
    have hσ'' : (T.nbg m t).sigma κc ≤ 1.0000001 * T.pl.sigmaFlat (m - 1) := hσup
    calc (T.nbg m t).sigma κc * ∫ τ in (T.pl.t (m + 1))..t, |R.bc τ|
        ≤ (1.0000001 * T.pl.sigmaFlat (m - 1)) * (B2 * (t - T.pl.t (m + 1))) :=
          mul_le_mul hσ'' hI3 h03 (by positivity)
      _ = 1.0000001 * 6.46 * 0.3121 * T.pl.psi0 (m + 1) *
          ((T.pl.sigmaFlat (m - 1) * (t - T.pl.t (m + 1))) / T.pl.psi0 m) := by
          ring
      _ ≤ 1.0000001 * 6.46 * 0.3121 * 0.0069 * (1.203 * 8.8e-6) := by
          have h1 : (T.pl.sigmaFlat (m - 1) * (t - T.pl.t (m + 1))) / T.pl.psi0 m ≤
              1.203 * 8.8e-6 := by
            rw [div_le_iff₀ hψm0]
            calc T.pl.sigmaFlat (m - 1) * (t - T.pl.t (m + 1)) ≤
                  1.203 * T.pl.rho m ^ (-(1 / 2 : ℝ)) := hlen3
              _ ≤ 1.203 * (8.8e-6 * T.pl.psi0 m) := mul_le_mul_of_nonneg_left hx (by norm_num)
              _ = _ := by ring
          have h2 : 0 ≤ (T.pl.sigmaFlat (m - 1) * (t - T.pl.t (m + 1))) / T.pl.psi0 m :=
            div_nonneg (mul_nonneg hσ1 (by linarith)) hψm0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hψ11 (by norm_num)) h1 h2 (by norm_num)
      _ = _ := by ring
  have hP1 : (T.nbg m t).sigma κc * ∫ τ in (T.pl.t m)..ms, |R.bc τ| ≤ 0 := by
    have : ∫ τ in (T.pl.t m)..ms, |R.bc τ| = 0 := le_antisymm (by linarith) h01
    rw [this, mul_zero]
  have : (T.nbg m t).sigma κc *
      ((∫ τ in (T.pl.t m)..ms, |R.bc τ|) + (∫ τ in ms..(T.pl.t (m + 1)), |R.bc τ|) +
      ∫ τ in (T.pl.t (m + 1))..t, |R.bc τ|) =
        (T.nbg m t).sigma κc * (∫ τ in (T.pl.t m)..ms, |R.bc τ|) +
      (T.nbg m t).sigma κc * (∫ τ in ms..(T.pl.t (m + 1)), |R.bc τ|) + (T.nbg m t).sigma κc *
        ∫ τ in (T.pl.t (m + 1))..t, |R.bc τ| := by
    ring
  rw [this]
  linarith

/-- Perturbation of the identity for an amplitude propagator: with `σ ∫|b| ≤ k₁`, `σ ∫|a| ≤ k₂` and
`k₁ k₂ < 1`, `‖R̂(t, s) - Id‖_∞ ≤ (k₁ + k₂ + k₁k₂)/(1 - k₁k₂)`. -/
private theorem RInputsRing.lemma65H1_aux_inf (a b : ℝ → ℝ) (σ t₀ t₁ : ℝ) (hσ : 0 ≤ σ)
    (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    (Rh : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hR : Layer.IsLinPropagator (fun τ ↦ σ • Layer.ampGen (a τ) (b τ)) (Icc t₀ t₁) Rh)
    (s : ℝ) (hs : s ∈ Icc t₀ t₁) (t : ℝ) (ht : t ∈ Icc t₀ t₁) (hst : s ≤ t)
    (k₁ k₂ : ℝ) (hk₁ : σ * ∫ τ in s..t, |b τ| ≤ k₁) (hk₂ : σ * ∫ τ in s..t, |a τ| ≤ k₂)
    (hk : k₁ * k₂ < 1) :
    Tower.infNorm2 (Rh t s - ContinuousLinearMap.id ℝ R2) ≤
      (k₁ + k₂ + k₁ * k₂) / (1 - k₁ * k₂) := by
  set J := Icc t₀ t₁
  have hsub : Icc s t ⊆ J := Icc_subset_Icc hs.1 ht.2
  have hk1_0 : 0 ≤ k₁ :=
    le_trans (mul_nonneg hσ (intervalIntegral.integral_nonneg hst (fun u _ ↦ abs_nonneg _))) hk₁
  have hk2_0 : 0 ≤ k₂ :=
    le_trans (mul_nonneg hσ (intervalIntegral.integral_nonneg hst (fun u _ ↦ abs_nonneg _))) hk₂
  have hden : 0 < 1 - k₁ * k₂ := by linarith
  have hcol : ∀ y₀ : R2, |Rh t s y₀ 0 - y₀ 0| ≤ k₂ * ((|y₀ 1| + k₁ * |y₀ 0|) / (1 - k₁ * k₂)) ∧
      |Rh t s y₀ 1 - y₀ 1| ≤ k₁ * ((|y₀ 0| + k₂ * |y₀ 1|) / (1 - k₁ * k₂)) := by
    intro y₀
    have hy : ∀ u ∈ J, HasDerivWithinAt (fun u ↦ Rh u s y₀)
        ((σ • Layer.ampGen (a u) (b u)) (Rh u s y₀)) J u := by
      intro u hu
      have h1 := (hR.eqn s hs u hu).clm_apply (hasDerivWithinAt_const u J y₀)
      simpa using h1
    have hgen : ∀ u (v : R2), (σ • Layer.ampGen (a u) (b u)) v 0 = σ * (a u * v 1) ∧
        (σ • Layer.ampGen (a u) (b u)) v 1 = σ * (b u * v 0) := by
      intro u v
      constructor <;> simp [Layer.ampGen, e, mul_comm]
    have hΘ' : ∀ u ∈ J, HasDerivWithinAt (fun u ↦ Rh u s y₀ 0) (σ * (a u * Rh u s y₀ 1)) J u := by
      intro u hu
      have h1 := Tower.hasDerivWithinAt_apply_coord (hy u hu) 0
      rw [(hgen u _).1] at h1
      exact h1
    have hW' : ∀ u ∈ J, HasDerivWithinAt (fun u ↦ Rh u s y₀ 1) (σ * (b u * Rh u s y₀ 0)) J u := by
      intro u hu
      have h1 := Tower.hasDerivWithinAt_apply_coord (hy u hu) 1
      rw [(hgen u _).2] at h1
      exact h1
    have hΘc : ContinuousOn (fun u ↦ Rh u s y₀ 0) (Icc s t) :=
      fun u hu ↦ ((hΘ' u (hsub hu)).continuousWithinAt).mono hsub
    have hWc : ContinuousOn (fun u ↦ Rh u s y₀ 1) (Icc s t) :=
      fun u hu ↦ ((hW' u (hsub hu)).continuousWithinAt).mono hsub
    have ha' : ContinuousOn a (Icc s t) := ha.mono hsub
    have hb' : ContinuousOn b (Icc s t) := hb.mono hsub
    have hVΘ : ∀ u ∈ Icc s t, Rh u s y₀ 0 = Rh s s y₀ 0 + σ * ∫ τ in s..u, a τ * Rh τ s y₀ 1 := by
      intro u hu
      have hsu : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 (hΘc.mono hsu)
        (fun τ hτ ↦ (hΘ' τ (hsub (hsu (Ioo_subset_Icc_self hτ)))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hs.1 hτ.1) (lt_of_lt_of_le hτ.2 (le_trans hu.2 ht.2))))
        (((continuousOn_const.mul (ha'.mul hWc)).mono hsu).intervalIntegrable_of_Icc hu.1)
      rw [intervalIntegral.integral_const_mul] at hftc
      linarith
    have hVW : ∀ u ∈ Icc s t, Rh u s y₀ 1 = Rh s s y₀ 1 + σ * ∫ τ in s..u, b τ * Rh τ s y₀ 0 := by
      intro u hu
      have hsu : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 (hWc.mono hsu)
        (fun τ hτ ↦ (hW' τ (hsub (hsu (Ioo_subset_Icc_self hτ)))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hs.1 hτ.1) (lt_of_lt_of_le hτ.2 (le_trans hu.2 ht.2))))
        (((continuousOn_const.mul (hb'.mul hΘc)).mono hsu).intervalIntegrable_of_Icc hu.1)
      rw [intervalIntegral.integral_const_mul] at hftc
      linarith
    have hvol := TowerEstimates.TowerData.RInputs.abs_sub_le_of_volterra (fun u ↦ Rh u s y₀ 0)
        (fun u ↦ Rh u s y₀ 1) a b σ s t hst hσ
      hΘc hWc ha' hb' hVΘ hVW k₁ k₂ hk₁ hk₂ hk t (right_mem_Icc.mpr hst)
    have hinit : Rh s s y₀ = y₀ := by rw [hR.init s hs, ContinuousLinearMap.id_apply]
    simp only [hinit] at hvol
    exact hvol
  obtain ⟨h00, h10⟩ := hcol (e 0)
  obtain ⟨h01, h11⟩ := hcol (e 1)
  have he : (e 0 : R2) 0 = 1 ∧ (e 0 : R2) 1 = 0 ∧ (e 1 : R2) 0 = 0 ∧ (e 1 : R2) 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e]
  rw [he.1, he.2.1] at h00 h10
  rw [he.2.2.1, he.2.2.2] at h01 h11
  simp only [abs_zero, abs_one, mul_zero, mul_one, add_zero, zero_add, sub_zero] at h00 h10 h01 h11
  have hent : ∀ i j : Fin 2, Tower.entry (Rh t s - ContinuousLinearMap.id ℝ R2) i j =
      Rh t s (e j) i - (e j) i := by
    intro i j
    unfold Tower.entry
    rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply]
  unfold Tower.infNorm2
  rw [hent, hent, hent, hent, he.1, he.2.1, he.2.2.1, he.2.2.2, sub_zero, sub_zero]
  have hrow0 : |Rh t s (e 0) 0 - 1| + |Rh t s (e 1) 0| ≤ (k₁ + k₂ + k₁ * k₂) / (1 - k₁ * k₂) := by
    have e1 : k₂ * (k₁ / (1 - k₁ * k₂)) + k₂ * (1 / (1 - k₁ * k₂)) =
        (k₂ + k₁ * k₂) / (1 - k₁ * k₂) := by
      ring
    have e2 : (k₂ + k₁ * k₂) / (1 - k₁ * k₂) ≤ (k₁ + k₂ + k₁ * k₂) / (1 - k₁ * k₂) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    linarith
  have hrow1 : |Rh t s (e 0) 1| + |Rh t s (e 1) 1 - 1| ≤ (k₁ + k₂ + k₁ * k₂) / (1 - k₁ * k₂) := by
    have e1 : k₁ * (1 / (1 - k₁ * k₂)) + k₁ * (k₂ / (1 - k₁ * k₂)) =
        (k₁ + k₁ * k₂) / (1 - k₁ * k₂) := by
      ring
    have e2 : (k₁ + k₁ * k₂) / (1 - k₁ * k₂) ≤ (k₁ + k₂ + k₁ * k₂) / (1 - k₁ * k₂) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    linarith
  exact max_le hrow0 hrow1

/-- Main step of the `H1` bound: after landing every amplitude propagator of a landed layer is
within `7.1·10⁻⁴` of the identity, and `H1m` holds with constant `1.05 C m`. -/
private theorem RInputsRing.lemma65H1_aux_main {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t, ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ T.gaugeL Cg m)
    (nodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t m) t,
      ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
    (hoffsmall : ∀ m, 1 ≤ m → m ≤ k →
      T.gaugeL Cg m * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) ≤ 1e-8) :
    ∀ m, 1 ≤ m → m ≤ k →
      (∀ u ∈ Icc (T.pl.t m) t, ∀ s' ∈ Icc (T.pl.t m) u,
        Tower.infNorm2 (T.pl.Rhat m u s' - ContinuousLinearMap.id ℝ R2) ≤ 7.1e-4) ∧
      T.pl.H1m m (1.05 * C m) t := by
  have hslot := RInputsRing.lemma65H1_aux_slot H hoffsmall
  intro m hm1 hmk
  have hSR := H.state.1
  obtain ⟨ht, hle, htk, hlt⟩ := RInputsRing.prelim_aux_times H
  have htin : T.pl.tIn m ≤ T.pl.t m := hle (m - 1) m (by omega) hmk
  have htm : T.pl.t m ≤ t := (hle m k hmk le_rfl).trans htk
  obtain ⟨_, -, hσ0, _, _⟩ := RInputsRing.bg_aflat_sigma_bounds H m hm1 hmk
  obtain ⟨R, hK, hd, had, hbd⟩ := H.kin t ⟨htk, le_rfl⟩ m hm1 hmk
  have hwf := (H.wfAt m hm1 hmk).1
  obtain ⟨_, -, hac, hbc⟩ := K2_amp_ode_ring T m hm1 t R hK hwf ⟨had, hbd⟩
  have hprop : Layer.IsLinPropagator (fun u ↦ (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u))
      (Icc (T.pl.tIn m) t) R.Rtil := Layer.Rtil_prop R hd.mu_cont
  have hinit : T.pl.Rhat m (T.pl.tIn m) (T.pl.tIn m) = ContinuousLinearMap.id ℝ R2 := by
    rw [← hK.Rtil_eq (T.pl.tIn m) ⟨le_rfl, htin.trans htm⟩ (T.pl.tIn m) ⟨le_rfl, htin.trans htm⟩]
    exact hprop.init (T.pl.tIn m) ⟨le_rfl, htin.trans htm⟩
  have hg1 : T.pl.growth m (T.pl.tIn m) = 1 := by
    unfold Tower.TowerData.growth; rw [hinit]; simp [e]
  have hkb : (T.nbg m t).sigma κc * ∫ τ in (T.pl.t m)..t, |R.bc τ| ≤ 5e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.bc τ|) MeasureTheory.volume (T.pl.t m) t := by
    rcases Nat.lt_or_ge m k with hmk' | hmk'
    · exact RInputsRing.sigma_integral_abs_b_le_older H hess nodeOff hslot m hm1 hmk' R hK hd hbc
    · have : m = k := le_antisymm hmk hmk'
      subst this
      exact RInputsRing.sigma_integral_abs_b_le_newest H hess nodeOff hslot R hK hd hbc
  obtain ⟨hk1, hib⟩ := hkb
  obtain ⟨hk2, hia⟩ := RInputsRing.sigma_integral_abs_a_le H hess nodeOff hslot m hm1
      hmk R hK hd hac
  have hib0 : ∀ p q, T.pl.t m ≤ p → p ≤ q → q ≤ t → 0 ≤ ∫ τ in p..q, |R.bc τ| ∧
      ∫ τ in p..q, |R.bc τ| ≤ ∫ τ in (T.pl.t m)..t, |R.bc τ| := fun p q h1 h2 h3 ↦
    ⟨intervalIntegral.integral_nonneg h2 (fun τ _ ↦ abs_nonneg _),
      intervalIntegral.integral_mono_interval h1 h2 h3
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hib⟩
  have hia0 : ∀ p q, T.pl.t m ≤ p → p ≤ q → q ≤ t → 0 ≤ ∫ τ in p..q, |R.ac τ| ∧
      ∫ τ in p..q, |R.ac τ| ≤ ∫ τ in (T.pl.t m)..t, |R.ac τ| := fun p q h1 h2 h3 ↦
    ⟨intervalIntegral.integral_nonneg h2 (fun τ _ ↦ abs_nonneg _),
      intervalIntegral.integral_mono_interval h1 h2 h3
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hia⟩
  constructor
  · intro u hu s' hs'
    have hpJ : s' ∈ Icc (T.pl.tIn m) t := ⟨htin.trans hs'.1, hs'.2.trans hu.2⟩
    have hqJ : u ∈ Icc (T.pl.tIn m) t := ⟨htin.trans hu.1, hu.2⟩
    obtain ⟨hb0, hbm⟩ := hib0 s' u hs'.1 hs'.2 hu.2
    obtain ⟨ha0, ham⟩ := hia0 s' u hs'.1 hs'.2 hu.2
    set k₁ := (T.nbg m t).sigma κc * ∫ τ in s'..u, |R.bc τ|
    set k₂ := (T.nbg m t).sigma κc * ∫ τ in s'..u, |R.ac τ|
    have hk1' : 0 ≤ k₁ ∧ k₁ ≤ 5e-4 :=
      ⟨mul_nonneg hσ0 hb0, (mul_le_mul_of_nonneg_left hbm hσ0).trans hk1⟩
    have hk2' : 0 ≤ k₂ ∧ k₂ ≤ 1.81e-4 :=
      ⟨mul_nonneg hσ0 ha0, (mul_le_mul_of_nonneg_left ham hσ0).trans hk2⟩
    have hkk : k₁ * k₂ < 1 := by nlinarith
    have hinf := RInputsRing.lemma65H1_aux_inf R.ac R.bc ((T.nbg m t).sigma κc) (T.pl.tIn m) t hσ0
        hac hbc R.Rtil hprop
      s' hpJ u hqJ hs'.2 k₁ k₂ le_rfl le_rfl hkk
    rw [hK.Rtil_eq s' hpJ u hqJ] at hinf
    exact hinf.trans (TowerEstimates.H1_perturbed_arith k₁ k₂ hk1' hk2').2.2.1
  · have hgen : ContinuousOn (fun u ↦ (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u))
        (Icc (T.pl.tIn m) t) := by
      have h1 : ContinuousOn (fun u ↦ Layer.ampGen (R.ac u) (R.bc u)) (Icc (T.pl.tIn m) t) := by
        unfold Layer.ampGen
        apply ContinuousOn.add
        · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2
              (EuclideanSpace.proj (1 : Fin 2))).continuous.comp_continuousOn
            (hac.smul continuousOn_const))
        · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2
              (EuclideanSpace.proj (0 : Fin 2))).continuous.comp_continuousOn
            (hbc.smul continuousOn_const))
      exact h1.const_smul ((T.nbg m t).sigma κc)
    have hnorm : ∀ p q, T.pl.t m ≤ p → p ≤ q → q ≤ t → ‖T.pl.Rhat m q p‖ ≤ 1.0014 := by
      intro p q h1 h2 h3
      have hpJ : p ∈ Icc (T.pl.tIn m) t := ⟨htin.trans h1, h2.trans h3⟩
      have hqJ : q ∈ Icc (T.pl.tIn m) t := ⟨htin.trans (h1.trans h2), h3⟩
      obtain ⟨_, hbm⟩ := hib0 p q h1 h2 h3
      obtain ⟨_, ham⟩ := hia0 p q h1 h2 h3
      have hk1' : (T.nbg m t).sigma κc * ∫ τ in p..q, |R.bc τ| ≤ 5e-4 :=
        (mul_le_mul_of_nonneg_left hbm hσ0).trans hk1
      have hk2' : (T.nbg m t).sigma κc * ∫ τ in p..q, |R.ac τ| ≤ 1.81e-4 :=
        (mul_le_mul_of_nonneg_left ham hσ0).trans hk2
      have hN := TowerEstimates.TowerData.RInputs.norm_propagator_ampGen_le R.ac R.bc
          ((T.nbg m t).sigma κc)
          (T.pl.tIn m) t hσ0 hac hbc R.Rtil hprop
        p hpJ q hqJ h2 5e-4 1.81e-4 hk1' hk2' (by norm_num)
      rw [← hK.Rtil_eq p hpJ q hqJ]
      refine hN.trans ?_
      norm_num
    have hC1 : 1 ≤ C m := by
      have h := H.H1own m hm1 hmk (T.pl.tIn m) ⟨le_rfl, htin⟩ (T.pl.tIn m) ⟨le_rfl, htin⟩
      rw [hinit, hg1, mul_one, mul_one, ContinuousLinearMap.norm_id] at h
      exact h
    have hg_past : ∀ u ∈ Icc (T.pl.tIn m) (T.pl.t m), 0 ≤ T.pl.growth m u := by
      intro u hu
      have h := H.H1own m hm1 hmk (T.pl.tIn m) ⟨le_rfl, htin⟩ u ⟨hu.1, hu.2⟩
      rw [hg1, mul_one] at h
      have hn := norm_nonneg (T.pl.Rhat m u (T.pl.tIn m))
      nlinarith [hC1]
    have hunit : 1 ≤ m → IsUnit (T.pl.Rhat m (T.pl.t m) (T.pl.tIn m)) := fun _ ↦ by
      have hiJ : T.pl.tIn m ∈ Icc (T.pl.tIn m) t := ⟨le_rfl, htin.trans htm⟩
      have hmJ : T.pl.t m ∈ Icc (T.pl.tIn m) t := ⟨htin, htm⟩
      have hAB := Layer.linPropagator_cocycle (fun u ↦
          (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u))
        (T.pl.tIn m) t hgen R.Rtil hprop (T.pl.t m) hmJ (T.pl.tIn m) hiJ (T.pl.t m) hmJ
      have hBA := Layer.linPropagator_cocycle (fun u ↦
          (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u))
        (T.pl.tIn m) t hgen R.Rtil hprop (T.pl.tIn m) hiJ (T.pl.t m) hmJ (T.pl.tIn m) hiJ
      rw [hprop.init _ hmJ, hK.Rtil_eq _ hiJ _ hmJ, hK.Rtil_eq _ hmJ _ hiJ] at hAB
      rw [hprop.init _ hiJ, hK.Rtil_eq _ hiJ _ hmJ, hK.Rtil_eq _ hmJ _ hiJ] at hBA
      exact ⟨⟨_, _, hAB, hBA⟩, rfl⟩
    have hsign := K4_theta_sign_ring T m t (C m) (fun _ ↦ ⟨R, hK, hwf⟩) (fun _ ↦ H.H1own m hm1 hmk)
      (fun _ ↦ hSR.ramp_end m hm1 hmk) htm (fun u hu ↦
        ((RInputsRing.feed H) m hmk u hu).2.1 |> fun h ↦ by
        intro h0; rw [h0, abs_zero, zero_div] at h; exact absurd h (not_le.2 (Real.exp_pos _)))
      hunit
    have hΘG : ∀ u ∈ Icc (T.pl.t m) t, |T.pl.Theta m u| = (T.pl.P m).thetaSeed * T.pl.growth m u ∧
        0 < T.pl.growth m u := by
      intro u hu
      obtain ⟨-, hgr⟩ := hsign u hu
      obtain ⟨hgpos, hramp⟩ := hgr hm1
      refine ⟨?_, hgpos⟩
      have hseed : 0 < (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos
      unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp
      rw [ite_eq_right (by omega), hramp]
      rw [abs_mul, abs_neg, abs_one, one_mul, one_mul, abs_mul, abs_of_pos hseed, abs_of_pos hgpos]
    have hratio : ∀ u ∈ Icc (T.pl.t m) t, T.pl.growth m (T.pl.t m) ≤
        Real.exp ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) *
        T.pl.growth m u ∧
        T.pl.growth m u ≤ Real.exp
          ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) *
          T.pl.growth m (T.pl.t m) := by
      intro u hu
      obtain ⟨-, hlo, hhi⟩ := (RInputsRing.feed H) m hmk u hu
      rw [ite_eq_right (show m ≠ 0 by omega)] at hlo hhi
      obtain ⟨hΘu, hgu⟩ := hΘG u hu
      obtain ⟨hΘ0, hg0⟩ := hΘG (T.pl.t m) ⟨le_rfl, htm⟩
      have hseed : 0 < (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos
      rw [hΘu, hΘ0, mul_div_mul_left _ _ hseed.ne'] at hlo hhi
      rw [le_div_iff₀ hg0] at hlo
      rw [div_le_iff₀ hg0] at hhi
      constructor
      · have := mul_le_mul_of_nonneg_left hlo
            (Real.exp_pos ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m))).le
        rw [← mul_assoc, ← Real.exp_add,
            show ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m) : ℝ) +
            -((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) = 0 by ring,
          Real.exp_zero, one_mul] at this
        exact this
      · exact hhi
    have heB : Real.exp ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) ≤
        1.0102 := by
      have hX := (RInputsRing.lemma65H1_aux_Nsmall H m hm1 hmk).2
      have h1 : Real.exp ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) ≤
          Real.exp (0.0101) := Real.exp_le_exp.2 (by nlinarith)
      have hb := Real.exp_bound (x := (0.0101 : ℝ)) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb; rw [abs_le] at hb; linarith [hb.2]
    intro s hs u hu
    rcases le_or_gt u (T.pl.t m) with hum | hum
    · have h := H.H1own m hm1 hmk s ⟨hs.1, hu.1.trans hum⟩ u ⟨hu.1, hum⟩
      have hg := hg_past u ⟨hs.1.trans hu.1, hum⟩
      nlinarith [hC1]
    · rcases le_or_gt s (T.pl.t m) with hsm | hsm
      · have hsJ : s ∈ Icc (T.pl.tIn m) t := ⟨hs.1, hs.2⟩
        have hmJ : T.pl.t m ∈ Icc (T.pl.tIn m) t := ⟨htin, htm⟩
        have huJ : u ∈ Icc (T.pl.tIn m) t := ⟨hs.1.trans hu.1, hu.2⟩
        have hcoc := Layer.linPropagator_cocycle (fun u ↦
            (T.nbg m t).sigma κc • Layer.ampGen (R.ac u) (R.bc u))
          (T.pl.tIn m) t hgen R.Rtil hprop s hsJ (T.pl.t m) hmJ u huJ
        rw [hK.Rtil_eq s hsJ (T.pl.t m) hmJ, hK.Rtil_eq (T.pl.t m) hmJ u huJ,
            hK.Rtil_eq s hsJ u huJ] at hcoc
        have hn1 : ‖T.pl.Rhat m u s‖ ≤ ‖T.pl.Rhat m u (T.pl.t m)‖ * ‖T.pl.Rhat m (T.pl.t m) s‖ := by
          rw [← hcoc]; exact ContinuousLinearMap.opNorm_comp_le _ _
        have hn2 := hnorm (T.pl.t m) u le_rfl hum.le hu.2
        have h1 := H.H1own m hm1 hmk s ⟨hs.1, hsm⟩ (T.pl.t m) ⟨hsm, le_rfl⟩
        have hgs := hg_past s ⟨hs.1, hsm⟩
        obtain ⟨hr1, -⟩ := hratio u ⟨hum.le, hu.2⟩
        have hgu := (hΘG u ⟨hum.le, hu.2⟩).2
        calc ‖T.pl.Rhat m u s‖ * T.pl.growth m s ≤
              (‖T.pl.Rhat m u (T.pl.t m)‖ * ‖T.pl.Rhat m (T.pl.t m) s‖) * T.pl.growth m s :=
              mul_le_mul_of_nonneg_right hn1 hgs
          _ ≤ (1.0014 * ‖T.pl.Rhat m (T.pl.t m) s‖) * T.pl.growth m s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _)) hgs
          _ = 1.0014 * (‖T.pl.Rhat m (T.pl.t m) s‖ * T.pl.growth m s) := by ring
          _ ≤ 1.0014 * (C m * T.pl.growth m (T.pl.t m)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ 1.0014 *
              (C m *
                (Real.exp ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) *
                  T.pl.growth m u)) := by
              gcongr
          _ ≤ 1.0014 * (C m * (1.0102 * T.pl.growth m u)) := by gcongr
          _ ≤ 1.05 * C m * T.pl.growth m u := by
            nlinarith [mul_pos (by linarith : (0 : ℝ) < C m) hgu]
      · have hn := hnorm s u hsm.le hu.1 hu.2
        obtain ⟨-, hr2⟩ := hratio s ⟨hsm.le, hs.2⟩
        obtain ⟨hr1, -⟩ := hratio u ⟨hsm.le.trans hu.1, hu.2⟩
        have hgu := (hΘG u ⟨hsm.le.trans hu.1, hu.2⟩).2
        have hgs := (hΘG s ⟨hsm.le, hs.2⟩).2
        calc ‖T.pl.Rhat m u s‖ * T.pl.growth m s ≤
              1.0014 * T.pl.growth m s := mul_le_mul_of_nonneg_right hn hgs.le
          _ ≤ 1.0014 *
              (Real.exp ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) *
                (Real.exp ((1e-8 * (1 + 1.1e-5) + T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cg m)) *
                  T.pl.growth m u)) := by
              gcongr; exact hr2.trans (mul_le_mul_of_nonneg_left hr1 (Real.exp_pos _).le)
          _ ≤ 1.0014 * (1.0102 * (1.0102 * T.pl.growth m u)) := by gcongr
          _ ≤ 1.05 * C m * T.pl.growth m u := by
            nlinarith [mul_pos (by linarith : (0 : ℝ) < C m) hgu, hgu]

/-- The `H1` bound of Theorem R: for every landed layer the amplitude propagators after landing
satisfy `‖R̂(u, s') - Id‖_∞ ≤ 7.1·10⁻⁴`, and `H1m` holds with constant `1.05 C m` at `t`. -/
theorem RInputsRing.h1m_of_landed {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, 1 ≤ m → m ≤ k →
      (∀ u ∈ Icc (T.pl.t m) t, ∀ s' ∈ Icc (T.pl.t m) u,
        Tower.infNorm2 (T.pl.Rhat m u s' - ContinuousLinearMap.id ℝ R2) ≤ 7.1e-4) ∧
      T.pl.H1m m (1.05 * C m) t := by
  obtain ⟨-, hle, -, -⟩ := RInputsRing.prelim_aux_times H
  exact RInputsRing.lemma65H1_aux_main H
    (fun m hm hmk u hu x hx ↦
      (H.hess m hm hmk u ⟨(hle (m - 1) m (by omega) hmk).trans hu.1, hu.2⟩ x hx).1)
    (fun m hm hmk u hu ↦ H.nodeOff m hm hmk u ⟨(hle (m - 1) m (by omega) hmk).trans hu.1, hu.2⟩)
    (fun m hm hmk ↦ (H.offSmall m hm hmk).2.2)

/-- Under the Theorem R inputs the stage times agree with `T₀` and increase strictly, `t_k ≤ t`, and
the flat rate of stage `k` is that of `T₀`. -/
theorem RInputsRing.closed_aux_times {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ i, i ≤ k → T.pl.t i = T₀.pl.t i) ∧
    (∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j) ∧ T.pl.t k ≤ t ∧
      (∀ i j, i < j → j ≤ k → T.pl.t i < T.pl.t j) ∧ T.pl.sigmaFlat k = T₀.pl.sigmaFlat k := by
  have hagree := H.run.1.pl
  have ht : ∀ i, i ≤ k → T.pl.t i = T₀.pl.t i := fun i hi ↦ (hagree.times i hi).1
  have hmono := H.state.1.t_mono
  have hmono0 : StrictMonoOn T₀.pl.t {i | i ≤ k} :=
    (Set.EqOn.congr_strictMonoOn (fun i hi ↦ ht i (by simpa using hi))).1 hmono
  have hsc := (TowerEstimates.TowerData.agrees_scalars T₀.pl T.pl k hagree hmono0).1 k le_rfl
  refine ⟨ht, fun i j hij hjk ↦ ?_, H.cls.elapsed.1, fun i j hij hjk ↦ ?_, hsc.2.2.2.2.2.2.2.1⟩
  · exact hmono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  · exact hmono (by simp only [Set.mem_ofPred_eq]; omega) (by simpa using hjk) hij

/-- The length of the wave vector of layer `m` is continuous on its window. -/
private theorem RInputsRing.closed_aux_xi_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ContinuousOn (fun u ↦ ‖T.pl.xi m u‖) (Icc (T.pl.tIn m) t) := by
  obtain ⟨-, -, htk, -, -⟩ := H.closed_aux_times
  obtain ⟨R, hK, -, -, -⟩ := H.kin t ⟨htk, le_rfl⟩ m hm1 hmk
  have hwf := (H.wfAt m hm1 hmk).1
  have hM : 1 ≤ (T.pl.P m).M := by
    unfold Layer.LayerParams.M; exact Nat.one_le_ceil_iff.2
        (by have := (T.pl.P m).β_pos; positivity)
  have hIcc : Icc (T.nbg m t).tIn (T.nbg m t).τ = Icc (T.pl.tIn m) t := rfl
  have heq : ∀ t' ∈ Icc (T.pl.tIn m) t, T.pl.xiN m t' = Layer.xiN R.Xt t' := by
    intro t' ht'
    have hm0 : m ≠ 0 := by omega
    have hX : Analysis.Poly.eval (R.Xt t') = T.pl.X m t' := by
      funext x; exact hK.X_eq t' ht' x
    rw [Tower.TowerData.xiN, ite_eq_right hm0, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hξ : ContinuousOn (T.pl.xiN m) (Icc (T.pl.tIn m) t) := by
    intro u hu
    have h :=
      (Layer.hasDerivWithinAt_xiN (T.nbg m t) hwf (T.pl.P m).M hM R.Xt
          R.phase u (hIcc ▸ hu)).continuousWithinAt
    rw [hIcc] at h
    exact h.congr (fun y hy ↦ heq y hy) (heq u hu)
  have h : ContinuousOn (T.pl.xi m) (Icc (T.pl.tIn m) t) := by
    have hfun : T.pl.xi m = fun u ↦ T.pl.N m • T.pl.xiN m u := rfl
    rw [hfun]; exact (continuousOn_const (c := T.pl.N m)).smul hξ
  exact h.norm

/-- Continuity facts for the closed interval: wave vector lengths, the norms of the propagators in
each time, and the steering angle are continuous. -/
theorem RInputsRing.closed_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ContinuousOn (fun u ↦ ‖T.pl.xi m u‖) (Icc (T.pl.tIn m) t) ∧
    (∀ v ∈ Icc (T.pl.tIn m) t, ContinuousOn (fun u ↦ ‖T.pl.Phi m u v‖) (Icc (T.pl.tIn m) t) ∧
      ContinuousOn (fun u ↦ ‖T.pl.Phi m v u‖) (Icc (T.pl.tIn m) t)) ∧
    ContinuousOn (fun u ↦ ‖T.pl.Phi m u u‖) (Icc (T.pl.tIn m) t) ∧
    ContinuousOn T.pl.ψ (Icc 0 t) := by
  have hxi := H.closed_aux_xi_cont m hm1 hmk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcd, -, hflow, -⟩ := H.run
  obtain ⟨hΦ, -, -⟩ := hflow m hm1 (by omega)
  have hΦn : ContinuousOn (fun p : ℝ × ℝ ↦ ‖T.pl.Phi m p.1 p.2‖)
      (Icc (T.pl.tIn m) t ×ˢ Icc (T.pl.tIn m) t) := hΦ.norm
  refine ⟨hxi, fun v hv ↦ ⟨?_, ?_⟩, ?_, hcd.continuousOn⟩
  · have hp : ContinuousOn (fun u : ℝ ↦ (u, v)) (Icc (T.pl.tIn m) t) := continuousOn_id.prodMk
        continuousOn_const
    have h := hΦn.comp hp (fun u hu ↦ ⟨hu, hv⟩)
    exact h
  · have hp : ContinuousOn (fun u : ℝ ↦ (v, u)) (Icc (T.pl.tIn m) t) := continuousOn_const.prodMk
        continuousOn_id
    have h := hΦn.comp hp (fun u hu ↦ ⟨hv, hu⟩)
    exact h
  · have hp : ContinuousOn (fun u : ℝ ↦ (u, u)) (Icc (T.pl.tIn m) t) := continuousOn_id.prodMk
        continuousOn_id
    have h := hΦn.comp hp (fun u hu ↦ ⟨hu, hu⟩)
    exact h

end Tower
end EulerBlowup.Ring
