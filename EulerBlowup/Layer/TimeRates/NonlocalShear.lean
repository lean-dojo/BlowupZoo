/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.TimeRates.Shear.NonlocalShear
import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.RowsO1O14

public import EulerBlowup.Layer.TimeRates.NonlocalShear.Corrector

/-!
# Nonlocal shear rows and helpers of the quadratic term

Past a threshold in `N`, the time derivatives of the velocity gradient at the node of the
remainder, the nonlocal part of the shear, are small
(`shearDecomp_nonlocal_rows_ring_s_pot_1_aux_main`). The rest are helpers for the time rates of the
quadratic term of the good force: Leibniz rules and binomial convolutions of time rows, supports of
time derivatives, and the time rows of the zero-mode quadratic torque
(`time_rates_force_good_quad_ring_s_pot_3_aux_bilin`). The time rows of the corrector coefficient
and of the shear remainder are in `EulerBlowup.Layer.TimeRates.NonlocalShear.Corrector`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

set_option maxHeartbeats 400000 in
-- 247351 heartbeats: 21 `linarith`, 20 `positivity`, 11 `omega`; 361-line proof, 23-line statement
/-- Nonlocal shear rows: past a threshold in `N`, the `j'`-th time derivative of the velocity
gradient at the node of the remainder of each mode of piece `n` is at most
`Cnl (L + b σ) ^ j' N ^ (-(4β + β/2)) ν envScale n`. -/
theorem shearDecomp_nonlocal_rows_ring_s_pot_1_aux_main (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (K : ℕ) :
    ∃ Cnl : ℕ → ℝ, (∀ n, 0 ≤ Cnl n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      Nprev ≤ L → 0 ≤ bbar → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (KN Kop (B.xc s) (fun y ↦
            rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((piece Pr p R Nprev n).om.g l q s) K y /
              g.radN (B.xc s) y)) 0) (Icc t₁ B.τ) ∧
        ∀ (j' : ℕ), j' ≤ i + 1 → 2 * j' + 3 ≤ K → ∀ t ∈ Icc t₁ B.τ,
          ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (KN Kop (B.xc s) (fun y ↦
              rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
                ((piece Pr p R Nprev n).om.g l q s) K y /
                g.radN (B.xc s) y)) 0) (Icc t₁ B.τ) t‖ ≤
            Cnl j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ p.N * envScale p R n t) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨c, hc1, Nα, hα⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨Cω, hCω0, Nω, hω⟩ := envTimeRows_pieces_ring g Pr β Cg hCg (3 * K + 5)
  obtain ⟨Nμ, hNμ⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  choose CB hCB0 eB hBS using fun jm ↦
      shearDecomp_nonlocal_rows_ring_s_cyl_4_aux_BS g Kop hK jm (3 * K + 5) K
  have hCΩ0 : ∀ j' : ℕ, 0 ≤ ∑ k ∈ Finset.range (j' + 1), Cω k :=
    fun j' ↦ Finset.sum_nonneg fun k _ ↦ hCω0 k
  choose A hA0 hA using fun j' : ℕ ↦
    shearDecomp_nonlocal_rows_ring_s_cyl_4_aux_arith g β hβ Cg c hc1 K j' (eB j') (CB j')
      (∑ k ∈ Finset.range (j' + 1), Cω k)
      (hCB0 j') (hCΩ0 j')
  refine ⟨A, hA0, max (max Nα Nω) Nμ, ?_⟩
  intro p hp hN κ B R K' Nprev hRH hAmp i L hBg hPL' t₁ bbar ht₁ ht₁τ hNL hb0 hrows n hn1 hnM l hl q
  have hNα' : Nα ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hNω' : Nω ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hNμ' : Nμ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hRH.gauge
  have hwf := hRH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hPg : K'.P ≤ p.gauge Cg := hG.P
  have hg1 : 1 ≤ p.gauge Cg := hP1.trans hPg
  have hCX0 : 0 < K'.CX := K'.CX_pos
  have hCXg : K'.CX ≤ p.gauge Cg := hG.CX
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hL1 : 1 ≤ L := hP1.trans hPL'
  have hPL : K'.P ^ 2 ≤ L := hBg.planar.P2_le
  have hβ80 : β ≤ 1 / 80 := hp ▸ p.β_le
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 :=
    Xt_le_gauge_ring g Cg p R K' Nprev hRH
  have hMX0 : 0 ≤ p.gauge Cg ^ 2 := by positivity
  have hν0 : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hσ0 : 0 ≤ bbar * B.sigma κ := mul_nonneg hb0 (Real.sqrt_nonneg _)
  have hPH : ∀ s ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) := hRH.phase
  have hγ1 : 1 ≤ p.gammaStar := (hPH B.tIn (left_mem_Icc.mpr hwf.tIn_lt.le)).one_le_γ
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ / 2 := by
    have h1 := (hPH B.tIn (left_mem_Icc.mpr hwf.tIn_lt.le)).ℓ'_le
    unfold ell0Ring at h1
    exact h1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgN : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
    have := hNμ p.N hNμ'; rw [one_mul] at this; rw [hp]; exact this
  have hμlam : K'.P ≤ p.N ^ (2 * p.β) := hPg.trans hgN
  have hr0lam : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hRH.r0_gauge.2.trans hgN
  have htIn : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hG.Nprev.1); linarith
  have hlampow : ∀ k : ℕ, Layer.lamPow p k = (p.N ^ (2 * p.β)) ^ k := by
    intro k; unfold Layer.lamPow; exact Real.rpow_mul_natCast hNpos.le _ _
  have hL0 : 0 ≤ L := by linarith
  have hxcOK : ∀ s ∈ Icc B.tIn B.τ, g.NodeOK (B.xc s) := hwf.node_ok
  have hxcS : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBg.smoothXc
  have hinputs : ∀ j' ≤ i + 1, ∀ a' b', a' < b' → t₁ ≤ a' → b' ≤ B.τ →
      (∀ s ∈ Icc a' b', PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell)) ∧
      Layer.PhaseTimeRows (Icc a' b') R.X (2 * (p.gammaStar * p.ell)) j'
        (c * (1 + |p.gauge Cg ^ 2|)) K'.P
        (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ∧
      (∀ s ∈ Icc a' b', g.NodeOK (B.xc s)) ∧ ContDiffOn ℝ ∞ B.xc (Icc a' b') ∧
      (∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b',
        ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤
          1 * (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ^ m) ∧
      (∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b',
        ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤ K'.P * L ^ (m - 1)) ∧
      Layer.EnvTimeRows (Icc a' b') ((piece Pr p R Nprev n).om.g l q) (p.gammaStar * p.ell)
        (fun k s ↦ B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
            envScale p R n s * Layer.lamPow p k)) (p.N ^ (2 * p.β)) (p.N * l) j' (3 * K + 5) := by
    intro j' hj' a' b' hab' ha' hb'
    have hsub : Icc a' b' ⊆ Icc B.tIn B.τ := Icc_subset_Icc (htIn.trans ha') hb'
    have hBg' : BgTimeDataRing κ p B K' (j' - 1) L := bgTimeDataRing_mono hBg (by omega)
    have hXr := hα p hp hNα' R K' Nprev hRH hAmp (j' - 1) L hBg' (p.gauge Cg ^ 2) hMX hL1
    have hEnv := (hω p hp hNω' R K' Nprev hRH hAmp (j' - 1) L hBg' hNL bbar hb0
      (fun a ha s hs ↦ hrows a (by omega) s hs) n hn1 hnM l hl q).2
    obtain ⟨hrP, hrE⟩ := Layer.phaseTimeRows_restrict hab' (htIn.trans ha') hb'
    obtain ⟨hxc', hxcEq, -⟩ := Layer.funTimeRows_restrict hab' (htIn.trans ha') hb' B.xc hxcS
    have hdt : ∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b', ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤
        K'.P * L ^ (m - 1) := by
      intro m hm1 hm s hs
      rw [hxcEq m s hs]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := hBg.dtXc m' (by omega) s (hsub hs)
      simpa using this
    refine ⟨fun s hs ↦ hPH s (hsub hs), ?_, fun s hs ↦ hxcOK s (hsub hs), hxc', ?_, hdt, ?_⟩
    · have h := hrP _ _ _ _ _ _ hXr
      have e1 : j' - 1 + 1 = max j' 1 := by omega
      exact Layer.shearDecomp_nonlocal_rows_aux_ptrmono (jm := j' - 1 + 1) h (by omega) le_rfl
    · intro m hm1 hm s hs
      refine (hdt m hm1 hm s hs).trans ?_
      rw [one_mul]
      have hrow1 : 1 ≤ Layer.rowG c (j' - 1 + 1) := by
        unfold Layer.rowG; exact one_le_pow₀ (by nlinarith)
      have hbase : L ≤ Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2) := by nlinarith
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      calc K'.P * L ^ m' ≤ L * L ^ m' := mul_le_mul_of_nonneg_right hPL' (by positivity)
        _ = L ^ (m' + 1) := by ring
        _ ≤ (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ^ (m' + 1) := pow_le_pow_left₀ hL0 hbase _
    · exact Layer.shearDecomp_nonlocal_rows_aux_etrmono (hrE _ _ _ _ _ _ _ hEnv) (by omega)
          (fun _ _ _ _ ↦ le_rfl)
  obtain ⟨hPH0, hXr0, hok0, hxc0, hrt0, -, hEnv0⟩ :=
    hinputs 0 (Nat.zero_le _) t₁ B.τ ht₁τ le_rfl le_rfl
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hl0r : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlogC0 : 0 ≤ Real.log p.N ^ Cω 0 := Real.rpow_nonneg hlog0 _
  have hE_le : ∀ s ∈ Icc B.tIn B.τ, envScale p R n s ≤ 64 * p.thetaPark := by
    intro s hs
    obtain ⟨hg0, hgp2⟩ := hAmp s hs
    have hgp : R.growth s * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
    have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    have h1 : p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have := p.β_pos; nlinarith)
    unfold envScale
    calc R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ R.growth s * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hg0 hts)
      _ ≤ 64 * p.thetaPark := by rw [mul_one]; exact hgp
  have hE0' : ∀ s ∈ Icc B.tIn B.τ, 0 ≤ envScale p R n s := by
    intro s hs
    unfold envScale
    exact mul_nonneg (mul_nonneg (hAmp s hs).1
        (by positivity))
      (Real.rpow_nonneg hNpos.le _)
  have hsmooth : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (KN Kop (B.xc s) (fun y ↦
      rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
        ((piece Pr p R Nprev n).om.g l q s) K y /
        g.radN (B.xc s) y)) 0) (Icc t₁ B.τ) := by
    have hμΘ0 : K'.P * (Layer.rowG c (0 - 1 + 1) * (L + K'.P ^ 2)) ≤
        K'.P * (Layer.rowG c (0 - 1 + 1) * (L + K'.P ^ 2)) := le_rfl
    have hG0 : ∀ m ≤ 0, ∀ s ∈ Icc t₁ B.τ,
        Layer.phaseConv (fun k s ↦ B.nu κ p.N * l *
          (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
            envScale p R n s * Layer.lamPow p k)) (K'.P * (Layer.rowG c (0 - 1 + 1) *
              (L + K'.P ^ 2))) m s ≤
          (B.nu κ p.N * l * (Cω 0 * Real.log p.N ^ Cω 0 * (64 * p.thetaPark))) *
            (K'.P * (Layer.rowG c (0 - 1 + 1) * (L + K'.P ^ 2))) ^ m := by
      intro m hm s hs
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans hs.1, hs.2⟩
      unfold Layer.phaseConv
      simp only [zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one]
      rw [show Layer.lamPow p 0 = 1 by rw [hlampow 0, pow_zero], mul_one]
      have h1 := hE_le s hsera
      have h2 := hCω0 0
      have h3 : 0 ≤ Cω 0 * Real.log p.N ^ Cω 0 := mul_nonneg h2 hlogC0
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h3) (mul_nonneg hν0 hl0r)
    exact ((hBS 0) ht₁τ B.xc hok0 hxc0 R.X p.M p.gammaStar K'.CX (p.gammaStar * p.ell) _ _ _ 1 hPH0
        hXr0 le_rfl hrt0 hℓR
      p.N hN1 l hl _ _ _ hEnv0 hμlam hr0lam (by omega) (Analysis.slotPhase q) _ _
      (mul_nonneg (mul_nonneg hν0 hl0r) (mul_nonneg (mul_nonneg (hCω0 0) hlogC0) (by positivity)))
        hμΘ0 hG0 0 le_rfl
      (fun m hm1 hm0 ↦ absurd (hm1.trans hm0) (by norm_num))).1
  refine ⟨hsmooth, fun j' hj' hKj t ht ↦ ?_⟩
  have htera : t ∈ Icc B.tIn B.τ := ⟨htIn.trans ht.1, ht.2⟩
  have hE0 : 0 ≤ envScale p R n t := hE0' t htera
  set E₀ : ℝ := envScale p R n t with hE₀
  suffices hε : ∀ ε : ℝ, 0 < ε →
      ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (KN Kop (B.xc s) (fun y ↦
          rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
            ((piece Pr p R Nprev n).om.g l q s) K y /
            g.radN (B.xc s) y)) 0) (Icc t₁ B.τ) t‖ ≤
        (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) * B.nu κ p.N) *
          (E₀ + ε) by
    have hc0 : 0 ≤ A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
        B.nu κ p.N := by
      have := hA0 j'; positivity
    have h := Layer.shearDecomp_nonlocal_rows_aux_eps _ _ _ hc0 hε
    calc _ ≤ (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
          (-(4 * p.β + p.β / 2)) * B.nu κ p.N) * E₀ := h
      _ = A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
          (B.nu κ p.N * envScale p R n t) := by
          linarith
  intro ε hε
  have hEε : 0 ≤ E₀ + ε := by linarith
  have hcont : ContinuousWithinAt (envScale p R n) (Icc B.tIn B.τ) t := by
    have hg := (continuousOn_growth_whatDc R hBg.smoothMu.continuousOn).1 t htera
    change ContinuousWithinAt (fun s ↦ R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))))
        (Icc B.tIn B.τ) t
    exact (hg.mul continuousWithinAt_const).mul continuousWithinAt_const
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  set a' : ℝ := max t₁ (t - δ / 2) with ha'
  set b' : ℝ := min B.τ (t + δ / 2) with hb'
  have hab' : a' < b' := by
    rw [ha', hb']
    exact max_lt (lt_min ht₁τ (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have hta' : a' ≤ t := max_le ht.1 (by linarith)
  have htb' : t ≤ b' := le_min ht.2 (by linarith)
  have hat₁ : t₁ ≤ a' := le_max_left _ _
  have hbτ : b' ≤ B.τ := min_le_left _ _
  have htJ : t ∈ Icc a' b' := ⟨hta', htb'⟩
  have hEloc : ∀ s ∈ Icc a' b', envScale p R n s ≤ E₀ + ε := by
    intro s hs
    have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans (hat₁.trans hs.1), hs.2.trans hbτ⟩
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
        linarith
      · have : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
    have h := hδε hsera hdist
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).2
    rw [hE₀]; linarith
  obtain ⟨hPHJ, hXrJ, hokJ, hxcJ, hrt1J, hrtPJ, hEnvJ⟩ := hinputs j' hj' a' b' hab' hat₁ hbτ
  set CΩ : ℝ := ∑ k ∈ Finset.range (j' + 1), Cω k
  have hCωle : ∀ k ≤ j', Cω k ≤ CΩ := fun k hk ↦
    Finset.single_le_sum (fun k _ ↦ hCω0 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  set Gc : ℝ := B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) * ((j' : ℝ) + 1) with hGcdef
  have hCΩ0' : 0 ≤ CΩ := hCΩ0 j'
  have hGc0 : 0 ≤ Gc := by rw [hGcdef]; positivity
  set r : ℝ := Layer.rowG c (j' - 1 + 1) with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef]; unfold Layer.rowG; exact one_le_pow₀ hc1
  set Θ₂ : ℝ := (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) + K'.P * (r * (L + K'.P ^ 2)) with hΘ₂def
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := by positivity
  have hμΘ0 : 0 ≤ K'.P * (r * (L + K'.P ^ 2)) := by positivity
  have hρ0 : 0 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) := by positivity
  have hΘ₂0 : 0 ≤ Θ₂ := by rw [hΘ₂def]; positivity
  have hGgeo : ∀ m ≤ j', ∀ s ∈ Icc a' b',
      Layer.phaseConv (fun k s ↦ B.nu κ p.N * l *
        (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          envScale p R n s * Layer.lamPow p k)) (K'.P * (r * (L + K'.P ^ 2))) m s ≤
            Gc * Θ₂ ^ m := by
    intro m hm s hs
    have hk : ∀ k ≤ m, B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
        envScale p R n s * Layer.lamPow p k) ≤
        (B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε))) *
          ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by
      intro k hk
      have hkj : k ≤ j' := hk.trans hm
      have h1 : Cω k ≤ CΩ := hCωle k hkj
      have h2 : Real.log p.N ^ Cω k ≤ Real.log p.N ^ CΩ := Real.rpow_le_rpow_of_exponent_le hlog1 h1
      have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans (hat₁.trans hs.1), hs.2.trans hbτ⟩
      have h3 : envScale p R n s ≤ E₀ + ε := hEloc s hs
      have hEs0 : 0 ≤ envScale p R n s := hE0' s hsera
      rw [hlampow k]
      calc B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          envScale p R n s *
            (p.N ^ (2 * p.β)) ^ k)
          = B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * envScale p R n s) *
            ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by
            cas
        _ ≤ B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) *
            ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by
            gcongr
    have hconv := Layer.shearDecomp_nonlocal_rows_aux_convle
      (fun k s ↦ B.nu κ p.N * l *
        (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          envScale p R n s * Layer.lamPow p k))
      (B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)))
      ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) (K'.P * (r * (L + K'.P ^ 2))) m s
      (by positivity) hρ0 hμΘ0 hk
    refine hconv.trans ?_
    rw [hGcdef, hΘ₂def]
    have hm1 : (m : ℝ) + 1 ≤ (j' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    have h0 : 0 ≤ B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) := by positivity
    have hΘ0' : 0 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) + K'.P * (r * (L + K'.P ^ 2)) := by
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 h0) (pow_nonneg hΘ0' m)
  set Ξ₀' : ℝ := c * (1 + |p.gauge Cg ^ 2|) with hΞ₀'
  have hΞ₀'1 : 1 ≤ Ξ₀' := by
    rw [hΞ₀']; exact one_le_mul_of_one_le_of_one_le hc1 (by linarith [abs_nonneg (p.gauge Cg ^ 2)])
  set Θ' : ℝ := 2 * ((1 + 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell)) * Θ₂) with hΘ'def
  have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl1 : 1 ≤ p.N * l := one_le_mul_of_one_le_of_one_le hN1 hl1r
  have hNl0 : 0 < p.N * l := by positivity
  have hellN : p.ell * p.N ^ (2 * p.β) = 1 := by
    unfold Layer.LayerParams.ell; rw [← Real.rpow_add hNpos]; norm_num
  have hΘ'big : 8 * (p.N * l) * L ≤ Θ' := by
    have h1 : (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) ≤ Θ₂ := by rw [hΘ₂def]; linarith
    have h2 : L * p.N ^ (2 * p.β) ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) :=
      mul_le_mul_of_nonneg_right (by linarith) hlam0
    have h3 : 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * (L * p.N ^ (2 * p.β)) =
        4 * (p.N * l) * L * (Ξ₀' * p.gammaStar) * (p.ell * p.N ^ (2 * p.β)) := by ring
    have h4 : 1 ≤ Ξ₀' * p.gammaStar := one_le_mul_of_one_le_of_one_le hΞ₀'1 hγ1
    have h5 : 4 * (p.N * l) * L ≤ 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) *
        (L * p.N ^ (2 * p.β)) := by
      rw [h3, hellN, mul_one]
      exact le_mul_of_one_le_right (by positivity) h4
    have h6 : 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * (L * p.N ^ (2 * p.β)) ≤
        (1 + 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell)) * Θ₂ := by
      have hA : 0 ≤ 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) := by
        have : 0 ≤ p.ell := p.ell_pos.le
        positivity
      calc 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * (L * p.N ^ (2 * p.β))
          ≤ 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * Θ₂ :=
            mul_le_mul_of_nonneg_left (h2.trans h1) hA
        _ ≤ (1 + 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell)) * Θ₂ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hΘ₂0
    rw [hΘ'def]; linarith
  have hrate' : ∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b',
      ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤ (p.N * l)⁻¹ * Θ' ^ m := by
    intro m hm1 hm s hs
    refine (hrtPJ m hm1 hm s hs).trans ?_
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : K'.P * L ^ m' ≤ L ^ (m' + 1) := by
      calc K'.P * L ^ m' ≤ L * L ^ m' := mul_le_mul_of_nonneg_right hPL' (pow_nonneg hL0 _)
        _ = L ^ (m' + 1) := by ring
    have h2 : L ^ (m' + 1) ≤ (p.N * l)⁻¹ * (8 * (p.N * l) * L) ^ (m' + 1) := by
      rw [mul_pow, mul_pow, pow_succ (p.N * l) m',
          show (p.N * l)⁻¹ * (8 ^ (m' + 1) * ((p.N * l) ^ m' * (p.N * l)) *
        L ^ (m' + 1)) = (8 ^ (m' + 1) * (p.N * l) ^ m') * L ^ (m' + 1) * ((p.N * l)⁻¹ *
          (p.N * l)) by ring,
        inv_mul_cancel₀ hNl0.ne', mul_one]
      have : (1 : ℝ) ≤ 8 ^ (m' + 1) * (p.N * l) ^ m' :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hNl1)
      exact le_mul_of_one_le_left (by positivity) this
    have h3 : (p.N * l)⁻¹ * (8 * (p.N * l) * L) ^ (m' + 1) ≤ (p.N * l)⁻¹ * Θ' ^ (m' + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hΘ'big _) (by positivity)
    exact h1.trans (h2.trans h3)
  have hμΘ : K'.P * (r * (L + K'.P ^ 2)) ≤ Θ₂ := by rw [hΘ₂def]; linarith
  have hBSJ := (hBS j') hab' B.xc hokJ hxcJ R.X p.M p.gammaStar K'.CX (p.gammaStar * p.ell) _ _ _ 1
      hPHJ hXrJ le_rfl hrt1J hℓR
    p.N hN1 l hl _ _ _ hEnvJ hμlam hr0lam (by omega) (Analysis.slotPhase q) Gc Θ₂ hGc0 hμΘ hGgeo
      ((p.N * l)⁻¹) (by positivity) hrate'
  have hb := hBSJ.2 j' le_rfl t htJ
  have hrestr := (Layer.funTimeRows_restrict hab' hat₁ hbτ _ hsmooth).2.1 j' t htJ
  rw [← hrestr]
  refine hb.trans ?_
  have harith := hA j' p.N p.gammaStar K'.CX (p.gauge Cg ^ 2) K'.P L
      (bbar * B.sigma κ) l hβ80 hKj hNe
    hγ1 hγg hCX0 hCXg hMX0 (by unfold Layer.LayerParams.gauge; exact le_rfl) hP1 hPg hPL hσ0 hl
  have hνE : 0 ≤ B.nu κ p.N * (E₀ + ε) := mul_nonneg hν0 hEε
  have hell : p.gammaStar * p.ell = p.gammaStar * p.N ^ (-(2 * β)) := by
    unfold Layer.LayerParams.ell; rw [hp]
  have heq : CB j' * (p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|) + 1) ^ eB j' * Gc *
      (p.N ^ (2 * p.β) / (p.N * l)) ^ (K + 1) *
      (2 * (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|)))) *
      ((1 +
        (p.N * l)⁻¹ *
        (2 * (p.N ^ (2 * p.β) + p.N * l *
          (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|))))) ^ 2 * Θ') ^ j' =
      (CB j' * (p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|) + 1) ^ eB j' *
        ((((j' : ℝ) + 1) * l * CΩ * Real.log p.N ^ CΩ) *
          (p.N ^ (2 * β) / (p.N * l)) ^ (K + 1) *
          (2 * (p.N ^ (2 * β) + p.N * l * (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|)))) *
          ((1 +
            (p.N * l)⁻¹ *
            (2 * (p.N ^ (2 * β) + p.N * l *
              (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|))))) ^ 2 *
            (2 *
              ((1 + 4 * p.N * l * (c * (1 + |p.gauge Cg ^ 2|)) * (p.gammaStar * p.N ^ (-(2 * β)))) *
              ((L + bbar * B.sigma κ) * p.N ^ (2 * β) +
                K'.P * (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)))))) ^ j')) *
        (B.nu κ p.N * (E₀ + ε)) := by
    rw [hΘ'def, hΞ₀', hell, hGcdef, hΘ₂def, hrdef, hp]; ring
  rw [heq]
  calc _ ≤ (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * β + β / 2))) *
        (B.nu κ p.N * (E₀ + ε)) :=
        mul_le_mul_of_nonneg_right harith hνE
    _ = (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) * B.nu κ p.N) *
        (E₀ + ε) := by rw [hp]; ring

/-- Final absorption for the quadratic vorticity time rows into `L ^ j' N ^ (-1/4) / 256`. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_finOm (N β sq G Core CK B₀ X L M : ℝ)
    (j' k Lb : ℕ) (T : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) (hsq0 : 0 ≤ sq)
    (hsqG : sq ≤ G) (hG1 : 1 ≤ G)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (hCore : B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3)) ≤ Core) (hCK : 0 ≤ CK)
    (hΨ : 1024 * Core * CK ≤ N ^ (1 / 4 : ℝ)) (hL : 0 ≤ L)
    (hX : X = 4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))))
    (hT : T ≤ B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j') :
    CK * T ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) / 256 := by
  have hN0 : 0 < N := by linarith
  have hβk : β * k ≤ (1 - 80 * β) / 8 := by
    have h := mul_le_mul_of_nonneg_left hk hβ.le
    have e : β * (1 / (8 * β) - 10) = (1 - 80 * β) / 8 := by field_simp; ring
    linarith [h, e]
  have hNX : N * X ≤ 4 * N ^ (-(1 / 2 : ℝ)) := by
    rw [hX]
    have h : N * (4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1)))) =
        4 * (N ^ (1 : ℝ) * N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))) := by
          rw [Real.rpow_one]; ring
    rw [h, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)) (by norm_num)
  have hsq2 : sq * (M * (sq * Lb)) ≤ M * (((Lb : ℝ) + 1) * G ^ 3) := by
    have hLb : (Lb : ℝ) ≤ (Lb : ℝ) + 1 := by linarith
    have hG3 : G * G ≤ G ^ 3 := by nlinarith
    calc sq * (M * (sq * Lb)) = M * ((sq * sq) * Lb) := by ring
      _ ≤ M * ((G * G) * ((Lb : ℝ) + 1)) := by gcongr
      _ ≤ M * (G ^ 3 * ((Lb : ℝ) + 1)) := by gcongr
      _ = M * (((Lb : ℝ) + 1) * G ^ 3) := by ring
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have h1 : T ≤ Core * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by
    refine hT.trans ?_
    calc B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j' = B₀ * (sq * (M * (sq * Lb))) * (N * X) *
          L ^ j' := by ring
      _ ≤ B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3)) * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by gcongr
      _ ≤ Core * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by gcongr
  have h14 : N ^ (1 / 4 : ℝ) * N ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; norm_num
  calc CK * T ≤ CK * (Core * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j') := mul_le_mul_of_nonneg_left h1 hCK
    _ = (1024 * Core * CK) * N ^ (-(1 / 2 : ℝ)) * L ^ j' / 256 := by ring
    _ ≤ N ^ (1 / 4 : ℝ) * N ^ (-(1 / 2 : ℝ)) * L ^ j' / 256 := by gcongr
    _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 256 := by rw [h14]; ring

/-- Leibniz rule for time rows of a product `c g` with `g` supported in `S`. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_smulPt {a b : ℝ} (hab : a < b) (S : Set R2)
    (c g : ℝ → R2 → ℝ)
    (hc : Layer.EnvSmooth (Icc a b) c) (hg : Layer.EnvSmooth (Icc a b) g) (jm k : ℕ) (Ac A : ℕ → ℝ)
    (hAc : ∀ i, 0 ≤ Ac i) (hA : ∀ i, 0 ≤ A i) {t : ℝ} (ht : t ∈ Icc a b)
    (hcb : ∀ i ≤ jm, Analysis.cnormOn S k (fun x ↦
      iteratedDerivWithin i (fun s ↦ c s x) (Icc a b) t) ≤
      ENNReal.ofReal (Ac i))
    (hgb : ∀ i ≤ jm, Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤
      ENNReal.ofReal (A i))
    (hsupp : ∀ s ∈ Icc a b, tsupport (g s) ⊆ S) {j' : ℕ} (hj' : j' ≤ jm) :
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ c s x * g s x) (Icc a b) t) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range (j' + 1),
        (j'.choose i : ℝ) * 2 ^ k * Ac i * A (j' - i)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hLeib : (fun x ↦ iteratedDerivWithin j' (fun s ↦ c s x * g s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ c s x) (Icc a b) t * iteratedDerivWithin (j' - i)
          (fun s ↦ g s x) (Icc a b) t) := by
    funext x
    have hcx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ c s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab c hc x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ g s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab g hg x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU hcx hgx
    have hfg : (fun s ↦ c s x * g s x) = (fun s ↦ c s x) * (fun s ↦ g s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLeib, ← Analysis.cnormOn_univ]
  refine Analysis.cnormOn_le_of_forall fun w hw x _ ↦ ?_
  have hFs : ∀ i, ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin i (fun s ↦ c s y) (Icc a b) t) :=
    fun i ↦ Layer.timeRows_mul_fun_aux_xsmooth hab c hc i t ht
  have hGs : ∀ m, ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin m (fun s ↦ g s y) (Icc a b) t) :=
    fun m ↦ Layer.timeRows_mul_fun_aux_xsmooth hab g hg m t ht
  have hterm_s : ∀ i ∈ Finset.range (j' + 1), ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (j'.choose i : ℝ) *
      (iteratedDerivWithin i (fun s ↦ c s y) (Icc a b) t * iteratedDerivWithin (j' - i)
        (fun s ↦ g s y) (Icc a b) t)) :=
    fun i _ ↦ contDiff_const.mul ((hFs i).mul (hGs (j' - i)))
  rw [Analysis.iterPartial_finset_sum _ _ hterm_s w]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i ≤ jm := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj'
  have hji : j' - i ≤ jm := (Nat.sub_le j' i).trans hj'
  rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases hx : x ∈ closure S
  · have hFb : ∀ v : List (Fin 2), v.length ≤ w.length →
        |iteratedPartialDeriv v (fun y ↦
            iteratedDerivWithin i (fun s ↦ c s y) (Icc a b) t) x| ≤ Ac i :=
      fun v hv ↦ Layer.timeRows_smulFun_aux_closure (hFs i) (hAc i) (hcb i hi') v (hv.trans hw) x hx
    have hGb : ∀ v : List (Fin 2), v.length ≤ w.length →
        |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin (j' - i) (fun s ↦ g s y) (Icc a b) t)
            x| ≤ A (j' - i) := by
      intro v hv
      have h := hgb (j' - i) hji
      rw [← Analysis.cnormOn_univ] at h
      exact Evolution.abs_iterPartial_le_of_cnormOn (hA _) h v (hv.trans hw) x (mem_univ _)
    have key := Layer.timeRows_smulFun_aux_leibniz_pt x w _ _ (Ac i) (A (j' - i)) (hFs i)
        (hGs (j' - i)) hFb hGb
    refine key.trans ?_
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hw
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (hAc i)) (hA _)
  · rw [Layer.timeRows_smulFun_aux_vanish g (fun s hs ↦ hsupp s hs) _ (j' - i) ht w hx, abs_zero]
    exact mul_nonneg (pow_nonneg (by norm_num) k) (mul_nonneg (hAc i) (hA (j' - i)))

/-- A product of presentations vanishes off a set off which its right factor vanishes. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_mulRight {P Q : Analysis.Pres}
    {t : ℝ} {K : Set R2}
    (hQ : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, Q.g l sl t x = 0) :
    ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (Analysis.Pres.mul P Q).g l sl t x = 0 := by
  have hQ0 : ∀ l' x, x ∉ K → Q.g l' 0 t x = 0 := fun l' x hx ↦ hQ l' 0 x hx
  have hQ1 : ∀ l' x, x ∉ K → Q.g l' 1 t x = 0 := fun l' x hx ↦ hQ l' 1 x hx
  intro l sl x hx
  fin_cases sl <;> simp [Analysis.Pres.mul, hQ0 _ x hx, hQ1 _ x hx]

/-- Binomial convolution of time rows of the form `a W ^ n` and `b W ^ n`: at most
`2 ^ j' q w (a + b) W ^ j'`. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_convW (L W q w a b : ℝ) (j' : ℕ) (F G : ℕ → ℝ)
    (hL : 0 ≤ L) (hLW : L ≤ W) (hq : 0 ≤ q) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ n ≤ j', F n ≤ a * W ^ n) (hG : ∀ n ≤ j', G n ≤ b * W ^ n) :
    ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * q * (w * L ^ i) * (F (j' - i) + G (j' - i)) ≤
      2 ^ j' * q * w * (a + b) * W ^ j' := by
  have hW : 0 ≤ W := hL.trans hLW
  have hterm : ∀ i ∈ Finset.range (j' + 1),
      (j'.choose i : ℝ) * q * (w * L ^ i) * (F (j' - i) + G (j' - i)) ≤
      (j'.choose i : ℝ) * (q * w * (a + b) * W ^ j') := by
    intro i hi
    have hij : i ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : F (j' - i) + G (j' - i) ≤ (a + b) * W ^ (j' - i) := by grind
    have h2 : L ^ i * W ^ (j' - i) ≤ W ^ j' := by
      calc L ^ i * W ^ (j' - i) ≤
            W ^ i * W ^ (j' - i) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hLW i)
            (pow_nonneg hW _)
        _ = W ^ j' := by rw [← pow_add, Nat.add_sub_cancel' hij]
    calc (j'.choose i : ℝ) * q * (w * L ^ i) * (F (j' - i) + G (j' - i))
        ≤ (j'.choose i : ℝ) * q * (w * L ^ i) * ((a + b) * W ^ (j' - i)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (j'.choose i : ℝ) * (q * w * (a + b) * (L ^ i * W ^ (j' - i))) := by ring
      _ ≤ (j'.choose i : ℝ) * (q * w * (a + b) * W ^ j') := by gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) = 2 ^ j' := by
    exact_mod_cast Nat.sum_range_choose j'
  rw [hsum]; ring_nf; exact le_rfl

/-- Time derivatives of a field supported in a closed set `K` at all times are supported in `K`. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_sliceSupp {a b : ℝ} (f : ℝ → R2 → ℝ)
    {K : Set R2} (hK : IsClosed K)
    (hvan : ∀ s ∈ Icc a b, tsupport (f s) ⊆ K) {t : ℝ} (ht : t ∈ Icc a b) (j' : ℕ) :
    tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x) (Icc a b) t) ⊆ K := by
  have hz : ∀ x, x ∉ closure K → iteratedDerivWithin j' (fun s ↦ f s x) (Icc a b) t = 0 := by
    intro x hx
    have h := Layer.timeRows_smulFun_aux_vanish f hvan (fun _ ↦ (1 : ℝ)) j' ht [] hx
    simpa [iteratedPartialDeriv_word] using h
  intro x hx
  by_contra hxK
  have hxc : x ∉ closure K := by rwa [hK.closure_eq]
  have hV : IsOpen (closure K)ᶜ := isClosed_closure.isOpen_compl
  have : x ∉ tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x) (Icc a b) t) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact Filter.eventuallyEq_of_mem (hV.mem_nhds hxc) fun y hy ↦ hz y hy
  exact this hx

/-- Arithmetic comparing two digit-bounds of the quadratic time rows. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_digS (Cs bXs Cq bXq PC P D N lk lk1 Wn : ℝ)
    (hPC0 : 0 ≤ PC) (hP : 0 ≤ P) (hD : 0 ≤ D) (hN : 0 < N) (hlk : 0 ≤ lk) (hWn : 0 ≤ Wn)
    (hCq : 0 ≤ Cq * bXq)
    (hCs : Cs * bXs ≤ Cq * bXq) (hPCle : PC ≤ P * Wn) (hlkle : lk ≤ lk1) :
    Cs * bXs * (PC * D / N * lk) ≤ (Cq * bXq * (P * D / N * lk1)) * Wn := by
  have h1 : PC * D / N * lk ≤ (P * Wn) * D / N * lk1 := by
    have : PC * D / N * lk = PC * (D / N * lk) := by ring
    have : (P * Wn) * D / N * lk1 = (P * Wn) * (D / N * lk1) := by ring
    have hDN : 0 ≤ D / N * lk := by positivity
    calc PC * D / N * lk = PC * (D / N * lk) := by ring
      _ ≤ (P * Wn) * (D / N * lk) := mul_le_mul_of_nonneg_right hPCle hDN
      _ ≤ (P * Wn) * (D / N * lk1) := by gcongr
      _ = (P * Wn) * D / N * lk1 := by ring
  calc Cs * bXs * (PC * D / N * lk) ≤ (Cq * bXq) * ((P * Wn) * D / N * lk1) :=
        mul_le_mul hCs h1 (by positivity) hCq
    _ = (Cq * bXq * (P * D / N * lk1)) * Wn := by ring

/-- Reassociation of a product in the quadratic time rows. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_assocW (Cq bXe P W D N l : ℝ) :
    (Cq * bXe * (P * D / N * l)) * W = Cq * bXe * ((P * W) * D / N * l) := by ring

/-- Final arithmetic of the quadratic swirl time rows. -/
theorem time_rates_force_good_quad_ring_s_for_2_aux_finS (t2j t2k cw a5 a6 W R5 R6 K C : ℝ)
    (h22 : t2j * t2k ≤ K) (hcw : cw ≤ C) (hcw0 : 0 ≤ cw) (ht0 : 0 ≤ t2j * t2k) (h5 : a5 * W ≤ R5)
    (h6 : a6 * W ≤ R6)
    (ha5 : 0 ≤ a5 * W) (ha6 : 0 ≤ a6 * W) :
    t2j * t2k * cw * (a5 + a6) * W ≤ K * C * (R5 + R6) := by
  have hK : 0 ≤ K := ht0.trans h22
  calc t2j * t2k * cw * (a5 + a6) * W = (t2j * t2k) * cw * (a5 * W + a6 * W) := by ring
    _ ≤ K * C * (R5 + R6) := by
        exact mul_le_mul (mul_le_mul h22 hcw hcw0 hK) (add_le_add h5 h6) (by linarith)
            (mul_nonneg hK (hcw0.trans hcw))

/-- Under the amplitude bound `envScale 1 ≤ 64 N ^ (-1 + β)`. -/
private theorem time_rates_force_good_quad_ring_s_pot_3_aux_env1 (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (hA : AmpBound p R) (hN : 0 < p.N) : ∀ t ∈ Icc B.tIn B.τ, envScale p R 1 t ≤
      64 * p.N ^ (-1 + p.β) := by
  intro t ht
  have h := (hA t ht).2
  unfold envScale
  have e : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by simp
  rw [e, mul_one]
  have hpark0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hN.le _
  have h' : R.growth t * p.thetaSeed ≤ _ := h
  unfold Layer.LayerParams.thetaPark at h'
  linarith [h', hpark0]

/-- Arithmetic of the quadratic torque time rows, ending in a constant times
`Lg ^ (...) L ^ j' r₀⁻³ N ^ (-7/4 - 16β)`. -/
private theorem time_rates_force_good_quad_ring_s_pot_3_aux_arith2 (mm j' m0 : ℕ)
    (hsum : j' + mm = m0)
    {β N Lg L Kb Cg CΩ KM0 CW gjp g1 r0 σ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) (hm0 : (m0 : ℝ) + 1 ≤ 1 / (8 * β) - 9)
    (hN : 1 ≤ N) (hLg : 1 ≤ Lg) (hL : 1 ≤ L) (hKb : 1 ≤ Kb) (hCg : 0 ≤ Cg) (hCΩ : 1 ≤ CΩ)
    (hKM0 : 0 ≤ KM0) (hCW : 0 ≤ CW)
    (hg1 : 0 ≤ g1) (hgjp : 0 ≤ gjp) (hgjp1 : gjp ≤ g1)
    (hg1N : g1 ≤ 64 * N ^ (-1 + β)) (hr0 : 0 < r0)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ Lg ^ Cg) (hj'm : j' ≤ m0) (hmm : mm ≤ m0) :
    (2 ^ mm * 2 ^ j' * (((j' : ℝ) + 1) * (KM0 * (CΩ * Lg ^ CΩ) ^ 2 * gjp * g1 * N ^ (2 * β)) * CW *
        (2 * ((L + Kb * Lg ^ Kb * L * σ) * N ^ (2 * β))) ^ j')) * (N ^ (2 * β)) ^ mm ≤
      (2 ^ m0 * 2 ^ m0 * ((m0 : ℝ) + 1) * CW * KM0 * 4096 * 2 ^ m0 * (1 + Kb) ^
        m0 * r0 ^ 3 * CΩ ^ 2 + 1) *
        Lg ^ (2 * CΩ + (Kb + Cg) * m0) * L ^ j' * r0⁻¹ ^ 3 * N ^ (-(7 / 4 : ℝ) - 16 * β) := by
  have hN0 : 0 < N := by linarith
  have hLg0 : 0 ≤ Lg := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hpow : (N ^ (2 * β)) ^ (j' + mm + 1) * (gjp * g1) ≤ 4096 * N ^ (-(7 / 4 : ℝ) - 16 * β) := by
    have h1 : (N ^ (2 * β)) ^ (j' + mm + 1) = N ^ (2 * β * ((m0 : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      have : ((j' + mm + 1 : ℕ) : ℝ) = (m0 : ℝ) + 1 := by rw [← hsum]; push_cast; ring
      rw [this]
    have h2 : N ^ (2 * β * ((m0 : ℝ) + 1)) ≤ N ^ (1 / 4 - 18 * β) := by
      apply Real.rpow_le_rpow_of_exponent_le hN
      have : 2 * β * ((m0 : ℝ) + 1) ≤ 2 * β * (1 / (8 * β) - 9) :=
        mul_le_mul_of_nonneg_left hm0 (by linarith)
      have e : 2 * β * (1 / (8 * β) - 9) = 1 / 4 - 18 * β := by field_simp; ring
      linarith
    have h3 : gjp * g1 ≤ (64 * N ^ (-1 + β)) * (64 * N ^ (-1 + β)) :=
      mul_le_mul (hgjp1.trans hg1N) hg1N hg1 (by positivity)
    have ha2 : N ^ (-1 + β) * N ^ (-1 + β) = N ^ (-2 + 2 * β) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have h4 : (64 * N ^ (-1 + β)) * (64 * N ^ (-1 + β)) = 4096 * N ^ (-2 + 2 * β) := by linarith
    rw [h1]
    have h5 : N ^ (1 / 4 - 18 * β) * N ^ (-2 + 2 * β) = N ^ (-(7 / 4 : ℝ) - 16 * β) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    calc N ^ (2 * β * ((m0 : ℝ) + 1)) * (gjp * g1) ≤
          N ^ (1 / 4 - 18 * β) * (4096 * N ^ (-2 + 2 * β)) := by
          rw [← h4]; exact mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 4096 * (N ^ (1 / 4 - 18 * β) * N ^ (-2 + 2 * β)) := by ring
      _ = 4096 * N ^ (-(7 / 4 : ℝ) - 16 * β) := by rw [h5]
  have hLr : L + Kb * Lg ^ Kb * L * σ ≤ (1 + Kb) * Lg ^ (Kb + Cg) * L := by
    have h1 : Kb * Lg ^ Kb * L * σ ≤ Kb * Lg ^ (Kb + Cg) * L := by
      calc Kb * Lg ^ Kb * L * σ ≤
            Kb * Lg ^ Kb * L * Lg ^ Cg := mul_le_mul_of_nonneg_left hσ (by positivity)
        _ = Kb * Lg ^ (Kb + Cg) * L := by rw [Real.rpow_add (by linarith)]; ring
    have h2 : L ≤ 1 * Lg ^ (Kb + Cg) * L := by
      rw [one_mul]; exact le_mul_of_one_le_left hL0 (Real.one_le_rpow hLg (by positivity))
    calc L + Kb * Lg ^ Kb * L * σ ≤ 1 * Lg ^ (Kb + Cg) * L + Kb * Lg ^ (Kb + Cg) *
          L := add_le_add h2 h1
      _ = (1 + Kb) * Lg ^ (Kb + Cg) * L := by ring
  have hLr0 : 0 ≤ L + Kb * Lg ^ Kb * L * σ := by positivity
  have hLrj : (L + Kb * Lg ^ Kb * L * σ) ^ j' ≤ (1 + Kb) ^ m0 * Lg ^ ((Kb + Cg) * m0) * L ^ j' := by
    calc (L + Kb * Lg ^ Kb * L * σ) ^ j' ≤
          ((1 + Kb) * Lg ^ (Kb + Cg) * L) ^ j' := pow_le_pow_left₀ hLr0 hLr j'
      _ = (1 + Kb) ^ j' * (Lg ^ (Kb + Cg)) ^ j' * L ^ j' := by rw [mul_pow, mul_pow]
      _ ≤ (1 + Kb) ^ m0 * (Lg ^ (Kb + Cg)) ^ m0 * L ^ j' := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_right₀ (by linarith) hj'm)
            (pow_le_pow_right₀ (Real.one_le_rpow hLg (by positivity)) hj'm) (by positivity)
              (by positivity)
      _ = (1 + Kb) ^ m0 * Lg ^ ((Kb + Cg) * m0) * L ^ j' := by
          rw [← Real.rpow_natCast (Lg ^ (Kb + Cg)) m0, ← Real.rpow_mul hLg0]
  have hKp : (CΩ * Lg ^ CΩ) ^ 2 ≤ CΩ ^ 2 * Lg ^ (2 * CΩ) := by
    rw [mul_pow, ← Real.rpow_natCast (Lg ^ CΩ) 2, ← Real.rpow_mul hLg0]
    apply le_of_eq; congr 1; congr 1; push_cast; ring
  have h2mm : (2 : ℝ) ^ mm ≤ 2 ^ m0 := pow_le_pow_right₀ (by norm_num) hmm
  have h2j : (2 : ℝ) ^ j' ≤ 2 ^ m0 := pow_le_pow_right₀ (by norm_num) hj'm
  have hj1 : (j' : ℝ) + 1 ≤ (m0 : ℝ) + 1 := by cas
  have eL :
      (2 ^ mm * 2 ^ j' * (((j' : ℝ) + 1) *
        (KM0 * (CΩ * Lg ^ CΩ) ^ 2 * gjp * g1 * N ^ (2 * β)) * CW *
        (2 * ((L + Kb * Lg ^ Kb * L * σ) * N ^ (2 * β))) ^ j')) * (N ^ (2 * β)) ^ mm =
      (2 ^ mm * 2 ^ j' * ((j' : ℝ) + 1) * KM0 * CW * 2 ^ j') * (CΩ * Lg ^ CΩ) ^ 2 *
        ((N ^ (2 * β)) ^ (j' + mm + 1) * (gjp * g1)) * (L + Kb * Lg ^ Kb * L * σ) ^ j' := by
    simp only [mul_pow, pow_add, pow_one]; ring
  rw [eL]
  have hA : 2 ^ mm * 2 ^ j' * ((j' : ℝ) + 1) * KM0 * CW * 2 ^ j' ≤
      2 ^ m0 * 2 ^ m0 * ((m0 : ℝ) + 1) * KM0 * CW * 2 ^ m0 := by
    gcongr
  have hB :=
    mul_le_mul (mul_le_mul (mul_le_mul hA hKp (by positivity) (by positivity)) hpow
        (by positivity) (by positivity))
    hLrj (by positivity) (by positivity)
  refine hB.trans ?_
  have er : r0 ^ 3 * r0⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow]
  have eLg : Lg ^ (2 * CΩ) * Lg ^ ((Kb + Cg) * m0) = Lg ^ (2 * CΩ + (Kb + Cg) * m0) := by cas
  have hX0 : 0 ≤ Lg ^ (2 * CΩ + (Kb + Cg) * ↑m0) * L ^ j' * r0⁻¹ ^ 3 * N ^
      (-(7 / 4 : ℝ) - 16 * β) := by positivity
  calc 2 ^ m0 * 2 ^ m0 * ((m0 : ℝ) + 1) * KM0 * CW * 2 ^ m0 * (CΩ ^ 2 * Lg ^ (2 * CΩ)) *
        (4096 * N ^ (-(7 / 4 : ℝ) - 16 * β)) *
        ((1 + Kb) ^ m0 * Lg ^ ((Kb + Cg) * m0) * L ^ j')
      = (2 ^ m0 * 2 ^ m0 * ((m0 : ℝ) + 1) * CW * KM0 * 4096 * 2 ^ m0 * (1 + Kb) ^
        m0 * r0 ^ 3 * CΩ ^ 2) *
        (Lg ^ (2 * CΩ + (Kb + Cg) * ↑m0) * L ^ j' * r0⁻¹ ^ 3 * N ^ (-(7 / 4 : ℝ) - 16 * β)) := by
        grind
    _ ≤ _ := by linarith

/-- Time rows of the zero-mode quadratic torque of piece `jp`: its `j'`-th time derivatives are
supported in the core and have `C^{m0 - j'}` norm at most
`Cb (log N) ^ Cb L ^ j' r₀⁻³ N ^ (-7/4 - 16β)`. -/
theorem time_rates_force_good_quad_ring_s_pot_3_aux_bilin (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr Cb : ℝ, 0 ≤ Cb ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          (ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦
            Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) ∧
            HasCompactSupport (fun x ↦
              iteratedDerivWithin j' (fun s ↦
                Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x)
              (Icc B.tIn B.τ) t) ∧
            tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦
              Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x)
              (Icc B.tIn B.τ) t) ⊆
              Metric.closedBall 0 g.R₀) ∧
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x)
            (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cb * Real.log p.N ^ Cb * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^
              (-(7 / 4 : ℝ) - 16 * p.β)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, le_rfl, fun p hp ↦ absurd (And.intro (hp ▸ p.β_pos) (hp ▸ p.β_le)) hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  clear_value Mβ m0β
  obtain ⟨Cω, hCω0, N₁, hETR⟩ := envTimeRows_pieces_ring g Pr β Cg hCg (m0β + 1)
  obtain ⟨Cx, Ck, hCk1, hCkmono, N₂, hkin⟩ := EulerBlowup.Ring.Layer.timeRows_kin_ring g β Cg hCg
  have hPMf := fun jm ↦ timeRows_PMweights_ring g jm m0β Mβ
  choose Cwf hCwf0 hCwf using hPMf
  obtain ⟨N7, _⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨N8, hN8⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by positivity)
  set CΩ : ℝ := ∑ k ∈ Finset.range (m0β + 2), Cω k + 1 with hCΩ
  set CW : ℝ := ∑ k ∈ Finset.range (m0β + 1), Cwf k with hCW
  set Kb : ℝ := Ck m0β with hKb
  set Lb : ℝ := (2 : ℝ) ^ Mβ with hLb
  set KM0 : ℝ := (Lb + 1) * (Lb + 1) *
      (2 * (2 ^ (m0β + 1) * 4 ^ m0β * (2 * ((Mβ : ℝ) + 1)))) with hKM0
  set A₀ : ℝ := 2 ^ m0β * 2 ^ m0β * ((m0β : ℝ) + 1) * CW * KM0 * 4096 * 2 ^ m0β * (1 + Kb) ^ m0β *
      g.r₀ ^ 3 * CΩ ^ 2 + 1 with hA₀
  set Cb : ℝ := max A₀ (2 * CΩ + (Kb + Cg) * m0β) with hCbdef
  have hCω_le : ∀ k ≤ m0β + 1, Cω k ≤ CΩ := by
    intro k hk
    rw [hCΩ]
    have := Finset.single_le_sum (f := Cω) (fun i _ ↦ hCω0 i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith
  have hCΩ1 : 1 ≤ CΩ := by
    rw [hCΩ]; have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (m0β + 2)) ↦ hCω0 i); linarith
  have hCΩ0 : 0 ≤ CΩ := zero_le_one.trans hCΩ1
  have hCwf_le : ∀ k ≤ m0β, Cwf k ≤ CW := fun k hk ↦ by
    rw [hCW]; exact Finset.single_le_sum (f := Cwf) (fun i _ ↦ hCwf0 i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hCW0 : 0 ≤ CW := by rw [hCW]; exact Finset.sum_nonneg fun i _ ↦ hCwf0 i
  have hKb1 : 1 ≤ Kb := by rw [hKb]; exact (hCk1 m0β).2
  have hKb0 : 0 ≤ Kb := zero_le_one.trans hKb1
  have hLb1 : 1 ≤ Lb := by rw [hLb]; exact one_le_pow₀ (by norm_num)
  have hKM00 : 0 ≤ KM0 := by rw [hKM0]; positivity
  have hr0 := g.r₀_pos
  have hA₀1 : 1 ≤ A₀ := by rw [hA₀]; exact le_add_of_nonneg_left (by positivity)
  have hCbA : A₀ ≤ Cb := le_max_left _ _
  have hCbE : 2 * CΩ + (Kb + Cg) * m0β ≤ Cb := le_max_right _ _
  have hCb0 : 0 ≤ Cb := le_trans (zero_le_one.trans hA₀1) hCbA
  clear_value CΩ CW Kb Lb KM0 A₀ Cb
  refine ⟨max (max N₁ N₂) (max N7 N8), Cb, hCb0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH _ hA _ _ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hpN1 : N₁ ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hpN
  have hpN2 : N₂ ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hpN
  have hpN8 : N8 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hpm0 : p.m0 = m0β := by simp only [Layer.LayerParams.m0, hpβ, hm0β]
  have hj'm0 : j' ≤ m0β := hpm0 ▸ hj'm
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hH.gauge
  have hwf := hH.wf
  have hτ := hwf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith only [Real.add_one_le_exp (1 : ℝ), hNe]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith only [hlog1]
  have hg1 : 1 ≤ p.gauge Cg := hG.Aflat.1.trans hG.Aflat.2
  have hg0 : 0 ≤ p.gauge Cg := by linarith only [hg1]
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := by linarith only [hL1]
  obtain ⟨hσ, hσ1⟩ := row_G1_aux_sigma p hG hlog1
  have hσg : B.sigma κ ≤ p.gauge Cg := by
    change Real.sqrt (κ * B.Aflat) ≤ p.gauge Cg
    rw [Real.sqrt_le_left hg0]
    have h1 := hG.kappa.2.1; have h2 := hG.Aflat.2; have h3 := hG.kappa.1; have h4 := hG.Aflat.1
    calc κ * B.Aflat ≤ p.gauge Cg * p.gauge Cg := mul_le_mul h1 h2 (by linarith) hg0
      _ = p.gauge Cg ^ 2 := by ring
  have hP : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hγ1 : 1 ≤ p.gammaStar := (hP B.tIn htIn).one_le_γ
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hell0 : 0 < p.ell := p.ell_pos
  set Lg : ℝ := Real.log p.N with hLgdef
  obtain ⟨-, -, hgen⟩ := hkin p hpβ hpN2 R K Nprev hH hA j L hBT
  set bbar : ℝ := Kb * Lg ^ Kb * L with hbbar
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  have hbrows : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hgen a (ha.trans hj') s hs).trans ?_
    have h1 : Ck a ≤ Kb := by rw [hKb]; exact hCkmono a m0β (ha.trans hj'm0)
    have h2 : Lg ^ Ck a ≤ Lg ^ Kb := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : 0 ≤ Ck a := zero_le_one.trans (hCk1 a).2
    calc Ck a * Real.log p.N ^ Ck a * L ^ (a + 1) =
          (Ck a * Lg ^ Ck a) * (L * L ^ a) := by rw [hLgdef, pow_succ]; ring
      _ ≤ (Kb * Lg ^ Kb) * (L * L ^ a) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul h1 h2 (by positivity) hKb0
      _ = bbar * L ^ a := by rw [hbbar]; ring
  have hBT' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBT hj'
  have hpc := hETR p hpβ hpN1 R K Nprev hH hA j' L hBT' hNL bbar hbbar0 hbrows
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  have hLL' : L ≤ Lr := le_add_of_nonneg_right (mul_nonneg hbbar0 hσ)
  have hL'1 : 1 ≤ Lr := hL1.trans hLL'
  have hL'0 : 0 ≤ Lr := by linarith only [hL'1]
  have hlam1 : (1 : ℝ) ≤ lam := Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hlam0 : (0 : ℝ) ≤ lam := by linarith only [hlam1]
  have hℓinv : p.ell⁻¹ = lam := by
    rw [hlam]; unfold Layer.LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hℓ2le : 2 * (p.gammaStar * p.ell) ≤ 1 := by
    have h := hN8 p.N hpN8
    rw [← hpβ] at h
    have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hγg
    have h2 : 2 * p.gammaStar ≤ lam := le_trans (by linarith only [hγg']) h
    calc 2 * (p.gammaStar * p.ell) = (2 * p.gammaStar) * p.ell := by ring
      _ ≤ lam * p.ell := mul_le_mul_of_nonneg_right h2 hell0.le
      _ = 1 := by rw [← hℓinv, inv_mul_cancel₀ hell0.ne']
  have hlamPow : ∀ k : ℕ, Layer.lamPow p k = lam ^ k := fun k ↦ by
    rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  set ζ : ℝ := Lr * lam with hζ
  have hζ0 : 0 ≤ ζ := mul_nonneg hL'0 hlam0
  have hLrζ : Lr ≤ ζ := by rw [hζ]; exact le_mul_of_one_le_right hL'0 hlam1
  have hLζ : L ≤ ζ := hLL'.trans hLrζ
  have hζ2 : ζ ≤ 2 * ζ := by linarith only [hζ0]
  obtain ⟨ρ', hρ', hseed⟩ := seedSupp_closedBall_ring Pr p R K Nprev Cg hH
  set ρ : ℝ := max ρ' (p.gammaStar * p.ell / 2)
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hρlt : ρ < p.gammaStar * p.ell :=
    max_lt hρ' (by have := mul_pos (lt_of_lt_of_le one_pos hγ1) hell0; linarith only [this])
  have h2ρ : 2 * ρ ≤ 2 := by linarith only [hρlt, hℓ2le]
  have hρR : ρ ≤ g.R₀ := by
    have h1 := (hP B.tIn htIn).ℓ'_le
    have h2 : ell0Ring g p.gammaStar K.CX ≤ g.R₀ / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 := g.R₀_pos
    linarith only [h1, h2, h3, hρlt]
  have henv0 : ∀ i, ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t' := fun i t' ht' ↦ by
    unfold envScale
    have hth : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    exact mul_nonneg (mul_nonneg (hA t' ht').1 hth) (Real.rpow_nonneg hNpos.le _)
  have henvle : ∀ i, 1 ≤ i → ∀ t' ∈ Icc B.tIn B.τ, envScale p R i t' ≤ envScale p R 1 t' := by
    intro i hi t' ht'
    unfold envScale
    have hth : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    have h1 : p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hN1'
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      exact neg_nonpos.mpr (mul_nonneg p.β_pos.le (by linarith only [this]))
    have h2 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [h2, mul_one]
    exact mul_le_of_le_one_right (mul_nonneg (hA t' ht').1 hth) h1
  set Kp : ℝ := CΩ * Lg ^ CΩ with hKp
  have hKp0 : 0 ≤ Kp := by rw [hKp]; positivity
  set Z : ℕ → Layer.Pres2 := pieceFam Pr p R Nprev jp
  have hZi : ∀ i, i ≤ jp → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev jp i).1 hi
  have hJS := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH
  have hrow : ∀ i, 1 ≤ i → i ≤ jp → ∀ (l' : ℕ) (c : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l' c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (piece Pr p R Nprev i).th.g l' c s' x = 0) ∧
      ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m0β + 1 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦ (piece Pr p R Nprev i).th.g l' c s' x)
          (Icc B.tIn B.τ) t') y| ≤ (Kp * envScale p R i t' * ζ ^ n') * lam ^ u.length := by
    intro i hi1 hij l' c
    have hiM : i ≤ p.M := hij.trans hjpM
    have hz : ∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (piece Pr p R Nprev i).th.g l' c s' x = 0 := by
      intro s' hs' x hx
      obtain ⟨h1, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH s' hs'
      have hx' : x ∉ tsupport ((piece Pr p R Nprev i).th.g l' c s') := fun h ↦
        hx ((Metric.closedBall_subset_closedBall (le_max_left _ _))
          (hseed s' hs' ((h1 i hi1 l' c).1 h)))
      exact image_eq_zero_of_notMem_tsupport hx'
    refine ⟨(hJS i hi1 l' c).1, hz, fun n' hn' t' ht' u hu y ↦ ?_⟩
    have hGb : 0 ≤ Kp * envScale p R i t' * ζ ^ n' * lam ^ u.length := by
      have := henv0 i t' ht'; positivity
    rcases Nat.eq_zero_or_pos l' with hl0 | hl1
    · subst hl0
      have hz0 : (piece Pr p R Nprev i).th.g 0 c = fun _ _ ↦ 0 := by
        funext s' x
        have := (piece_bands_ring Pr p R Nprev i hi1).2.2.2.2.1 c s'
        exact congrFun this x
      rw [hz0]
      have e1 : (fun _ : R2 ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t') =
          fun _ ↦ (0 : ℝ) := by
        funext x; rw [iteratedDerivWithin_const]; simp
      rw [e1]
      have e2 : iteratedPartialDeriv u (fun _ : R2 ↦ (0 : ℝ)) y = 0 := by
        have := Analysis.cnorm_zero_le u.length _ (le_refl (0 : ℝ))
        have h := Analysis.abs_iterPartial_le_of_cnorm_le (le_refl (0 : ℝ)) this u le_rfl y
        exact abs_nonpos_iff.mp h
      rw [e2, abs_zero]; exact hGb
    · have hE := (hpc i hi1 hiM l' hl1 c).1
      obtain ⟨-, -, hb⟩ := trow_O14_s_cyl_1_aux_T_ofETR hE
      refine (hb n' (by omega) t' ht' u hu y).trans ?_
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hlam0 _)
      have hc1 : Cω n' ≤ CΩ := hCω_le n' (by omega)
      have hc2 : Lg ^ Cω n' ≤ Lg ^ CΩ := Real.rpow_le_rpow_of_exponent_le hlog1 hc1
      have he := henv0 i t' ht'
      calc Cω n' * Real.log p.N ^ Cω n' * (L + bbar * B.sigma κ) ^ n' *
            envScale p R i t' * Layer.lamPow p n'
          = (Cω n' * Lg ^ Cω n') * envScale p R i t' * (Lr ^ n' * lam ^ n') := by
            rw [hlamPow, hLgdef, hLr]; ring
        _ ≤ (CΩ * Lg ^ CΩ) * envScale p R i t' * (Lr ^ n' * lam ^ n') := by
            apply mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (by positivity) hCΩ0) he)
            positivity
        _ = Kp * envScale p R i t' * ζ ^ n' := by rw [hKp, hζ, mul_pow]
  set P : Analysis.Pres := (Z jp).th with hPdef
  set Q : Analysis.Pres := Analysis.Pres.add (sumTo Z (jp - 1)).th (sumTo Z jp).th
  have hPeq : P = (piece Pr p R Nprev jp).th := by rw [hPdef, hZi jp le_rfl]
  set GP : ℕ → ℝ → ℝ := fun n' t' ↦ Kp * envScale p R jp t' * ζ ^ n' with hGP
  set G1 : ℕ → ℝ → ℝ := fun n' t' ↦ Kp * envScale p R 1 t' * ζ ^ n' with hG1
  have hGP0 : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ GP n' t' := fun n' _ t' ht' ↦ by
    have := henv0 jp t' ht'; positivity
  have hG10 : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ G1 n' t' := fun n' _ t' ht' ↦ by
    have := henv0 1 t' ht'; positivity
  have hProws := fun l' c ↦ hrow jp hjp le_rfl l' c
  have hZrows : ∀ i < jp, ∀ (l' : ℕ) (c : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) ((Z (i + 1)).th.g l' c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (Z (i + 1)).th.g l' c s' x = 0) ∧
      ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m0β + 1 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦ (Z (i + 1)).th.g l' c s' x) (Icc B.tIn B.τ) t') y| ≤
          G1 n' t' * lam ^ u.length := by
    intro i hi l' c
    rw [hZi (i + 1) (by omega)]
    obtain ⟨s1, z1, b1⟩ := hrow (i + 1) (by omega) (by omega) l' c
    exact ⟨s1, z1, trow_O14_s_cyl_1_aux_T_weak hlam0 b1 (fun n' _ t' ht' ↦ by
      rw [hG1]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (henvle (i + 1) (by omega) t' ht') hKp0)
        (pow_nonneg hζ0 _))⟩
  have hS1 := trow_O14_s_cyl_1_aux_T_sumTh hτ (fun i ↦ Z (i + 1)) hG10 hlam0 (jp - 1)
      (fun i hi ↦ hZrows i (by omega))
  have hS2 := trow_O14_s_cyl_1_aux_T_sumTh hτ (fun i ↦ Z (i + 1)) hG10 hlam0 jp
      (fun i hi ↦ hZrows i hi)
  have hMβ1 : ((jp - 1 : ℕ) : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : jp - 1 ≤ Mβ + 1 := by rw [← hpM]; omega
    exact_mod_cast this
  have hMβ2 : ((jp : ℕ) : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : jp ≤ Mβ + 1 := by rw [← hpM]; omega
    exact_mod_cast this
  set GQ : ℕ → ℝ → ℝ := fun n' t' ↦ (2 * ((Mβ : ℝ) + 1)) * G1 n' t' with hGQ
  have hGQ0 : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ GQ n' t' := fun n' hn' t' ht' ↦ by
    rw [hGQ]; exact mul_nonneg (by positivity) (hG10 n' hn' t' ht')
  have hQrows : ∀ (l' : ℕ) (c : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (Q.g l' c) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → Q.g l' c s' x = 0) ∧
      ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ m0β + 1 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦ Q.g l' c s' x) (Icc B.tIn B.τ) t') y| ≤
          GQ n' t' * lam ^ u.length := by
    intro l' c
    have e : Q.g l' c = fun s' x ↦ (sumTo Z (jp - 1)).th.coef l' c s' x +
        (sumTo Z jp).th.coef l' c s' x := rfl
    rw [e]
    obtain ⟨s1, z1, b1⟩ := trow_O14_s_cyl_1_aux_T_coef (sumTo Z (jp - 1)).th l' c
      (fun n' hn' t' ht' ↦ mul_nonneg (Nat.cast_nonneg _) (hG10 n' hn' t' ht')) hlam0
      (hS1 l' c).1 (hS1 l' c).2.1 (hS1 l' c).2.2
    obtain ⟨s2, z2, b2⟩ := trow_O14_s_cyl_1_aux_T_coef (sumTo Z jp).th l' c
      (fun n' hn' t' ht' ↦ mul_nonneg (Nat.cast_nonneg _) (hG10 n' hn' t' ht')) hlam0
      (hS2 l' c).1 (hS2 l' c).2.1 (hS2 l' c).2.2
    refine ⟨s1.add s2, fun s' hs' x hx ↦ by
      beta_reduce; rw [z1 s' hs' x hx, z2 s' hs' x hx, add_zero],
      trow_O14_s_cyl_1_aux_T_weak hlam0 (trow_O14_s_cyl_1_aux_T_add hτ s1 s2 b1 b2)
        fun n' hn' t' ht' ↦ ?_⟩
    rw [hGQ]
    have h0 := hG10 n' hn' t' ht'
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hMβ1, hMβ2]) h0
  set mm : ℕ := p.m0 - j' with hmm
  have hmm_le : mm ≤ m0β := by rw [hmm, hpm0]; omega
  have hMrows := trow_O14_s_cyl_1_aux_T_mul hτ P Q (imax := mm + 1) hρpos hlam1 hGP0 hGQ0
    (fun l' c ↦ by rw [hPeq]; exact (hProws l' c).1) (fun l' c ↦ (hQrows l' c).1)
    (fun l' c ↦ by rw [hPeq]; exact (hProws l' c).2.1)
    (fun l' c n' hn' t' ht' u hu y ↦ by
      rw [hPeq]; exact (hProws l' c).2.2 n' hn' t' ht' u (by omega) y)
    (fun l' c n' hn' t' ht' u hu y ↦ (hQrows l' c).2.2 n' hn' t' ht' u (by omega) y)
  have hbandsF : ∀ i, (Z (i + 1)).th.L ≤ 2 ^ (i + 1) ∧ (Z (i + 1)).om.L ≤ 2 ^ (i + 1) := by
    intro i
    by_cases hi : i + 1 ≤ jp
    · rw [hZi (i + 1) hi]
      obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
      exact ⟨h1, h2⟩
    · rw [show Z (i + 1) =
          Layer.Pres2.zero from (pjw_s_pot_6_auxdStable Pr p R Nprev jp (i + 1)).2 (by omega)]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hPL : (P.L : ℝ) + 1 ≤ Lb + 1 := by
    rw [hPeq, hLb]
    have h := (piece_bands_ring Pr p R Nprev jp hjp).1
    have h2 : (2 : ℕ) ^ jp ≤ 2 ^ Mβ :=
      Nat.pow_le_pow_right (by norm_num) (by rw [← hpM]; exact hjpM)
    have : ((piece Pr p R Nprev jp).th.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by exact_mod_cast h.trans h2
    linarith only [this]
  have hQL : (Q.L : ℝ) + 1 ≤ Lb + 1 := by
    have e : Q.L = max (sumTo Z (jp - 1)).th.L (sumTo Z jp).th.L := rfl
    have h1 := (Layer.piece_bands_auxLsum hbandsF (jp - 1)).1
    have h2 := (Layer.piece_bands_auxLsum hbandsF jp).1
    have h3 : (2 : ℕ) ^ (jp - 1) ≤ 2 ^ Mβ :=
      Nat.pow_le_pow_right (by norm_num) (by rw [← hpM]; omega)
    have h4 : (2 : ℕ) ^ jp ≤ 2 ^ Mβ :=
      Nat.pow_le_pow_right (by norm_num) (by rw [← hpM]; exact hjpM)
    have hQ' : Q.L ≤ 2 ^ Mβ := by
      rw [e]; exact max_le ((show (sumTo Z (jp - 1)).th.L ≤ 2 ^ (jp - 1) from h1).trans h3)
        ((show (sumTo Z jp).th.L ≤ 2 ^ jp from h2).trans h4)
    have : (Q.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by exact_mod_cast hQ'
    rw [hLb]; linarith only [this]
  set GM : ℕ → ℝ → ℝ := fun n' t' ↦
      KM0 * Kp ^ 2 * envScale p R jp t' * envScale p R 1 t' * (2 * ζ) ^ n' with hGM
  have hGM0 : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ GM n' t' := fun n' _ t' ht' ↦ by
    have := henv0 jp t' ht'; have := henv0 1 t' ht'; positivity
  have hMrows' : Layer.EnvSmooth (Icc B.tIn B.τ) ((Analysis.Pres.mul P Q).g 0 1) ∧
      (∀ s' ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        (Analysis.Pres.mul P Q).g 0 1 s' x = 0) ∧
      ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ u : List (Fin 2), u.length ≤ mm + 1 → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n' (fun s' ↦
              (Analysis.Pres.mul P Q).g 0 1 s' x) (Icc B.tIn B.τ) t') y| ≤
          GM n' t' * lam ^ u.length := by
    obtain ⟨s1, z1, b1⟩ := hMrows 0 1
    refine ⟨s1, z1, trow_O14_s_cyl_1_aux_T_weak hlam0 b1 fun n' hn' t' ht' ↦ ?_⟩
    have hconv := trow_O14_s_cyl_1_aux_conv n' (Kp * envScale p R jp t')
        ((2 * ((Mβ : ℝ) + 1)) * (Kp * envScale p R 1 t'))
      ζ ζ (2 * ζ) (by have := henv0 jp t' ht'; positivity)
        (by have := henv0 1 t' ht'; positivity) hζ0 hζ0 hζ2 hζ2
    have hsum : ∑ i ∈ Finset.range (n' + 1), GP i t' * GQ (n' - i) t' =
        ∑ i ∈ Finset.range (n' + 1),
          Kp * envScale p R jp t' * ζ ^ i *
          ((2 * ((Mβ : ℝ) + 1)) * (Kp * envScale p R 1 t') * ζ ^ (n' - i)) := by
      cas
    have hn1 : ((n' : ℝ) + 1) * 2 ^ n' ≤ 4 ^ m0β := by
      have h1 : ((n' : ℝ) + 1) ≤ 2 ^ n' := by
        have h := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n'))
        exact_mod_cast h
      calc ((n' : ℝ) + 1) * 2 ^ n' ≤
            2 ^ n' * 2 ^ n' := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 ^ n' := by rw [← mul_pow]; norm_num
        _ ≤ 4 ^ m0β := pow_le_pow_right₀ (by norm_num) (hn'.trans hj'm0)
    have hmm2 : (2 : ℝ) ^ (mm + 1) ≤ 2 ^ (m0β + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hej := henv0 jp t' ht'; have he1 := henv0 1 t' ht'
    calc ((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 *
        (2 ^ (mm + 1) * 2 ^ n' * ∑ i ∈ Finset.range (n' + 1), GP i t' * GQ (n' - i) t'))
        ≤ (Lb + 1) * (Lb + 1) * (2 * (2 ^ (m0β + 1) * 2 ^ n' *
            (((n' : ℝ) + 1) * (Kp * envScale p R jp t') *
              ((2 * ((Mβ : ℝ) + 1)) * (Kp * envScale p R 1 t')) * (2 * ζ) ^ n'))) := by
          rw [hsum]
          have hs0 : 0 ≤ ∑ i ∈ Finset.range (n' + 1), Kp * envScale p R jp t' * ζ ^ i *
              ((2 * ((Mβ : ℝ) + 1)) * (Kp * envScale p R 1 t') * ζ ^ (n' - i)) :=
            Finset.sum_nonneg fun i _ ↦ by positivity
          have hQL0 : (0 : ℝ) ≤ (Q.L : ℝ) + 1 := by positivity
          exact mul_le_mul (mul_le_mul hPL hQL hQL0 (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hmm2 (by positivity))
              hconv hs0 (by positivity)) (by norm_num))
            (by positivity) (by positivity)
      _ = (Lb + 1) * (Lb + 1) *
          (2 * (2 ^ (m0β + 1) * (((n' : ℝ) + 1) * 2 ^ n') * (2 * ((Mβ : ℝ) + 1)))) *
            Kp ^ 2 * envScale p R jp t' * envScale p R 1 t' * (2 * ζ) ^ n' := by ring
      _ ≤ (Lb + 1) * (Lb + 1) * (2 * (2 ^ (m0β + 1) * 4 ^ m0β * (2 * ((Mβ : ℝ) + 1)))) *
            Kp ^ 2 * envScale p R jp t' * envScale p R 1 t' * (2 * ζ) ^ n' := by gcongr
      _ = GM n' t' := by rw [hGM, hKM0]
  obtain ⟨hDs, hDb⟩ := trow_O14_s_cyl_1_aux_T_pd hτ hMrows'.1 0 hMrows'.2.2
  have hDz := trow_O14_s_cyl_1_aux_T_pd_zero (a := B.tIn) (b := B.τ) 0 hMrows'.2.1
  obtain ⟨⟨-, hWs, -⟩, -, hWb⟩ := hCwf j' p K L hwf hBT' hL1 hBT.planar.P_le
  have hWs' : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦ B.PMinvR3 p.M s' x) := by
    rw [hpM]; exact hWs
  have hWb' : ∀ a' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mm →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin a' (fun s' ↦ B.PMinvR3 p.M s' x) (Icc B.tIn B.τ) t') y| ≤
        (CW * L ^ a') * lam ^ v.length := by
    intro a' ha t' ht' v hv y hy
    rw [hpM]
    have hy' : y ∈ Metric.ball (0 : R2) 2 := Metric.ball_subset_ball h2ρ hy
    refine ((hWb a' ha t' ht' v (hv.trans hmm_le) y hy').2.1).trans ?_
    calc Cwf j' * L ^ a' ≤ CW * L ^ a' := mul_le_mul_of_nonneg_right (hCwf_le j' hj'm0)
          (by positivity)
      _ ≤ (CW * L ^ a') * lam ^ v.length :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlam1)
  obtain ⟨sE, zE, bE⟩ := trow_O14_s_cyl_1_aux_T_prod hτ hDs hWs' hDz hlam1
    (fun n' hn' t' ht' ↦ mul_nonneg (hGM0 n' hn' t' ht') hlam0)
    (fun a' _ t' _ ↦ mul_nonneg hCW0 (pow_nonneg hL0 _)) hDb hWb' hρpos
  have bE' := trow_O14_s_cyl_1_aux_T_cmul (-1) bE
  have hEq : (fun s x ↦ Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x) =
      fun s x ↦ (-1) * (pd 0 ((Analysis.Pres.mul P Q).g 0 1 s) x * B.PMinvR3 p.M s x) := by
    funext s x
    change (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 p.M t x)
      (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul (Z jp).th
        (Analysis.Pres.add (sumTo Z (jp - 1)).th (sumTo Z jp).th)))).g 0 1 s x = _
    simp only [Analysis.Pres.smulFun, Layer.presGrad, Nat.cast_zero, mul_zero, zero_mul, add_zero,
        one_ne_zero, ↓reduceIte]
    ring
  rw [show (fun x ↦ iteratedDerivWithin j' (fun s ↦
      Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        (-1) * (pd 0 ((Analysis.Pres.mul P Q).g 0 1 s) x * B.PMinvR3 p.M s x)) (Icc
          B.tIn B.τ) t from by
    funext x; exact congrArg (fun F : ℝ → R2 → ℝ ↦
        iteratedDerivWithin j' (fun s ↦ F s x) (Icc B.tIn B.τ) t) hEq]
  have sE' : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      (-1) * (pd 0 ((Analysis.Pres.mul P Q).g 0 1 s) x * B.PMinvR3 p.M s x)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (-1) * (pd 0 ((Analysis.Pres.mul P Q).g 0 1 z.1) z.2 * B.PMinvR3 p.M z.1 z.2))
      (Icc B.tIn B.τ ×ˢ univ)
    exact contDiffOn_const.mul sE
  have zE' : ∀ s ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
      (-1) * (pd 0 ((Analysis.Pres.mul P Q).g 0 1 s) x * B.PMinvR3 p.M s x) = 0 :=
        fun s hs x hx ↦ by
        rw [zE s hs x hx, mul_zero]
  have htsupp := trow_O14_s_cyl_1_aux_T_tsupp zE' j' ht
  refine ⟨⟨Layer.timeRows_mul_fun_aux_xsmooth hτ _ sE' j' t ht, ?_,
      htsupp.trans (Metric.closedBall_subset_closedBall hρR)⟩, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ρ)
      (subset_tsupport _ |>.trans htsupp)
  have hbound := bE' j' le_rfl t ht
  set GE : ℝ := |(-1 : ℝ)| * (2 ^ mm * 2 ^ j' * ∑ i ∈ Finset.range (j' + 1),
      (GM i t * lam) * (CW * L ^ (j' - i))) with hGE
  have hGE0 : 0 ≤ GE := by
    rw [hGE]
    refine mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ ?_))
    have hi' : i ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_nonneg (mul_nonneg (hGM0 i hi' t ht) hlam0) (by positivity)
  have hcn : Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ (-1) * (pd 0 ((Analysis.Pres.mul P Q).g 0 1 s) x * B.PMinvR3 p.M s x))
        (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (GE * lam ^ mm) :=
    Analysis.cnorm_le_of_forall_le fun w hw x ↦
      (hbound w hw x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hw) hGE0)
  refine hcn.trans (ENNReal.ofReal_le_ofReal ?_)
  have hej := henv0 jp t ht; have he1 := henv0 1 t ht
  set Ej : ℝ := KM0 * Kp ^ 2 * envScale p R jp t * envScale p R 1 t * lam with hEj
  have hEj0 : 0 ≤ Ej := by rw [hEj]; positivity
  have hconv := trow_O14_s_cyl_1_aux_conv j' Ej CW (2 * ζ) L (2 * ζ) hEj0 hCW0
      (by linarith only [hζ0]) hL0 le_rfl (hLζ.trans hζ2)
  have hsum : ∑ i ∈ Finset.range (j' + 1), (GM i t * lam) * (CW * L ^ (j' - i)) =
      ∑ i ∈ Finset.range (j' + 1), Ej * (2 * ζ) ^ i * (CW * L ^ (j' - i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hGM, hEj]; ring
  have hGEle : GE * lam ^ mm ≤
      (2 ^ mm * 2 ^ j' * (((j' : ℝ) + 1) * Ej * CW * (2 * ζ) ^ j')) * lam ^ mm := by
    rw [hGE, hsum, abs_neg, abs_one, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconv (by positivity))
        (pow_nonneg hlam0 _)
  refine hGEle.trans ?_
  have h10 : 10 ≤ Nat.floor (1 / (8 * β)) := by
    apply Nat.le_floor
    rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, le_div_iff₀ (by positivity)]
    linarith
  have hm0r : (m0β : ℝ) + 1 ≤ 1 / (8 * p.β) - 9 := by
    rw [hpβ, hm0β, Nat.cast_sub h10]
    have := Nat.floor_le (show (0 : ℝ) ≤ 1 / (8 * β) by positivity)
    push_cast
    linarith
  have hσg' : B.sigma κ ≤ Lg ^ Cg := hσg
  have har := time_rates_force_good_quad_ring_s_pot_3_aux_arith2 mm j' m0β (by omega) p.β_pos p.β_le
      hm0r hN1' hlog1 hL1
    hKb1 hCg hCΩ1 hKM00 hCW0 (henv0 1 t ht) (henv0 jp t ht) (henvle jp hjp t ht)
    (time_rates_force_good_quad_ring_s_pot_3_aux_env1 p R hA (lt_of_lt_of_le one_pos hN1') t ht) hr0
      hσ hσg' hj'm0 hmm_le
  rw [hEj, hKp, hζ, hLr, hbbar]
  refine har.trans ?_
  have hX0 : 0 ≤ L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by positivity
  have hLgE : Lg ^ (2 * CΩ + (Kb + Cg) * m0β) ≤ Lg ^ Cb :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hCbE
  have hA₀' : 2 ^ m0β * 2 ^ m0β * ((m0β : ℝ) + 1) * CW * KM0 * 4096 * 2 ^ m0β * (1 + Kb) ^ m0β *
      g.r₀ ^ 3 * CΩ ^ 2 + 1 ≤ Cb := by
    rw [← hA₀]; exact hCbA
  calc (2 ^ m0β * 2 ^ m0β * ((m0β : ℝ) + 1) * CW * KM0 * 4096 * 2 ^ m0β * (1 + Kb) ^ m0β *
        g.r₀ ^ 3 * CΩ ^ 2 + 1) *
        Lg ^ (2 * CΩ + (Kb + Cg) * m0β) * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
      = (2 ^ m0β * 2 ^ m0β * ((m0β : ℝ) + 1) * CW * KM0 * 4096 * 2 ^ m0β * (1 + Kb) ^ m0β *
        g.r₀ ^ 3 * CΩ ^ 2 + 1) *
        Lg ^ (2 * CΩ + (Kb + Cg) * m0β) *
          (L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) := by ring
    _ ≤ Cb * Lg ^ Cb * (L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA₀' hLgE (by positivity) hCb0
    _ = Cb * Real.log p.N ^ Cb * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by
      rw [hLgdef]; ring

end Layer
end Ring
end EulerBlowup
