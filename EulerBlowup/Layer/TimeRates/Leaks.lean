/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import BoussinesqBlowup.Layer.TimeRates.Force.Leak
import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear.CorrectorRows
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.TimeRates.Amplitudes.InverseRadius
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.Sources

public import EulerBlowup.Layer.TimeRates.Leaks.VelocityError

/-!
# Time rates of the leak terms

Time rates of the two leak terms of the good force (`time_rates_force_good_leakSelf_ring`,
`time_rates_force_good_leakOlder_ring`): past a threshold in `N`, the `j'`-th time derivatives of
the swirl and vorticity leaks have combined norm at most `L ^ j' N ^ (-1/4) / 8`. The velocity error
of a presentation has time rows (`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakRows`), and
each leak pair, the advection of a realized presentation by the velocity error of another with the
stretching correction, is bounded through Leibniz rules for products and advections
(`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_pair`). The velocity error as a cutoff source and
the time rows of the remainder presentation are in
`EulerBlowup.Layer.TimeRates.Leaks.VelocityError`.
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

/-- Final arithmetic of the leak time rows. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_finalArith
    (Cw CK CKS Cp CpS Crj CrS C₁ Γ LQ G0 Λ₁ Θn Nm P N : ℝ)
    (J JK jtop imax e₁ : ℕ) (hCw : 0 ≤ Cw) (hCK : 0 ≤ CK) (hCKS : CK ≤ CKS) (hCp : 0 ≤ Cp)
    (hCpS : Cp ≤ CpS)
    (hCr : 0 ≤ Crj) (hCrS : Crj ≤ CrS) (hC₁ : 0 ≤ C₁) (hΓ : 1 ≤ Γ) (hLQ : 1 ≤ LQ)
    (hG0 : 0 ≤ G0) (hΛ : 0 ≤ Λ₁)
    (hΘ : 0 ≤ Θn) (hNm : 0 ≤ Nm) (hP0 : 0 ≤ P) (hP : P ≤ Γ) (hN : 0 < N) (hJ : J ≤ jtop)
    (hJK : JK ≤ imax) :
    Cw * (CK * (Cp * (Crj * Γ ^ jtop) * (C₁ * Γ ^ e₁ * LQ ^ e₁ * G0 * Λ₁)) *
        ((1 + 2 ^ (JK + 2) * (P / N) * N) ^ J) ^ 2 * Θn * Nm) ≤
      (Cw * CKS * CpS * CrS * C₁ * 2 ^ (2 * jtop * (imax + 3))) * Γ ^ (e₁ + 3 * jtop) * LQ ^
        (e₁ + 3 * jtop) * G0 * Nm * Λ₁ * Θn := by
  have hN0 : N ≠ 0 := hN.ne'
  have e0 : 2 ^ (JK + 2) * (P / N) * N = 2 ^ (JK + 2) * P := by field_simp
  rw [e0]
  have hbase : 1 + 2 ^ (JK + 2) * P ≤ 2 ^ (JK + 3) * Γ := by
    have h2 : (1 : ℝ) ≤ 2 ^ (JK + 2) := one_le_pow₀ (by norm_num)
    have : 1 + 2 ^ (JK + 2) * P ≤ 2 ^ (JK + 2) * (1 + P) := by nlinarith
    calc 1 + 2 ^ (JK + 2) * P ≤ 2 ^ (JK + 2) * (1 + P) := this
      _ ≤ 2 ^ (JK + 2) * (2 * Γ) := by gcongr; linarith
      _ = 2 ^ (JK + 3) * Γ := by ring
  have hsq : ((1 + 2 ^ (JK + 2) * P) ^ J) ^ 2 ≤ 2 ^ (2 * jtop * (imax + 3)) * Γ ^ (2 * jtop) := by
    calc ((1 + 2 ^ (JK + 2) * P) ^ J) ^ 2 ≤ ((2 ^ (JK + 3) * Γ) ^ J) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ ((JK + 3) * (2 * J)) * Γ ^ (2 * J) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ 2 ^ (2 * jtop * (imax + 3)) * Γ ^ (2 * jtop) := by
          have hexp : (JK + 3) * (2 * J) ≤ 2 * jtop * (imax + 3) :=
            calc (JK + 3) * (2 * J) ≤
                  (imax + 3) * (2 * jtop) := Nat.mul_le_mul (by omega) (by omega)
              _ = 2 * jtop * (imax + 3) := by ring
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hexp) (pow_le_pow_right₀ hΓ (by omega))
              (by positivity)
            (by positivity)
  have hLQe : LQ ^ e₁ ≤ LQ ^ (e₁ + 3 * jtop) := pow_le_pow_right₀ hLQ (by omega)
  have hCKS0 : 0 ≤ CKS := hCK.trans hCKS
  have hCpS0 : 0 ≤ CpS := hCp.trans hCpS
  have hCrS0 : 0 ≤ CrS := hCr.trans hCrS
  have hΓe : Γ ^ jtop * Γ ^ e₁ * Γ ^ (2 * jtop) = Γ ^ (e₁ + 3 * jtop) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  calc Cw * (CK * (Cp * (Crj * Γ ^ jtop) * (C₁ * Γ ^ e₁ * LQ ^ e₁ * G0 * Λ₁)) *
      ((1 + 2 ^ (JK + 2) * P) ^ J) ^ 2 * Θn * Nm)
      = (Cw * CK * Cp * Crj * C₁) * ((1 + 2 ^ (JK + 2) * P) ^ J) ^ 2 *
        (Γ ^ jtop * Γ ^ e₁) * LQ ^ e₁ *
          (G0 * Nm * Λ₁ * Θn) := by ring
    _ ≤ (Cw * CKS * CpS * CrS * C₁) * (2 ^ (2 * jtop * (imax + 3)) * Γ ^ (2 * jtop)) *
        (Γ ^ jtop * Γ ^ e₁) *
          LQ ^ (e₁ + 3 * jtop) * (G0 * Nm * Λ₁ * Θn) := by
        gcongr
    _ = (Cw * CKS * CpS * CrS * C₁ * 2 ^ (2 * jtop * (imax + 3))) *
        (Γ ^ jtop * Γ ^ e₁ * Γ ^ (2 * jtop)) *
          LQ ^ (e₁ + 3 * jtop) * G0 * Nm * Λ₁ * Θn := by ring
    _ = _ := by rw [hΓe]

/-- Time rows of the velocity error of a presentation: its `n`-th time derivatives have `C^m` norm
at most `CD gauge ^ eD (L + 1) ^ eD G0 N ^ m (N ^ (2β) / N) ^ (M + 1) (N L + ρ) ^ n`. -/
theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakRows (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (β Cg : ℝ) (imax Mq jtop : ℕ)
    (himax : 2 * Mq + 2 + (jtop + 1) ≤ imax) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∃ eD : ℕ, ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
    Nthr ≤ p.N → p.M = Mq →
    ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
    ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → j + 1 ≤ jtop →
    ∀ (Q : Layer.Pres2) (Gq : ℕ → ℝ → ℝ) (G0 : ℝ) (ρ : ℝ), 0 ≤ ρ → 0 ≤ G0 → (∀ i t, 0 ≤ Gq i t) →
      (∀ i ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ, Gq i t ≤ G0 * ρ ^ i) →
      (∀ (q : Fin 2) (s : ℝ), Q.om.g 0 q s = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → ∀ q, Layer.EnvTimeRows (Icc B.tIn B.τ) (Q.om.g l q) (p.gammaStar * p.ell)
        (fun i t ↦ Gq i t * l) (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax) →
    ∀ c : Fin 2, ∃ Dt : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc B.tIn B.τ) Dt ∧
      (∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, ‖x‖ ≤ 2 * g.R₀ →
        Dt s x = (Def46r.vEx B Kop R p.N Q s x - Def46r.vMf B R p.N Q s x) c) ∧
      ∀ n ≤ j + 1, ∀ m, m + 2 * Mq + 2 + (j + 1) ≤ imax → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ Dt s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (CD * p.gauge Cg ^ eD * ((Q.om.L : ℝ) + 1) ^ eD * G0 * p.N ^ m *
            (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) * (p.N * L + ρ) ^ n) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, le_rfl, 0, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨C₁, hC₁0, e₁, N₁, hR1⟩ :=
    time_rates_force_good_leakSelf_ring_s_lit3_1_aux_rsumRows g β Cg imax Mq jtop
  choose Cp hCp0 hCp using time_rates_force_good_leakSelf_ring_s_lit3_1_aux_srcRows
  choose Cr hCr0 hCr using fun jm ↦ timeRows_radInv_ring g jm imax
  choose CK hCK0
      hCK using time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_KN_movingNode_cnorm_rows g Kop hK
  obtain ⟨Cw, hCw0, hW⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_witness g imax
  obtain ⟨Na, hNa⟩ := Layer.polylog_absorb 1 Cg 1 one_pos
  set CpS : ℝ := ∑ J ∈ Finset.range (jtop + 1), ∑ Kx ∈ Finset.range (imax + 1), Cp J Kx
  set CKS : ℝ := ∑ J ∈ Finset.range (jtop + 1), ∑ Kx ∈ Finset.range (imax + 1), CK J Kx
  set CrS : ℝ := ∑ jm ∈ Finset.range (jtop + 1), Cr jm
  have hCpS0 : 0 ≤ CpS := Finset.sum_nonneg fun J _ ↦ Finset.sum_nonneg fun Kx _ ↦ hCp0 J Kx
  have hCKS0 : 0 ≤ CKS := Finset.sum_nonneg fun J _ ↦ Finset.sum_nonneg fun Kx _ ↦ hCK0 J Kx
  have hCrS0 : 0 ≤ CrS := Finset.sum_nonneg fun jm _ ↦ hCr0 jm
  have hCple : ∀ J ≤ jtop, ∀ Kx ≤ imax, Cp J Kx ≤ CpS := by
    intro J hJ Kx hKx
    calc Cp J Kx ≤ ∑ Kx' ∈ Finset.range (imax + 1), Cp J Kx' :=
          Finset.single_le_sum (fun i _ ↦ hCp0 J i) (Finset.mem_range.mpr (by omega))
      _ ≤ CpS := Finset.single_le_sum (f := fun J' ↦ ∑ Kx' ∈ Finset.range (imax + 1), Cp J' Kx')
          (fun J' _ ↦ Finset.sum_nonneg fun i _ ↦ hCp0 J' i) (Finset.mem_range.mpr (by omega))
  have hCKle : ∀ J ≤ jtop, ∀ Kx ≤ imax, CK J Kx ≤ CKS := by
    intro J hJ Kx hKx
    calc CK J Kx ≤ ∑ Kx' ∈ Finset.range (imax + 1), CK J Kx' :=
          Finset.single_le_sum (fun i _ ↦ hCK0 J i) (Finset.mem_range.mpr (by omega))
      _ ≤ CKS := Finset.single_le_sum (f := fun J' ↦ ∑ Kx' ∈ Finset.range (imax + 1), CK J' Kx')
          (fun J' _ ↦ Finset.sum_nonneg fun i _ ↦ hCK0 J' i) (Finset.mem_range.mpr (by omega))
  have hCrle : ∀ jm ≤ jtop, Cr jm ≤ CrS := fun jm hjm ↦
    Finset.single_le_sum (fun i _ ↦ hCr0 i) (Finset.mem_range.mpr (by omega))
  set Cbig : ℝ := Cw * CKS * CpS * CrS * C₁ * (2 : ℝ) ^ (2 * jtop * (imax + 3)) with hCbig
  have hCbig0 : 0 ≤ Cbig := by positivity
  refine ⟨Cbig, hCbig0, e₁ + 3 * jtop, max N₁ (max Na (Real.exp 1)), ?_⟩
  intro p hpβ hpN hpM κ B R K Nprev hS hA j L hBg hjt Q Gq G0 ρ hρ hG0 hGq0 hGqle hz hEnv c
  have hN1' : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hNa' : Na ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans hpN)
  have hG := hS.gauge
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hΓ1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hΓ0 : 0 ≤ p.gauge Cg := zero_le_one.trans hΓ1
  have hP1 := K.P_one
  have hPΓ : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := K.P_one.trans hBg.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hΓN : p.gauge Cg ≤ p.N := by
    have := hNa p.N hNa'; rw [one_mul, Real.rpow_one] at this; exact this
  have hr0N : g.r₀⁻¹ ≤ p.N := hS.r0_gauge.2.trans hΓN
  have hPh : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) Mq p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ s_lit3_1b_aux_castPhase hpM g (R.X t) (hS.phase t ht)
  have hℓ : 0 < p.gammaStar * p.ell := (hPh B.tIn (left_mem_Icc.2 hab.le)).ℓ'_pos
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    (hPh B.tIn (left_mem_Icc.2 hab.le)).ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxcN : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := fun t ht ↦ hwf.node_ok t ht
  have hxcN' : ∀ t ∈ Icc B.tIn B.τ, ‖B.xc t‖ ≤ g.R₀ / 2 := fun t ht ↦ hxcN t ht
  have hxcS : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBg.smoothXc
  set LQ : ℝ := (Q.om.L : ℝ) + 1 with hLQ
  have hLQ1 : 1 ≤ LQ := by rw [hLQ]; have := Nat.cast_nonneg (α := ℝ) Q.om.L; linarith
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set Θ : ℝ := p.N * L + ρ with hΘ
  have hΘ1 : 1 ≤ Θ := by rw [hΘ]; nlinarith
  have hΘL : L ≤ Θ := by rw [hΘ]; nlinarith
  have hΘ0 : 0 ≤ Θ := zero_le_one.trans hΘ1
  obtain ⟨hXs, H, hL1', hL2', hom, hth, hsm, hsuppH, hrows⟩ :=
    hR1 p hpβ hN1' hpM R K Nprev hS hA j L hBg hjt Q Gq G0 ρ hρ hG0 hGq0 hGqle hz hEnv
  have hpath : ∀ n, 1 ≤ n → n ≤ j + 1 → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤ K.P * L ^ n := by
    intro n hn1 hn t ht
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine (hBg.dtXc m (by omega) t ht).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hP1))
    calc L ^ m ≤ L ^ m * L := le_mul_of_one_le_right (pow_nonneg hL0 _) hL1
      _ = L ^ (m + 1) := by ring
  obtain ⟨qr, hqrE, hqrEq, hqrR⟩ := hCr (j + 1) hab B.xc hxcN hxcS K.P L p.N hP1 hL1 hr0N hpath
  set J : ℕ := j + 1
  set Kx : ℕ := imax - (2 * Mq + 2) - (j + 1)
  have hJKx : J + Kx = imax - (2 * Mq + 2) := by omega
  have hJle : J ≤ jtop := hjt
  have hKxle : Kx ≤ imax := by omega
  set AU : ℝ := C₁ * p.gauge Cg ^ e₁ * LQ ^ e₁ * G0 * (lam / p.N) ^ (Mq + 1) with hAU
  have hlam0 : 0 ≤ lam := Real.rpow_nonneg hNpos.le _
  have hAU0 : 0 ≤ AU := by positivity
  set Aq : ℝ := Cr (j + 1) * p.gauge Cg ^ jtop with hAq
  have hAq0 : 0 ≤ Aq := by have := hCr0 (j + 1); positivity
  have hUV : ∀ j' ≤ J, ∀ k, j' + k ≤ J + Kx → ∀ s ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin j' (fun s' ↦
        Layer.Pres2.realOm R.X p.N H s' y) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (AU * Θ ^ j' * p.N ^ k) ∧
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin j' (fun s' ↦
        Layer.Pres2.realTh R.X p.N H s' y) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (AU * Θ ^ j' * p.N ^ k) := by
    intro j' hj' k hk s hs
    have hk' : k + 2 * (Mq + 1) ≤ imax := by omega
    obtain ⟨hO, hT⟩ := hrows j' hj' k hk' s hs
    have e : C₁ * p.gauge Cg ^ e₁ * ((Q.om.L : ℝ) + 1) ^ e₁ * G0 * p.N ^ k *
        (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) *
        (p.N * L + ρ) ^ j' = AU * Θ ^ j' * p.N ^ k := by rw [hAU, hΘ, hlam, hLQ]; ring
    rw [e] at hO hT
    exact ⟨hO, hT⟩
  have hqrR' : ∀ n ≤ J, ∀ s ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), w.length ≤ J + Kx →
      ∀ y ∈ Metric.ball (0 : R2) g.R₀,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s' ↦ qr s' x) (Icc B.tIn B.τ) s)
          y| ≤ Aq * Θ ^ n * p.N ^ w.length := by
    intro n hn s hs w hw y hy
    refine (hqrR n hn s hs w (by omega) y hy).trans ?_
    rw [hAq]
    have h1 : K.P ^ n ≤ p.gauge Cg ^ jtop := by
      calc K.P ^ n ≤ p.gauge Cg ^ n := pow_le_pow_left₀ (zero_le_one.trans hP1) hPΓ n
        _ ≤ p.gauge Cg ^ jtop := pow_le_pow_right₀ hΓ1 (hn.trans hJle)
    have h2 : L ^ n ≤ Θ ^ n := pow_le_pow_left₀ hL0 hΘL n
    have h0 := hCr0 (j + 1)
    calc Cr (j + 1) * K.P ^ n * L ^ n * p.N ^ w.length =
          Cr (j + 1) * (K.P ^ n * L ^ n) * p.N ^ w.length := by ring
      _ ≤ Cr (j + 1) * (p.gauge Cg ^ jtop * Θ ^ n) * p.N ^ w.length :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg hL0 _) (pow_nonneg hΓ0 _)) h0)
            (pow_nonneg hNpos.le _)
      _ = Cr (j + 1) * p.gauge Cg ^ jtop * Θ ^ n * p.N ^ w.length := by ring
  obtain ⟨hsmO, hsmT, hsO, hsT⟩ :=
    time_rates_force_good_leakSelf_ring_s_lit3_1_aux_realSmooth R.X hXs p.N H (p.gammaStar * p.ell)
    hsm hsuppH
  obtain ⟨hFE, hFs, hFr⟩ :=
    hCp J Kx hab (fun s y ↦ Layer.Pres2.realOm R.X p.N H s y) (fun s y ↦
        Layer.Pres2.realTh R.X p.N H s y) qr
    hsmO hsmT hqrE hℓ hℓR hsO hsT hAU0 hAq0 hΘ1 hN1 (fun j' hj' k hk s hs ↦
      (hUV j' hj' k hk s hs).1)
    (fun j' hj' k hk s hs ↦ (hUV j' hj' k hk s hs).2) hqrR'
  set F : ℝ → R2 → ℝ := fun s y ↦
      qr s y * (Layer.Pres2.realOm R.X p.N H s y + Layer.Pres2.realTh R.X p.N H s y) with hF
  have hpathK : ∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i B.xc (Icc B.tIn B.τ) s‖ ≤ K.P / p.N * Θ ^ i := by
    intro i hi1 hi s hs
    refine (hpath i hi1 hi s hs).trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    have h1 : L ^ (m + 1) * p.N ≤ Θ ^ (m + 1) := by
      calc L ^ (m + 1) * p.N = (p.N * L) * L ^ m := by ring
        _ ≤ Θ * Θ ^ m := mul_le_mul (by rw [hΘ]; linarith) (pow_le_pow_left₀ hL0 hΘL m)
            (pow_nonneg hL0 _) hΘ0
        _ = Θ ^ (m + 1) := by ring
    nlinarith [h1, zero_le_one.trans hP1]
  have hK5 := hCK J Kx hab B.xc hxcS hxcN' F hFE hFs (Cp J Kx * Aq * AU) Θ p.N (K.P / p.N)
      (by have := hCp0 J Kx; positivity)
    hΘ0 hNpos.le (div_nonneg (zero_le_one.trans hP1) hNpos.le) hFr hpathK
  have hDc := time_rates_force_good_leakSelf_ring_s_cyl_8_aux_KNsmooth g Kop hK hab B.xc hxcS
      hxcN' F hFE hFs c
  obtain ⟨Dt, hDtE, hDtEq, hDtR⟩ := hW hab (fun s x ↦ KN Kop (B.xc s) (F s) x c) hDc
  refine ⟨Dt, hDtE, ?_, ?_⟩
  · intro s hs x hx
    rw [hDtEq s hs x hx]
    have hxH : x ∈ halfPlaneN g (B.xc s) := by
      refine ((isOpen_halfPlaneN_and_mem_iff g (B.xc s)).2 x).mpr ?_
      change -g.r₀ < (B.xc s + x) 1
      have h1 : |(B.xc s + x) 1| ≤ ‖B.xc s + x‖ := by
        have := PiLp.norm_apply_le (B.xc s + x) 1
        simpa [Real.norm_eq_abs] using this
      have h2 : ‖B.xc s + x‖ ≤ g.R₀ / 2 + 2 * g.R₀ :=
        (norm_add_le _ _).trans (add_le_add (hxcN' s hs) hx)
      have h3 := g.R₀_le
      have := neg_abs_le ((B.xc s + x) 1)
      linarith
    have hom' : ∀ (l : ℕ) (q : Fin 2) (y : R2), H.om.g l q s y =
        p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X s)) y *
          (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Q.om.g l q s) (p.M + 1) y).re := by
      intro l q y; simpa only [hpM] using hom s l q y
    have hth' : ∀ (l : ℕ) (q : Fin 2) (y : R2), H.th.g l q s y =
        (-1 : ℝ) * (p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X s)) y *
          (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Q.om.g l q s) (p.M + 1) y).im) := by
      intro l q y; simpa only [hpM] using hth s l q y
    have hreg : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2, ContDiff ℝ ∞ (Q.om.g l q s) ∧
        tsupport (Q.om.g l q s) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      intro l hl q
      have hE := hEnv l hl q
      refine ⟨?_, ?_⟩
      · simpa only [iteratedDerivWithin_zero] using Layer.timeRows_mul_fun_aux_xsmooth
            hab _ hE.1 0 s hs
      · simpa only [iteratedDerivWithin_zero] using (hE.2 0 (Nat.zero_le _) s hs).supp
    have hqrs : ContDiff ℝ ∞ (qr s) := by
      simpa only [iteratedDerivWithin_zero] using Layer.timeRows_mul_fun_aux_xsmooth
          hab _ hqrE 0 s hs
    have hid := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakIdF g Kop hK (B.xc s)
        (hxcN s hs) (R.X s) p.M p.gammaStar K.CX
      (p.gammaStar * p.ell) (hS.phase s hs) (hℓR.trans (by linarith [g.R₀_pos])) p.N hN1 Q.om s
        (fun q ↦ hz q s) hreg (qr s) hqrs
      (fun y hy ↦ hqrEq s hs y hy) (fun l q ↦ H.om.g l q s) (fun l q ↦ H.th.g l q s) Q.om.L rfl
        hom' hth' x hxH
    have hFs' : F s = fun y ↦ qr s y * (∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
        H.om.g l q s y * Real.cos (p.N * l * R.X s y + Analysis.slotPhase q) +
        ∑ l ∈ Finset.range (Q.om.L + 1), ∑ q : Fin 2,
          H.th.g l q s y * Real.sin (p.N * l * R.X s y + Analysis.slotPhase q)) := by
      funext y
      simp only [hF, Layer.Pres2.realOm, Layer.Pres2.realTh, Layer.Pres2.phase, hL1', hL2']
    have hvec : Def46r.vEx B Kop R p.N Q s x - Def46r.vMf B R p.N Q s x =
        KN Kop (B.xc s) (F s) x := by
      rw [hFs', ← hid]
      rfl
    rw [hvec]
  · intro n hn m hm t ht
    have hnk : n + m ≤ J + Kx := by omega
    have h5 := hK5 n hn m hnk t ht c
    have hB0 : 0 ≤ CK J Kx * (Cp J Kx * Aq * AU) *
        ((1 + 2 ^ (J + Kx + 2) * (K.P / p.N) * p.N) ^ J) ^ 2 * Θ ^ n * p.N ^ m := by
      have := hCK0 J Kx; have := hCp0 J Kx; positivity
    refine (hDtR n m (by omega) t ht _ hB0 h5).trans (ENNReal.ofReal_le_ofReal ?_)
    have hfa := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_finalArith Cw (CK J Kx) CKS
        (Cp J Kx) CpS (Cr (j + 1)) CrS C₁
      (p.gauge Cg) LQ G0 ((lam / p.N) ^ (Mq + 1)) (Θ ^ n) (p.N ^ m) K.P p.N J (J + Kx) jtop imax e₁
        hCw0 (hCK0 J Kx)
      (hCKle J hJle Kx hKxle) (hCp0 J Kx) (hCple J hJle Kx hKxle) (hCr0 (j + 1)) (hCrle (j + 1) hjt)
        hC₁0 hΓ1 hLQ1 hG0
      (pow_nonneg (div_nonneg hlam0 hNpos.le) _) (pow_nonneg hΘ0 _) (pow_nonneg hNpos.le _)
        (zero_le_one.trans hP1) hPΓ hNpos
      hJle (by omega)
    calc Cw * (CK J Kx * (Cp J Kx * Aq * AU) *
        ((1 + 2 ^ (J + Kx + 2) * (K.P / p.N) * p.N) ^ J) ^ 2 * Θ ^ n * p.N ^ m)
        = Cw *
          (CK J Kx * (Cp J Kx * (Cr (j + 1) * p.gauge Cg ^ jtop) *
            (C₁ * p.gauge Cg ^ e₁ * LQ ^ e₁ * G0 * (lam / p.N) ^ (Mq + 1))) *
            ((1 + 2 ^ (J + Kx + 2) * (K.P / p.N) * p.N) ^ J) ^ 2 * Θ ^ n * p.N ^
              m) := by rw [hAq, hAU]
      _ ≤ _ := hfa
      _ = _ := by rw [hCbig, hΘ, hlam, hLQ]

/-- Time derivatives of a field vanishing outside the closed ball of radius `r` are supported in any
larger open ball. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_sliceSupp {a b : ℝ}
    (g : ℝ → R2 → ℝ)
    (r r' : ℝ) (hrr : r < r')
    (hz : ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.closedBall (0 : R2) r → g s y = 0) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) :
    tsupport (fun y ↦ iteratedDerivWithin n (fun s ↦ g s y) (Icc a b) t) ⊆
      Metric.ball (0 : R2) r' := by
  refine (closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hrr)
  by_contra hyc
  exact hy (Layer.corrCoeff_timeRows_aux_zero g r hz n t ht y hyc)

/-- Leibniz rule for time rows of a product on a set containing the supports:
`∑ binom(n, i) 2 ^ k Af i Ag (n - i)`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_locProd {a b : ℝ} (hab : a < b)
    (f g : ℝ → R2 → ℝ)
    (hf : Layer.EnvSmooth (Icc a b) f) (hg : Layer.EnvSmooth (Icc a b) g) (S : Set R2) (k jm : ℕ)
    (Af Ag : ℕ → ℝ)
    (hAf : ∀ i, 0 ≤ Af i) (hAg : ∀ i, 0 ≤ Ag i) (t : ℝ) (ht : t ∈ Icc a b)
    (hfb : ∀ i ≤ jm, ∀ (w : List (Fin 2)), w.length ≤ k → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) y| ≤ Af i)
    (hgb : ∀ i ≤ jm, Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤
          ENNReal.ofReal (Ag i))
    (hgs : ∀ i ≤ jm, tsupport (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ⊆ S) :
    ∀ n ≤ jm, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x * g s x) (Icc a b) t) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * 2 ^ k * Af i * Ag (n - i)) := by
  intro n hn
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x * g s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ g s x) (Icc a b) t) := by
    funext x
    have hfx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ f s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab f hf x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ g s x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab g hg x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU hfx hgx
    have hfg : (fun s ↦ f s x * g s x) = (fun s ↦ f s x) * (fun s ↦ g s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLeib]
  have hFs : ∀ i, ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) := fun i ↦
    Layer.timeRows_mul_fun_aux_xsmooth hab f hf i t ht
  have hGs : ∀ i, ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) := fun i ↦
    Layer.timeRows_mul_fun_aux_xsmooth hab g hg i t ht
  have hterm : ∀ i ∈ Finset.range (n + 1),
      Analysis.cnorm k (fun x ↦
        (n.choose i : ℝ) * (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t *
        iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t)) ≤
        ENNReal.ofReal ((n.choose i : ℝ) * 2 ^ k * Af i * Ag (n - i)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hprod := Layer.cnorm_mul_le_of_tsupport_subset S k
      (fun x ↦ iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t)
      (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t)
      (fun _ ↦ Ag (n - i)) (fun _ ↦ Af i) ((hGs _).of_le (by exact_mod_cast le_top))
        ((hFs _).of_le (by exact_mod_cast le_top))
      (hgs (n - i) (by omega))
      (fun u hu y ↦ Layer.abs_iteratedPartialDeriv_le_of_cnorm_le (hgb (n - i) (by omega))
        u hu y |>.trans
        (by rw [max_eq_left (hAg _)]))
      (fun v hv y hy ↦ hfb i (by omega) v hv y hy)
      (fun _ ↦ hAg _) (Ag (n - i) * Af i) (mul_nonneg (hAg _) (hAf _)) (fun _ _ _ ↦ le_rfl)
    have hcomm : (fun x ↦ (n.choose i : ℝ) * (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t *
        iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t)) =
        fun x ↦ (n.choose i : ℝ) * (iteratedDerivWithin (n - i) (fun s ↦ g s x) (Icc a b) t *
          iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) := by funext x; ring
    rw [hcomm]
    refine (Layer.cnorm_const_mul_le_of_le
        (by have := mul_nonneg (hAg (n - i)) (hAf i); positivity) hprod _).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.abs_cast]; nlinarith [mul_nonneg (hAg (n - i)) (hAf i),
        pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
  calc Analysis.cnorm k (fun x ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ g s x) (Icc a b) t))
      ≤ ∑ i ∈ Finset.range (n + 1), Analysis.cnorm k (fun x ↦ (n.choose i : ℝ) *
          (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (n - i)
            (fun s ↦ g s x) (Icc a b) t)) :=
        Analysis.cnorm_finset_sum_le k _ (n + 1) (fun i _ ↦
          (contDiff_const.mul ((hFs i).mul (hGs _))).of_le (by exact_mod_cast le_top))
    _ ≤ ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal ((n.choose i : ℝ) * 2 ^ k * Af i * Ag (n - i)) :=
      Finset.sum_le_sum hterm
    _ = _ := by rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
      have := hAf i; have := hAg (n - i); positivity]

/-- Time rows of an advection: `2 ^ (m + n + 1) U T X ^ n`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_advect {a b : ℝ} (hab : a < b)
    (u : ℝ → R2 → R2) (g : ℝ → R2 → ℝ)
    (hu : ∀ c : Fin 2, Layer.EnvSmooth (Icc a b) (fun s y ↦ u s y c))
    (hg : Layer.EnvSmooth (Icc a b) g) (n m : ℕ)
    (U T X : ℝ) (hU : 0 ≤ U) (hT : 0 ≤ T) (hX : 0 ≤ X) (t : ℝ) (ht : t ∈ Icc a b)
    (hub : ∀ c : Fin 2, ∀ i ≤ n,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ u s x c) (Icc a b) t) ≤
        ENNReal.ofReal (U * X ^ i))
    (hgb : ∀ i ≤ n, Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤
      ENNReal.ofReal (T * X ^ i)) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ advect (u s) (g s) x) ∧
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ advect (u s) (g s) x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ (m + n + 1) * U * T * X ^ n) := by
  have hU' := uniqueDiffOn_Icc hab
  have hP : ∀ c : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦ pd c (g s) x) := fun c ↦
    (Kit.iterPartial_slice_contDiffOn g a b hg [c]).1
  have hPb : ∀ c : Fin 2, ∀ i ≤ n,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (g s) x) (Icc a b) t) ≤
      ENNReal.ofReal (T * X ^ i) := by
    intro c i hi
    have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ pd c (g s) x) (Icc a b) t) =
        ∂[c] (fun y ↦ iteratedDerivWithin i (fun s ↦ g s y) (Icc a b) t) := by
      funext x
      exact Layer.timeRows_Xt_aux_comm hab [c] g hg i t ht x
    rw [hfun, ← Analysis.cnormOn_univ]
    refine (Evolution.cnormOn_partialDeriv_le m _ c).trans ?_
    rw [Analysis.cnormOn_univ]; exact hgb i hi
  have hprod : ∀ c : Fin 2,
      Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s ↦ u s x c * pd c (g s) x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ (m + n) * U * T * X ^ n) := by
    intro c
    have h := Layer.cnorm_iteratedDerivWithin_mul_le hab (fun s x ↦ u s x c)
        (fun s x ↦ pd c (g s) x)
        (hu c) (hP c) n m
      (fun i ↦ U * X ^ i) (fun i ↦ T * X ^ i) (fun i ↦ by positivity) (fun i ↦ by positivity) t ht
        (hub c) (hPb c) n le_rfl
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ m * (U * X ^ i) * (T * X ^ (n - i)) =
        (n.choose i : ℝ) * (2 ^ m * U * T * X ^ n) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have : X ^ i * X ^ (n - i) = X ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi']
      calc (n.choose i : ℝ) * 2 ^ m * (U * X ^ i) * (T * X ^ (n - i)) =
            (n.choose i : ℝ) * (2 ^ m * U * T * (X ^ i * X ^ (n - i))) := by ring
        _ = _ := by rw [this]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have h2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [h2, pow_add]; ring
  have hsm : ∀ c : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦ u s x c * pd c (g s) x) :=
    fun c ↦ (hu c).mul (hP c)
  have hfun : (fun s x ↦ advect (u s) (g s) x) = fun s x ↦
      u s x 0 * pd 0 (g s) x + u s x 1 * pd 1 (g s) x := by
    rfl
  refine ⟨by rw [hfun]; exact (hsm 0).add (hsm 1), ?_⟩
  have hLe : (fun x ↦ iteratedDerivWithin n (fun s ↦ advect (u s) (g s) x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ u s x 0 * pd 0 (g s) x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ u s x 1 * pd 1 (g s) x) (Icc a b) t := by
    funext x
    have h0 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ u s x 0 * pd 0 (g s) x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hsm 0) x) t ht).of_le (by exact_mod_cast le_top)
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ u s x 1 * pd 1 (g s) x) (Icc a b) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hsm 1) x) t ht).of_le (by exact_mod_cast le_top)
    change iteratedDerivWithin n (fun s ↦ u s x 0 * pd 0 (g s) x + u s x 1 * pd 1 (g s) x)
        (Icc a b) t = _
    exact iteratedDerivWithin_fun_add ht hU' h0 h1
  rw [hLe]
  have hs0 := (Layer.timeRows_mul_fun_aux_xsmooth hab _ (hsm 0) n t ht).of_le (m := (m : ℕ∞))
      (by exact_mod_cast le_top)
  have hs1 := (Layer.timeRows_mul_fun_aux_xsmooth hab _ (hsm 1) n t ht).of_le (m := (m : ℕ∞))
      (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le hs0 hs1).trans ?_
  have hpos : 0 ≤ 2 ^ (m + n) * U * T * X ^ n := by positivity
  rw [show (2 : ℝ) ^ (m + n + 1) * U * T * X ^ n = 2 ^ (m + n) * U * T * X ^ n +
      2 ^ (m + n) * U * T * X ^ n by ring,
    ENNReal.ofReal_add hpos hpos]
  exact add_le_add (hprod 0) (hprod 1)

/-- Absorbing `C' ≤ CDr Λ ^ Ecg` into a final bound. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_absorb (Rest C' CDr Λ E Ecg Bd : ℝ)
    (hRest : 0 ≤ Rest) (hΛ : 1 ≤ Λ)
    (hC' : C' ≤ CDr * Λ ^ Ecg) (habs : Rest * CDr * Λ ^ (E + Ecg) ≤ Bd) :
      Rest * C' * Λ ^ E ≤ Bd := by
  have hΛ0 : 0 < Λ := by linarith
  have hE0 : 0 ≤ Λ ^ E := Real.rpow_nonneg hΛ0.le _
  calc Rest * C' * Λ ^ E ≤ Rest * (CDr * Λ ^ Ecg) * Λ ^ E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' hRest) hE0
    _ = Rest * CDr * Λ ^ (E + Ecg) := by rw [Real.rpow_add hΛ0]; ring
    _ ≤ Bd := habs

/-- Arithmetic of the vorticity leak time rows. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_omArith
    (U Kq K1 N X CKm CKs Cr G : ℝ)
    (m j' mβ : ℕ) (hmj : m + j' = mβ)
    (hU : 0 ≤ U) (hKq : 0 ≤ Kq) (hK : Kq ≤ K1) (hN : 1 ≤ N) (hX : 0 ≤ X) (hCK0 : 0 ≤ CKm)
    (hCK : CKm ≤ CKs)
    (hCr : 0 ≤ Cr) (hG : 1 ≤ G) :
    CKm * (2 ^ (m + j' + 1) * U * (K1 * N ^ (m + 1)) * X ^ j' +
      2 ^ m * U * (2 ^ m * Cr * G ^ m * (Kq * N ^ m) * 2 ^ j') * 2 ^ j' * X ^ j') ≤
      2 ^ (m + j' + 1) * (U * (CKs * (1 + 2 ^ mβ * Cr) * G ^ mβ)) *
        (K1 * N ^ (m + 1)) * X ^ j' := by
  have hK10 : 0 ≤ K1 := hKq.trans hK
  have hGm : G ^ m ≤ G ^ mβ := pow_le_pow_right₀ hG (by omega)
  have hGmβ : 1 ≤ G ^ mβ := one_le_pow₀ hG
  have hNm : N ^ m ≤ N ^ (m + 1) := pow_le_pow_right₀ hN (by omega)
  have h2 : (2 : ℝ) ^ m * 2 ^ m * 2 ^ j' * 2 ^ j' ≤ 2 ^ (m + j' + 1) * 2 ^ mβ := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : 2 ^ m * U * (2 ^ m * Cr * G ^ m * (Kq * N ^ m) * 2 ^ j') * 2 ^ j' * X ^ j' ≤
      2 ^ (m + j' + 1) * U * (K1 * N ^ (m + 1)) * X ^ j' * (2 ^ mβ * Cr * G ^ mβ) := by
    have e : 2 ^ m * U * (2 ^ m * Cr * G ^ m * (Kq * N ^ m) * 2 ^ j') * 2 ^ j' * X ^ j' =
        (2 ^ m * 2 ^ m * 2 ^ j' * 2 ^ j') * (U * Cr * X ^ j') * (G ^ m * (Kq * N ^ m)) := by ring
    have e2 : 2 ^ (m + j' + 1) * U * (K1 * N ^ (m + 1)) * X ^ j' * (2 ^ mβ * Cr * G ^ mβ) =
        (2 ^ (m + j' + 1) * 2 ^ mβ) * (U * Cr * X ^ j') * (G ^ mβ * (K1 * N ^ (m + 1))) := by ring
    rw [e, e2]
    have hUCX : 0 ≤ U * Cr * X ^ j' := by positivity
    have hGK : G ^ m * (Kq * N ^ m) ≤ G ^ mβ * (K1 * N ^ (m + 1)) :=
      mul_le_mul hGm (mul_le_mul hK hNm (by positivity) hK10) (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hUCX) hGK (by positivity) (by positivity)
  have hA0 : 0 ≤ 2 ^ (m + j' + 1) * U * (K1 * N ^ (m + 1)) * X ^ j' := by positivity
  calc CKm * (2 ^ (m + j' + 1) * U * (K1 * N ^ (m + 1)) * X ^ j' +
      2 ^ m * U * (2 ^ m * Cr * G ^ m * (Kq * N ^ m) * 2 ^ j') * 2 ^ j' * X ^ j')
      ≤ CKs * (2 ^ (m + j' + 1) * U * (K1 * N ^ (m + 1)) * X ^ j' *
        (1 + 2 ^ mβ * Cr * G ^ mβ)) := by
        apply mul_le_mul hCK _ (by positivity) (hCK0.trans hCK)
        nlinarith [hB, hA0]
    _ ≤ CKs * (2 ^ (m + j' + 1) * U * (K1 * N ^ (m + 1)) * X ^ j' *
        ((1 + 2 ^ mβ * Cr) * G ^ mβ)) := by
        apply mul_le_mul_of_nonneg_left _ (hCK0.trans hCK)
        apply mul_le_mul_of_nonneg_left _ hA0
        nlinarith [hGmβ, hCr, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) mβ,
            mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) mβ) hCr]
    _ = _ := by ring

/-- Bounds on the combined constant of the leak time rows. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_consts (CD CKs Cr Γ Λ cg : ℝ)
    (mβ : ℕ)
    (hCD : 0 ≤ CD) (hCKs : 1 ≤ CKs) (hCr : 0 ≤ Cr) (hΓ1 : 1 ≤ Γ)
    (hΛ0 : 0 ≤ Λ) (hΓΛ : Γ ≤ Λ ^ cg) :
    CD ≤ CD * CKs * (1 + 2 ^ mβ * Cr) * Γ ^ mβ ∧
    CD * CKs * (1 + 2 ^ mβ * Cr) * Γ ^ mβ ≤ (CD * (12 * CKs) * (1 + 2 ^ (2 * mβ + 2) * Cr)) * Λ ^
      (cg * (mβ : ℝ)) := by
  have hΓ0 : 0 ≤ Γ := by linarith
  have h2m : 0 ≤ (2 : ℝ) ^ mβ * Cr := by positivity
  have hpow : Γ ^ mβ ≤ Λ ^ (cg * (mβ : ℝ)) := by
    rw [Real.rpow_mul hΛ0, Real.rpow_natCast]; exact pow_le_pow_left₀ hΓ0 hΓΛ mβ
  constructor
  · have h1 : (1 : ℝ) ≤ CKs * (1 + 2 ^ mβ * Cr) * Γ ^ mβ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCKs (by linarith))
        (one_le_pow₀ hΓ1)
    calc CD = CD * 1 := (mul_one _).symm
      _ ≤ CD * (CKs * (1 + 2 ^ mβ * Cr) * Γ ^ mβ) := mul_le_mul_of_nonneg_left h1 hCD
      _ = _ := by ring
  · have h22 : (2 : ℝ) ^ mβ ≤ 2 ^ (2 * mβ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 1 + 2 ^ mβ * Cr ≤ 1 + 2 ^ (2 * mβ + 2) * Cr := by nlinarith
    have h2 : CKs ≤ 12 * CKs := by linarith
    have hA : CD * CKs * (1 + 2 ^ mβ * Cr) ≤ CD * (12 * CKs) * (1 + 2 ^ (2 * mβ + 2) * Cr) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 hCD) h1 (by positivity) (by positivity)
    exact mul_le_mul hA hpow (by positivity) (by positivity)

/-- Monotonicity of the packet time-row constant in the order `m`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_Kmono (Crp' LT Γ jt A0 : ℝ)
    (m jtop : ℕ)
    (hC : 0 ≤ Crp') (hLT : 1 ≤ LT) (hΓ : 1 ≤ Γ) (hjt : 0 ≤ jt) (hA0 : 0 ≤ A0) :
    Crp' * LT * (2 * LT * Γ ^ 2) ^ m * jt * A0 * (4 * Γ ^ 3 * LT) ^ jtop ≤
      Crp' * LT * (2 * LT * Γ ^ 2) ^ (m + 1) * jt * A0 * (4 * Γ ^ 3 * LT) ^ jtop := by
  have hΓ2 : (1 : ℝ) ≤ Γ ^ 2 := one_le_pow₀ hΓ
  have hb : (1 : ℝ) ≤ 2 * LT * Γ ^ 2 := by nlinarith
  have hp : (2 * LT * Γ ^ 2) ^ m ≤ (2 * LT * Γ ^ 2) ^ (m + 1) :=
    pow_le_pow_right₀ hb (Nat.le_succ m)
  have h0 : 0 ≤ Crp' * LT := by positivity
  have h3 : 0 ≤ jt * A0 * (4 * Γ ^ 3 * LT) ^ jtop := by positivity
  calc Crp' * LT * (2 * LT * Γ ^ 2) ^ m * jt * A0 * (4 * Γ ^ 3 * LT) ^ jtop
      = (Crp' * LT) * (2 * LT * Γ ^ 2) ^ m * (jt * A0 * (4 * Γ ^ 3 * LT) ^ jtop) := by ring
    _ ≤ (Crp' * LT) * (2 * LT * Γ ^ 2) ^ (m + 1) * (jt * A0 * (4 * Γ ^ 3 * LT) ^ jtop) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp h0) h3
    _ = _ := by ring

/-- Time rows of the two slots of a brace-type term: the swirl advection and, in the ring velocity
norm, the vorticity advection with the stretching term `-(u_r / r) gω`. -/
theorem time_rates_force_good_brace_ring_s_asm_5_aux_slotsR2 {a b : ℝ} (hab : a < b) (g : RingGeom)
    (R₁ RK : ℝ) (Kop : (R2 → ℝ) → R2 → R2) (xc : R2) (CKm : ℝ≥0) (m j' : ℕ)
    (hKN : ∀ Qf : R2 → ℝ, ContDiff ℝ ∞ Qf → HasCompactSupport Qf →
      tsupport Qf ⊆ Metric.closedBall 0 RK →
      velCnormRing g xc m (KN Kop xc Qf) ≤ CKm * Analysis.cnorm m Qf)
    (u : ℝ → R2 → R2) (qr gθ gω : ℝ → R2 → ℝ)
    (huS : ∀ c : Fin 2, Layer.EnvSmooth (Icc a b) (fun s y ↦ u s y c))
    (hqrs : Layer.EnvSmooth (Icc a b) qr) (hThS : Layer.EnvSmooth (Icc a b) gθ)
    (hOmS : Layer.EnvSmooth (Icc a b) gω)
    (ℓr : ℝ) (hℓR' : ℓr < R₁) (hℓRK : ℓr ≤ RK)
    (hTzO : ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.closedBall (0 : R2) ℓr → gω s y = 0)
    (t : ℝ) (ht : t ∈ Icc a b) (U X L Cr Gm Tθ : ℝ) (Tω : ℕ → ℝ) (hU0 : 0 ≤ U) (hX1 : 1 ≤ X)
    (hLX : L ≤ X) (hL0 : 0 ≤ L)
    (hCr0 : 0 ≤ Cr) (hGm : 1 ≤ Gm) (hTθ : 0 ≤ Tθ) (hTω : ∀ k, 0 ≤ Tω k)
    (hUrows : ∀ c : Fin 2, ∀ i ≤ j',
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ u s x c) (Icc a b) t) ≤
      ENNReal.ofReal (U * X ^ i))
    (hTgθ : ∀ i ≤ j', Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ gθ s x) (Icc a b) t) ≤
      ENNReal.ofReal (Tθ * X ^ i))
    (hTgω : ∀ k, m ≤ k → k ≤ m + 1 →
      ∀ i ≤ j', Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ gω s x) (Icc a b) t) ≤
      ENNReal.ofReal (Tω k * X ^ i))
    (hqrAf : ∀ i ≤ j', ∀ (w : List (Fin 2)), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) R₁,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin i (fun s ↦ qr s x) (Icc a b) t) y| ≤
          Cr * Gm * L ^ i) :
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦ advect (u s) (gθ s) x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ (m + j' + 1) * U * Tθ * X ^ j') ∧
    velCnormRing g xc m (KN Kop xc (fun x ↦ iteratedDerivWithin j' (fun s ↦
        advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) (Icc a b) t)) ≤
      CKm * (ENNReal.ofReal (2 ^ (m + j' + 1) * U * Tω (m + 1) * X ^ j') +
          ENNReal.ofReal (2 ^ m * U * (2 ^ m * Cr * Gm * Tω m * 2 ^ j') * 2 ^ j' * X ^ j')) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  refine ⟨(time_rates_force_good_leakSelf_ring_s_lit3_1_aux_advect hab u _ huS hThS j' m U _ X hU0
      hTθ hX0 t ht hUrows hTgθ).2, ?_⟩
  have hadv := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_advect hab u _ huS hOmS j' m U _ X
      hU0 (hTω (m + 1)) hX0 t ht hUrows (hTgω (m + 1) (by omega) le_rfl)
  have hVslices : ∀ i ≤ j', tsupport (fun x ↦ iteratedDerivWithin i (fun s ↦ gω s x) (Icc a b) t) ⊆
      Metric.ball (0 : R2) R₁ :=
    fun i _ ↦ time_rates_force_good_leakSelf_ring_s_lit3_1_aux_sliceSupp _ _ _ hℓR' hTzO i t ht
  have hV := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_locProd hab qr gω hqrs hOmS
      (Metric.ball (0 : R2) R₁) m j'
    (fun i ↦ Cr * Gm * L ^ i) (fun i ↦ Tω m * X ^ i) (fun i ↦ by positivity)
    (fun i ↦ by have := hTω m; positivity) t ht hqrAf (hTgω m le_rfl (by omega)) hVslices
  set AV : ℝ := 2 ^ m * Cr * Gm * Tω m * 2 ^ j' with hAV
  have hAV0 : 0 ≤ AV := by rw [hAV]; have := hTω m; positivity
  have hVb : ∀ n ≤ j', Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ qr s x * gω s x) (Icc a b) t) ≤
      ENNReal.ofReal (AV * X ^ n) := by
    intro n hn
    refine (hV n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have hbin : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * L ^ i * X ^ (n - i) =
        (L + X) ^ n := by
      rw [add_pow]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hLX2 : (L + X) ^ n ≤ 2 ^ j' * X ^ n := by
      calc (L + X) ^ n ≤ (2 * X) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = 2 ^ n * X ^ n := mul_pow _ _ _
        _ ≤ 2 ^ j' * X ^ n := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
            (by positivity)
    have heq : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 ^ m * (Cr * Gm * L ^ i) *
        (Tω m * X ^ (n - i)) =
        (2 ^ m * Cr * Gm * Tω m) * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * L ^ i * X ^ (n - i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, hbin, hAV]
    have h0 : 0 ≤ 2 ^ m * Cr * Gm * Tω m := by have := hTω m; positivity
    calc 2 ^ m * Cr * Gm * Tω m * (L + X) ^ n ≤
          2 ^ m * Cr * Gm * Tω m * (2 ^ j' * X ^ n) := mul_le_mul_of_nonneg_left hLX2 h0
      _ = _ := by ring
  have hVs : Layer.EnvSmooth (Icc a b) (fun s x ↦ qr s x * gω s x) := hqrs.mul hOmS
  have hnu1 : Layer.EnvSmooth (Icc a b) (fun s x ↦ -(u s x 1)) := (huS 1).neg
  have hnu1b : ∀ i ≤ j', Analysis.cnorm m (fun x ↦
      iteratedDerivWithin i (fun s ↦ -(u s x 1)) (Icc a b) t) ≤
      ENNReal.ofReal (U * X ^ i) := by
    intro i hi
    have : (fun x ↦ iteratedDerivWithin i (fun s ↦ -(u s x 1)) (Icc a b) t) =
        fun x ↦ -iteratedDerivWithin i (fun s ↦ u s x 1) (Icc a b) t := by
      funext x; exact iteratedDerivWithin_fun_neg (𝕜 := ℝ) (f := fun s ↦ u s x 1)
    rw [this, BoussinesqBlowup.Evolution.reg_neg_size_aux]; exact hUrows 1 i hi
  have hcomp := Layer.cnorm_iteratedDerivWithin_mul_le hab (fun s x ↦ -(u s x 1)) _ hnu1 hVs j' m
    (fun i ↦ U * X ^ i) (fun i ↦ AV * X ^ i) (fun i ↦ by positivity) (fun i ↦ by positivity) t ht
      hnu1b hVb j' le_rfl
  have hcompb : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦ -(u s x 1) * (qr s x * gω s x))
      (Icc a b) t) ≤ ENNReal.ofReal (2 ^ m * U * AV * 2 ^ j' * X ^ j') := by
    refine hcomp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have : ∀ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * 2 ^ m * (U * X ^ i) *
        (AV * X ^ (j' - i)) =
        (j'.choose i : ℝ) * (2 ^ m * U * AV * X ^ j') := by
      intro i hi
      have hi' : i ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have : X ^ i * X ^ (j' - i) = X ^ j' := by rw [← pow_add, Nat.add_sub_cancel' hi']
      calc (j'.choose i : ℝ) * 2 ^ m * (U * X ^ i) * (AV * X ^ (j' - i)) =
            (j'.choose i : ℝ) * (2 ^ m * U * AV * (X ^ i * X ^ (j' - i))) := by ring
        _ = _ := by rw [this]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have h2 : ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) = 2 ^ j' := by
      exact_mod_cast Nat.sum_range_choose j'
    rw [h2]; ring
  have hpdz : ∀ (f : R2 → ℝ) (r : ℝ), (∀ y, y ∉ Metric.closedBall (0 : R2) r → f y = 0) →
      ∀ (c : Fin 2) (x : R2), x ∉ Metric.closedBall (0 : R2) r → pd c f x = 0 := by
    intro f r hf c x hx
    have hev : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
        (fun y hy ↦ hf y hy)
    change (fderiv ℝ f x) (e c) = 0
    rw [hev.fderiv_eq]; simp
  have hcs : Layer.EnvSmooth (Icc a b) (fun s x ↦ -(u s x 1) * (qr s x * gω s x)) := hnu1.mul hVs
  have hFωs : Layer.EnvSmooth (Icc a b) (fun s x ↦
      advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) := by
    have : (fun s x ↦ advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) =
        fun s x ↦ advect (u s) (gω s) x + -(u s x 1) * (qr s x * gω s x) := by funext s x; ring
    rw [this]; exact hadv.1.add hcs
  have hFωb : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) (Icc a b) t) ≤
      ENNReal.ofReal (2 ^ (m + j' + 1) * U * Tω (m + 1) * X ^ j') +
        ENNReal.ofReal (2 ^ m * U * AV * 2 ^ j' * X ^ j') := by
    have hLe :
        (fun x ↦ iteratedDerivWithin j' (fun s ↦
          advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin j' (fun s ↦ advect (u s) (gω s) x) (Icc a b) t +
          iteratedDerivWithin j' (fun s ↦ -(u s x 1) * (qr s x * gω s x)) (Icc a b) t := by
      funext x
      have hre : (fun s ↦ advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) =
          fun s ↦ advect (u s) (gω s) x + -(u s x 1) * (qr s x * gω s x) := by funext s; ring
      rw [hre]
      have h0 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ advect (u s) (gω s) x) (Icc a b) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hadv.1 x) t ht).of_le (by exact_mod_cast le_top)
      have h1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ -(u s x 1) * (qr s x * gω s x)) (Icc a b) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hcs x) t ht).of_le (by exact_mod_cast le_top)
      exact iteratedDerivWithin_fun_add ht (uniqueDiffOn_Icc hab) h0 h1
    rw [hLe]
    have hs0 := (Layer.timeRows_mul_fun_aux_xsmooth hab _ hadv.1 j' t ht).of_le (m := (m : ℕ∞))
        (by exact_mod_cast le_top)
    have hs1 := (Layer.timeRows_mul_fun_aux_xsmooth hab _ hcs j' t ht).of_le (m := (m : ℕ∞))
        (by exact_mod_cast le_top)
    exact (Analysis.cnorm_add_le hs0 hs1).trans (add_le_add hadv.2 hcompb)
  have hFz : ∀ s ∈ Icc a b, ∀ y, y ∉ Metric.closedBall (0 : R2) ℓr →
      advect (u s) (gω s) y + (-(u s y 1 * qr s y)) * gω s y = 0 := by
    intro s hs y hy
    simp only [advect, hpdz _ _ (hTzO s hs) 0 y hy, hpdz _ _ (hTzO s hs) 1 y hy,
        hTzO s hs y hy, mul_zero, add_zero]
  have hFsm : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) (Icc a b) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab _ hFωs j' t ht
  have hFsupp : tsupport (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) (Icc a b) t) ⊆
      Metric.closedBall (0 : R2) RK := by
    refine (closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_closedBall hℓRK)
    by_contra hyc
    exact hy (Layer.corrCoeff_timeRows_aux_zero _ _ hFz j' t ht y hyc)
  have hFcpt : HasCompactSupport (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        advect (u s) (gω s) x + (-(u s x 1 * qr s x)) * gω s x) (Icc a b) t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) RK)
      ((subset_tsupport _).trans hFsupp)
  exact (hKN _ hFsm hFcpt hFsupp).trans (mul_le_mul_right hFωb _)

/-- `0 ≤ max (envScale 1) 0 ≤ 64 N ^ (-1 + β)` under the amplitude bound. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_env1
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
    (hA : AmpBound p R) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    0 ≤ max (envScale p R 1 t) 0 ∧ max (envScale p R 1 t) 0 ≤ 64 * p.N ^ (-1 + p.β) := by
  refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
  unfold envScale
  have h1 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
  rw [h1, mul_one]
  have h3 : p.thetaPark = p.N ^ (-1 + p.β) := by unfold Layer.LayerParams.thetaPark; ring_nf
  have hθp : 0 ≤ p.thetaPark := by rw [h3]; positivity
  have h2 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    linarith [(hA t ht).2]
  rw [← h3]; exact h2

set_option maxHeartbeats 800000 in
-- 215610 heartbeats: 26 `positivity`, 25 `omega`, 18 `linarith`; 532-line proof, 25-line statement
/-- Time rows of one leak pair: the advection of a realized presentation `T` by the velocity error
of `Q`, with the stretching correction, has combined swirl and velocity-form time rows at most
`L ^ j' N ^ (-1/4) / 8`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_pair (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M → ∀ (cq ct : ℕ) (Q T : Layer.Pres2),
        (cq = 1 ∧ Q = pieceFam Pr p R Nprev jp jp ∨ cq ≤ jp ∧
          Q = sumTo (pieceFam Pr p R Nprev jp) cq) →
        (ct = 1 ∧ T = pieceFam Pr p R Nprev jp jp ∨ ct ≤ jp ∧
          T = sumTo (pieceFam Pr p R Nprev jp) ct) →
          Analysis.cnorm (p.m0 - j') (fun x ↦ iteratedDerivWithin j' (fun s ↦
              advect (fun y ↦ Def46r.vEx B Kop R p.N Q s y - Def46r.vMf B R p.N Q s y)
                (Layer.Pres2.realTh R.X p.N T s) x)
              (Icc B.tIn B.τ) t) +
            velCnormRing g (B.xc t) (p.m0 - j')
              (velFormRing Kop (B.xc t) (fun x ↦ iteratedDerivWithin j' (fun s ↦
              advect (fun y ↦ Def46r.vEx B Kop R p.N Q s y - Def46r.vMf B R p.N Q s y)
                (Layer.Pres2.realOm R.X p.N T s) x -
              ((Def46r.vEx B Kop R p.N Q s x - Def46r.vMf B R p.N Q s x) 1 / B.rad s x) *
                Layer.Pres2.realOm R.X p.N T s x)
              (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  by_cases hβ1 : β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_le) hβ1⟩
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨CD, hCD0, eD, ND, hDall⟩ :=
    time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakRows g Kop hK β Cg (2 * mβ + 2 * Mβ + 5) Mβ
        (mβ + 2) (by omega)
  obtain ⟨Crp, hCrp1, hCrpm, Nrp, hrp⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨Cω, hCω0, Npc, hpcs⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg (2 * mβ + 2 * Mβ + 5)
  obtain ⟨Cx, Cb, hCxb1, hCbm, Nb, hkin⟩ := timeRows_kin_ring g β Cg hCg
  have hradAll := fun jm ↦ timeRows_radInv_ring g jm (mβ + 1)
  choose Crf hCrf0 hradI using hradAll
  obtain ⟨Cr, hCrdef⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 1), Crf i := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCrdef]; exact Finset.sum_nonneg fun i _ ↦ hCrf0 i
  have hCrle : ∀ n ≤ mβ, Crf n ≤ Cr := fun n hn ↦ by
    rw [hCrdef]; exact Finset.single_le_sum (f := Crf) (fun i _ ↦ hCrf0 i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have hKN := fun m ↦ vM_ring_s_cyl_4_aux_p9_KN_cbound hK m
  choose CK hCK using hKN
  obtain ⟨CKs, hCKs⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 1), (CK i : ℝ) + 1 := ⟨_, rfl⟩
  have hCKs1 : 1 ≤ CKs := by
    rw [hCKs]; have : 0 ≤ ∑ i ∈ Finset.range (mβ + 1), (CK i : ℝ) := Finset.sum_nonneg fun i _ ↦
        (CK i).val_nonneg; linarith
  have hCKle : ∀ m ≤ mβ, (CK m : ℝ) ≤ CKs := fun m hm ↦ by
    rw [hCKs]
    have := Finset.single_le_sum (f := fun i ↦ (CK i : ℝ)) (fun i _ ↦ (CK i).val_nonneg)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    linarith
  obtain ⟨Cωs, hCωs⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 3), Cω i := ⟨_, rfl⟩
  have hCωs0 : 0 ≤ Cωs := by rw [hCωs]; exact Finset.sum_nonneg fun i _ ↦ hCω0 i
  have hCωsle : ∀ i ≤ mβ + 2, Cω i ≤ Cωs := fun i hi ↦ by
    rw [hCωs]; exact Finset.single_le_sum (fun k _ ↦ hCω0 k) (Finset.mem_range.mpr (by omega))
  obtain ⟨Cωm, hCωm⟩ : ∃ x : ℝ, x = 32 * Cωs := ⟨_, rfl⟩
  have hCωm0 : 0 ≤ Cωm := by rw [hCωm]; positivity
  have hCωsm : Cωs ≤ Cωm := by rw [hCωm]; linarith
  have hCb0 : 0 ≤ Cb mβ := le_trans zero_le_one (hCxb1 _).2
  have hCtop0 : 0 ≤ Crp (mβ + 2 + (mβ + 1)) := le_trans zero_le_one (hCrp1 _)
  obtain ⟨CDr, hCDr⟩ : ∃ x : ℝ, x = CD * (12 * CKs) * (1 + 2 ^ (2 * mβ + 2) * Cr) := ⟨_, rfl⟩
  have hCDr0 : 0 ≤ CDr := by rw [hCDr]; positivity
  obtain ⟨Nabs, habs⟩ :=
    Layer.polylog_absorb (16 * (12 * 2 ^ (mβ + 1) * CDr * (2 ^ Mβ + 1) ^ eD *
        ((Mβ : ℝ) + 1) * Cωm * 2 *
      Crp (mβ + 2 + (mβ + 1)) * (2 ^ Mβ + 1) * (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) *
        (((mβ + 2 : ℕ) : ℝ) + 1) * 2 ^ Mβ * ((Mβ : ℝ) + 1) *
      Cωm * 2 * (4 * (2 ^ Mβ + 1)) ^ (mβ + 2) * (2 + Cb mβ) ^ mβ))
    (Cωm + Cωm + Cb mβ * mβ + max Cg 0 * ((eD + 3 * mβ + 3 * (mβ + 2) + 5 : ℕ) : ℝ) + max Cg 0 * mβ)
      (11 / 4) (by norm_num)
  refine ⟨max (max (max ND Nrp) (max Npc Nb)) Nabs, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM cq ct Q T hQ hT
  have hNa : max (max ND Nrp) (max Npc Nb) ≤ p.N := le_trans (le_max_left _ _) hpN
  have hND : ND ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNa
  have hNrp : Nrp ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNa
  have hNpc : Npc ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hNb : Nb ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  have hNabs : Nabs ≤ p.N := le_trans (le_max_right _ _) hpN
  obtain ⟨hm0e, hMe, hm0le, hMle⟩ := Layer.layerParams_orders p
  have hm0 : p.m0 = mβ := by rw [hm0e, hpβ, hmβ]
  have hM : p.M = Mβ := by rw [hMe, hpβ, hMβ]
  have hm0le' : (mβ : ℝ) ≤ 1 / (8 * p.β) := by rw [← hm0]; exact hm0le
  have hMle' : 1 / p.β ^ 2 ≤ (Mβ : ℝ) + 1 := by rw [← hM]; exact hMle
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = p.m0 - j' := ⟨_, rfl⟩
  have hmj : m + j' = mβ := by omega
  have hjt : j' + 1 ≤ mβ + 2 := by omega
  have hmle : m ≤ mβ := by omega
  rw [← hm]
  have hG := hH.gauge
  have hab : B.tIn < B.τ := hH.wf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := le_trans zero_le_one hlog
  have hΓ1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hΓ0 : 0 ≤ p.gauge Cg := le_trans zero_le_one hΓ1
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hBg' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBg hj'
  have hL1 : 1 ≤ L := le_trans K.P_one hBg.planar.P_le
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  have hγ0 : 0 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar; exact (div_pos (by norm_num) hG.psi0_pos).le
  have hγΓ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hXs : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := timeRows_layerSums_ring_s_unq_1_aux_X R hH.wf
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hN12 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1' (by have := p.β_le; linarith)
  obtain ⟨hϑ0', hϑple⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_env1 p R hA t ht
  have hϑp0 : ∀ t', 0 ≤ max (envScale p R 1 t') 0 := fun t' ↦ le_max_right _ _
  obtain ⟨ϑc, hϑc⟩ : ∃ x : ℝ, x = 2 * p.N ^ (-1 + p.β) := ⟨_, rfl⟩
  have hϑc0 : 0 ≤ ϑc := by rw [hϑc]; positivity
  have hϑcle : ∀ t' ∈ Icc B.tIn B.τ, max (envScale p R 1 t') 0 ≤ 32 * ϑc := fun t' ht' ↦ by
    rw [hϑc]; have :=
      (time_rates_force_good_leakSelf_ring_s_lit3_1_aux_env1 p R hA t' ht').2; linarith
  have hEnvDom : ∀ t' ∈ Icc B.tIn B.τ,
      Cωs * Real.log p.N ^ Cωs * max (envScale p R 1 t') 0 ≤ Cωm * Real.log p.N ^ Cωm * ϑc :=
        fun t' ht' ↦ by
    have h1 : Real.log p.N ^ Cωs ≤ Real.log p.N ^ Cωm := Real.rpow_le_rpow_of_exponent_le hlog hCωsm
    calc Cωs * Real.log p.N ^ Cωs * max (envScale p R 1 t') 0 ≤
          Cωs * Real.log p.N ^ Cωs * (32 * ϑc) :=
          mul_le_mul_of_nonneg_left (hϑcle t' ht') (mul_nonneg hCωs0 (Real.rpow_nonneg hlog0 _))
      _ = Cωm * Real.log p.N ^ Cωs * ϑc := by rw [hCωm]; ring
      _ ≤ Cωm * Real.log p.N ^ Cωm * ϑc := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCωm0) hϑc0
  obtain ⟨hσ0, hσΓ⟩ := Layer.time_rates_force_good_leak_aux_sigma p B.toBackground K Nprev Cg hG
  obtain ⟨hν0, hνle⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hA00 : 0 ≤ Cωm * Real.log p.N ^ Cωm * ϑc :=
    mul_nonneg (mul_nonneg hCωm0 (Real.rpow_nonneg hlog0 _)) hϑc0
  have hP1 : 1 ≤ K.P := K.P_one
  obtain ⟨-, -, hampj⟩ := hkin p hpβ hNb R K Nprev hH hA j' L hBg'
  obtain ⟨bbar, hbb⟩ : ∃ x : ℝ, x = Cb j' * Real.log p.N ^ Cb j' * L := ⟨_, rfl⟩
  have hCbj0 : 0 ≤ Cb j' := le_trans zero_le_one (hCxb1 _).2
  have hbbar0 : 0 ≤ bbar := by rw [hbb]; positivity
  have hbbar : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hampj a ha s hs).trans ?_
    have h1 : Cb a ≤ Cb j' := hCbm _ _ ha
    have h2 : Real.log p.N ^ Cb a ≤ Real.log p.N ^ Cb j' := Real.rpow_le_rpow_of_exponent_le hlog h1
    rw [hbb, pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCbj0) hL0) (pow_nonneg hL0 _)
  have hbbj : bbar ≤ Cb mβ * Real.log p.N ^ Cb mβ * L := by
    have h1 : Cb j' ≤ Cb mβ := hCbm _ _ (by omega)
    have h2 : Real.log p.N ^ Cb j' ≤ Real.log p.N ^ Cb mβ :=
      Real.rpow_le_rpow_of_exponent_le hlog h1
    rw [hbb]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) hCb0) hL0
  obtain ⟨hlam1, hlamN, hPc⟩ := hpcs p hpβ hNpc R K Nprev hH hA j' L hBg' hNL bbar hbbar0 hbbar
  clear hpcs
  obtain ⟨hzQ, hLQ, hETQ, -, -, -, -, -⟩ := hPc jp hjp1 hjpM cq Q hQ
  obtain ⟨-, hLT, -, hsmT, hsuppT, haθT0, haωT0, hrowsT⟩ := hPc jp hjp1 hjpM ct T hT
  clear hPc
  have hcq : cq ≤ jp := by rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hct : ct ≤ jp := by rcases hT with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hLb0 : 0 ≤ L + bbar * B.sigma κ := add_nonneg hL0 (mul_nonneg hbbar0 hσ0)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg hLb0 hlam0
  have hX : p.N * L + ρ ≤ (2 + Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * p.N * L := by
    have hbs : bbar * B.sigma κ ≤ (Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * L := by
      calc bbar * B.sigma κ ≤ (Cb mβ * Real.log p.N ^ Cb mβ * L) * p.gauge Cg := mul_le_mul hbbj hσΓ
            hσ0 (by positivity)
        _ = (Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * L := by ring
    have hρle : ρ ≤ (L + (Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * L) * p.N := by
      rw [hρ]; exact mul_le_mul (add_le_add le_rfl hbs) hlamN hlam0 (by positivity)
    calc p.N * L + ρ ≤ p.N * L + (L + (Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * L) *
          p.N := add_le_add le_rfl hρle
      _ = (2 + Cb mβ * Real.log p.N ^ Cb mβ * p.gauge Cg) * p.N * L := by ring
  have hX0 : 0 ≤ p.N * L + ρ := add_nonneg (mul_nonneg hNpos.le hL0) hρ0
  have hX12 : p.N ^ (1 - 2 * p.β) * L + ρ ≤ p.N * L + ρ := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1' (show 1 - 2 * p.β ≤
        1 by have := p.β_pos; linarith)
    rw [Real.rpow_one] at h
    exact add_le_add (mul_le_mul_of_nonneg_right h hL0) le_rfl
  have hX120 : 0 ≤ p.N ^ (1 - 2 * p.β) * L + ρ :=
    add_nonneg (mul_nonneg (le_trans zero_le_one hN12) hL0) hρ0
  have hGq0 : ∀ (i : ℕ) (t' : ℝ), 0 ≤
      B.nu κ p.N * ((cq : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
      max (envScale p R 1 t') 0 * Layer.lamPow p i)) := fun i t' ↦
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCω0 i)
      (Real.rpow_nonneg hlog0 _)) (pow_nonneg hLb0 _)) (hϑp0 t'))
        (by positivity)))
  have hG00 : 0 ≤ B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc)) :=
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _) hA00)
  have hGqle : ∀ i ≤ j' + 1, ∀ t' ∈ Icc B.tIn B.τ,
      B.nu κ p.N * ((cq : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
        max (envScale p R 1 t') 0 * Layer.lamPow p i)) ≤
        B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc)) * ρ ^ i := by
    intro i hi t' ht'
    rw [hρ, mul_assoc (B.nu κ p.N)]
    refine (mul_le_mul_of_nonneg_left
        (Layer.time_rates_force_good_leak_aux_Adom p _ _ _ _ _ _ i (Nat.cast_nonneg _) (hCω0 i)
      (hCωsle i (by omega)) hlog hLb0 (hϑp0 t')) hν0).trans ?_
    apply mul_le_mul_of_nonneg_left _ hν0
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg hLb0 hlam0) _)
    exact mul_le_mul_of_nonneg_left (hEnvDom t' ht') (Nat.cast_nonneg _)
  have hDc := hDall p hpβ hND hM R K Nprev hH hA j' L hBg' hjt Q
    (fun i t' ↦
      B.nu κ p.N * ((cq : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
        max (envScale p R 1 t') 0 *
      Layer.lamPow p i)))
    (B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc))) ρ hρ0 hG00 hGq0 hGqle
    (fun q s ↦ (hzQ q s).2) ?_
  swap
  · intro l hl q
    exact (hETQ l hl q).2
  clear hDall
  obtain ⟨D0, hD0s, hD0eq, hD0r⟩ := hDc 0
  obtain ⟨D1, hD1s, hD1eq, hD1r⟩ := hDc 1
  clear hDc
  have hrpT := hrp p hpβ hNrp R K Nprev hH hA j' L hBg' (p.gauge Cg ^ 2)
      (Xt_le_gauge_ring g Cg p R K Nprev hH) T (2 * mβ + 2 * Mβ + 5)
    (p.N ^ (2 * p.β)) _ _ hlam1 hlamN haθT0 haωT0 hsmT hrowsT hsuppT
  clear hrp hrowsT
  obtain ⟨⟨hOmS, hThS⟩, hvanT⟩ :=
    Layer.time_rates_force_good_leak_aux_real_smooth R.X hXs p.N T hsmT
  have hTzO : ∀ s ∈ Icc B.tIn B.τ, ∀ y, y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) →
      Layer.Pres2.realOm R.X p.N T s y = 0 :=
    fun s hs y hy ↦ (hvanT _ hsuppT s hs y fun h ↦ hy (Metric.ball_subset_closedBall h)).1
  have hTzT : ∀ s ∈ Icc B.tIn B.τ, ∀ y, y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) →
      Layer.Pres2.realTh R.X p.N T s y = 0 :=
    fun s hs y hy ↦ (hvanT _ hsuppT s hs y fun h ↦ hy (Metric.ball_subset_closedBall h)).2
  have hℓ0 : 0 ≤ p.gammaStar * p.ell := (hH.phase t ht).ℓ'_pos.le
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := (hH.phase t ht).ℓ'_le.trans (min_le_left _ _)
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    (hH.phase t ht).ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR0 : 0 < g.R₀ := g.R₀_pos
  have hℓR' : p.gammaStar * p.ell < g.R₀ := by linarith
  have hLT1θ : (1 : ℝ) ≤ (T.th.L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hLT1ω : (1 : ℝ) ≤ (T.om.L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hLQ1 : (1 : ℝ) ≤ (Q.om.L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h2jp : (2 : ℝ) ^ jp ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) (hM ▸ hjpM)
  have hLTθ : (T.th.L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have : (T.th.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLT.1
    linarith
  have hLTω : (T.om.L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have : (T.om.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLT.2
    linarith
  have hLQle : (Q.om.L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have : (Q.om.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLQ.2
    linarith
  have hcq' : (cq : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : (cq : ℝ) ≤ Mβ := by exact_mod_cast (hcq.trans (hM ▸ hjpM))
    linarith
  have hct' : (ct : ℝ) ≤ (Mβ : ℝ) + 1 := by
    have : (ct : ℝ) ≤ Mβ := by exact_mod_cast (hct.trans (hM ▸ hjpM))
    linarith
  have hAθ : ∀ i' ≤ j', (ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
      max (envScale p R 1 t) 0 *
      Layer.lamPow p i') ≤ 1 * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc)) * ρ ^
        i' := fun i' hi' ↦ by
    rw [one_mul, hρ]
    refine (Layer.time_rates_force_good_leak_aux_Adom p _ _ _ _ _ _ i' (Nat.cast_nonneg _) (hCω0 i')
        (hCωsle i' (by omega)) hlog hLb0
      (hϑp0 t)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg hLb0 hlam0) _)
    exact mul_le_mul_of_nonneg_left (hEnvDom t ht) (Nat.cast_nonneg _)
  have hAω : ∀ i' ≤ j', B.nu κ p.N * 2 ^ jp *
      ((ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
      max (envScale p R 1 t) 0 * Layer.lamPow p i')) ≤ B.nu κ p.N * 2 ^ jp * ((ct :
        ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc)) *
      ρ ^ i' := fun i' hi' ↦ by
    rw [mul_assoc (B.nu κ p.N * 2 ^ jp)]
    have h := hAθ i' hi'
    rw [one_mul] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  obtain ⟨Crp', hCrp'⟩ : ∃ x : ℝ, x = Crp (mβ + 2 + (mβ + 1)) := ⟨_, rfl⟩
  have hCrp'0 : 0 ≤ Crp' := by rw [hCrp']; exact hCtop0
  obtain ⟨A0θ, hA0θ⟩ : ∃ x : ℝ, x = 1 * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc)) := ⟨_, rfl⟩
  obtain ⟨A0ω, hA0ω⟩ : ∃ x : ℝ, x =
      B.nu κ p.N * 2 ^ jp * ((ct : ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc)) := ⟨_, rfl⟩
  have hA0θ0 : 0 ≤ A0θ := by
    rw [hA0θ]; exact mul_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hA00)
  have hA0ω0 : 0 ≤ A0ω := by
    rw [hA0ω]; exact mul_nonneg (mul_nonneg hν0 (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) hA00)
  obtain ⟨Kθ, hKθ⟩ : ∃ x : ℝ, x =
      Crp' * ((T.th.L : ℝ) + 1) * (2 * ((T.th.L : ℝ) + 1) * p.gauge Cg ^ 2) ^ (m + 1) *
      (((mβ + 2 : ℕ) : ℝ) + 1) * A0θ * (4 * p.gauge Cg ^ 3 * ((T.th.L : ℝ) + 1)) ^ (mβ + 2) :=
        ⟨_, rfl⟩
  obtain ⟨Kω, hKω⟩ : ∃ f : ℕ → ℝ, f = fun k ↦
      Crp' * ((T.om.L : ℝ) + 1) * (2 * ((T.om.L : ℝ) + 1) * p.gauge Cg ^ 2) ^ k *
      (((mβ + 2 : ℕ) : ℝ) + 1) * A0ω * (4 * p.gauge Cg ^ 3 * ((T.om.L : ℝ) + 1)) ^ (mβ + 2) :=
        ⟨_, rfl⟩
  have hjt0 : (0 : ℝ) ≤ ((mβ + 2 : ℕ) : ℝ) + 1 := by positivity
  have hKθ0 : 0 ≤ Kθ := by rw [hKθ]; positivity
  have hKω0 : ∀ k, 0 ≤ Kω k := fun k ↦ by rw [hKω]; positivity
  have hTgθ : ∀ i ≤ j', Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ Layer.Pres2.realTh R.X p.N T s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Kθ * p.N ^ (m + 1) * (p.N * L + ρ) ^ i) := by
    intro i hi
    refine ((hrpT i (by omega) (m + 1) (by omega) t ht).1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := Layer.time_rates_force_good_leak_aux_rp_bound Crp hCrp1 hCrpm
      (fun i' t' ↦ (ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
        max (envScale p R 1 t') 0 * Layer.lamPow p i'))
      A0θ ρ t i (m + 1) (mβ + 2) (mβ + 1) (by omega) (by omega)
      p.N _ _ p.gammaStar (p.gauge Cg) L (K.P ^ 2) hNpos hN12 hLT1θ hγ0 hγΓ hΓ1 hL1
        (pow_nonneg (le_trans zero_le_one hP1) _) hBg.planar.P2_le hρ0
      hA0θ0 (fun i' ↦ haθT0 i' t) (fun i' hi' ↦ by rw [hA0θ]; exact hAθ i' (hi'.trans hi))
    refine h.trans ?_
    rw [hKθ, hCrp']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX120 hX12 i) (by positivity)
  have hTgω : ∀ k, m ≤ k → k ≤ mβ + 1 → ∀ i ≤ j', Analysis.cnorm k (fun x ↦ iteratedDerivWithin i
      (fun s ↦ Layer.Pres2.realOm R.X p.N T s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Kω k * p.N ^ k * (p.N * L + ρ) ^ i) := by
    intro k _ hk i hi
    refine ((hrpT i (by omega) k (by omega) t ht).2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := Layer.time_rates_force_good_leak_aux_rp_bound Crp hCrp1 hCrpm
      (fun i' t' ↦ B.nu κ p.N * 2 ^ jp *
        ((ct : ℝ) * (Cω i' * Real.log p.N ^ Cω i' * (L + bbar * B.sigma κ) ^ i' *
        max (envScale p R 1 t') 0 * Layer.lamPow p i')))
      A0ω ρ t i k (mβ + 2) (mβ + 1) (by omega) hk p.N _ _ p.gammaStar (p.gauge Cg) L (K.P ^ 2) hNpos
        hN12 hLT1ω hγ0 hγΓ hΓ1 hL1
      (pow_nonneg (le_trans zero_le_one hP1) _) hBg.planar.P2_le hρ0 hA0ω0 (fun i' ↦ haωT0 i' t)
      (fun i' hi' ↦ by rw [hA0ω]; exact hAω i' (hi'.trans hi))
    refine h.trans ?_
    rw [hKω, hCrp']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX120 hX12 i) (by positivity)
  clear hrpT
  obtain ⟨U, hUdef⟩ : ∃ x : ℝ, x = CD * p.gauge Cg ^ eD * ((Q.om.L : ℝ) + 1) ^ eD *
      (B.nu κ p.N * ((cq : ℝ) * (Cωm * Real.log p.N ^ Cωm * ϑc))) * p.N ^ m *
      (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1) := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hUdef]; positivity
  have hm2 : m + 2 * Mβ + 2 + (j' + 1) ≤ 2 * mβ + 2 * Mβ + 5 := by omega
  obtain ⟨u, hu⟩ : ∃ u : ℝ → R2 → R2, u = fun s y ↦ (D0 s y) • e 0 + (D1 s y) • e 1 := ⟨_, rfl⟩
  have hu0 : (fun s y ↦ u s y 0) = D0 := by funext s y; rw [hu]; simp [e]
  have hu1 : (fun s y ↦ u s y 1) = D1 := by funext s y; rw [hu]; simp [e]
  have huc : ∀ c : Fin 2, (fun s y ↦ u s y c) = if c = 0 then D0 else D1 := by
    intro c; fin_cases c
    · simpa using hu0
    · simpa using hu1
  have huS : ∀ c : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦ u s y c) := by
    intro c; rw [huc]; split_ifs
    · exact hD0s
    · exact hD1s
  have hUrows : ∀ c : Fin 2, ∀ i ≤ j',
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ u s x c) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (U * (p.N * L + ρ) ^ i) := by
    intro c i hi
    have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ u s x c) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin i (fun s ↦ (if c = 0 then D0 else D1) s x)
          (Icc B.tIn B.τ) t := by
      funext x; rw [← huc]
    rw [hfun, hUdef]
    split_ifs
    · exact hD0r i (by omega) m hm2 t ht
    · exact hD1r i (by omega) m hm2 t ht
  have hpdz : ∀ (f : R2 → ℝ) (r : ℝ), (∀ y, y ∉ Metric.closedBall (0 : R2) r → f y = 0) →
      ∀ (c : Fin 2) (x : R2), x ∉ Metric.closedBall (0 : R2) r → pd c f x = 0 := by
    intro f r hf c x hx
    have hev : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
        (fun y hy ↦ hf y hy)
    change (fderiv ℝ f x) (e c) = 0
    rw [hev.fderiv_eq]; simp
  have hxcrows : ∀ n, 1 ≤ n → n ≤ j' → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) s‖ ≤ 1 * L ^ n := by
    intro n hn1 hn s hs
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    refine (hBg.dtXc i (by omega) s hs).trans ?_
    calc K.P * L ^ i ≤ L * L ^ i := mul_le_mul_of_nonneg_right hBg.planar.P_le (pow_nonneg hL0 _)
      _ = 1 * L ^ (i + 1) := by ring
  obtain ⟨qr, hqrs, hqreq, hqrb⟩ :=
    hradI j' hab B.xc (fun s hs ↦ hH.wf.node_ok s hs) hBg.smoothXc 1 L (p.gauge Cg)
    le_rfl hL1 hH.r0_gauge.2 hxcrows
  obtain ⟨Fθ, hFθ⟩ : ∃ f : ℝ → R2 → ℝ, f = fun s x ↦
      advect (u s) (Layer.Pres2.realTh R.X p.N T s) x :=
    ⟨_, rfl⟩
  obtain ⟨Fω, hFω⟩ : ∃ f : ℝ → R2 → ℝ, f = fun s x ↦
      advect (u s) (Layer.Pres2.realOm R.X p.N T s) x +
      (-(u s x 1 * qr s x)) * Layer.Pres2.realOm R.X p.N T s x := ⟨_, rfl⟩
  have hfar : ∀ x : R2, x ∉ Metric.ball (0 : R2) g.R₀ →
      x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := by
    intro x hx hx'
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact hx (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hDu : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∈ Metric.ball (0 : R2) g.R₀, ∀ c : Fin 2,
      (Def46r.vEx B Kop R p.N Q s x - Def46r.vMf B R p.N Q s x) c = u s x c := by
    intro s hs x hx c
    have hx2 : ‖x‖ ≤ 2 * g.R₀ := by rw [Metric.mem_ball, dist_zero_right] at hx; linarith
    fin_cases c
    · change _ = (fun s y ↦ u s y 0) s x; rw [hu0]; exact (hD0eq s hs x hx2).symm
    · change _ = (fun s y ↦ u s y 1) s x; rw [hu1]; exact (hD1eq s hs x hx2).symm
  have hagθ : ∀ x, ∀ s ∈ Icc B.tIn B.τ,
      advect (fun y ↦ Def46r.vEx B Kop R p.N Q s y - Def46r.vMf B R p.N Q s y)
        (Layer.Pres2.realTh R.X p.N T s) x = Fθ s x := by
    intro x s hs
    rw [hFθ]
    by_cases hx : x ∈ Metric.ball (0 : R2) g.R₀
    · simp only [advect, hDu s hs x hx]
    · have h0 := hpdz _ _ (hTzT s hs) 0 x (hfar x hx)
      have h1 := hpdz _ _ (hTzT s hs) 1 x (hfar x hx)
      simp only [advect, h0, h1, mul_zero, add_zero]
  have hagω : ∀ x, ∀ s ∈ Icc B.tIn B.τ,
      advect (fun y ↦ Def46r.vEx B Kop R p.N Q s y - Def46r.vMf B R p.N Q s y)
        (Layer.Pres2.realOm R.X p.N T s) x -
        ((Def46r.vEx B Kop R p.N Q s x - Def46r.vMf B R p.N Q s x) 1 / B.rad s x) *
          Layer.Pres2.realOm R.X p.N T s x = Fω s x := by
    intro x s hs
    rw [hFω]
    by_cases hx : x ∈ Metric.ball (0 : R2) g.R₀
    · have hq : qr s x = (B.rad s x)⁻¹ := hqreq s hs x hx
      simp only [advect, hDu s hs x hx, hq, div_eq_mul_inv]
      ring
    · have h0 := hpdz _ _ (hTzO s hs) 0 x (hfar x hx)
      have h1 := hpdz _ _ (hTzO s hs) 1 x (hfar x hx)
      simp only [advect, h0, h1, hTzO s hs x (hfar x hx), mul_zero, add_zero, sub_zero]
  have hθfun : (fun x ↦ iteratedDerivWithin j' (fun s ↦
      advect (fun y ↦ Def46r.vEx B Kop R p.N Q s y - Def46r.vMf B R p.N Q s y)
        (Layer.Pres2.realTh R.X p.N T s) x)
      (Icc B.tIn B.τ) t) = fun x ↦ iteratedDerivWithin j' (fun s ↦ Fθ s x) (Icc B.tIn B.τ) t := by
    funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hagθ x s hs) ht
  have hωfun : (fun x ↦ iteratedDerivWithin j' (fun s ↦
      advect (fun y ↦ Def46r.vEx B Kop R p.N Q s y - Def46r.vMf B R p.N Q s y)
        (Layer.Pres2.realOm R.X p.N T s) x -
        ((Def46r.vEx B Kop R p.N Q s x - Def46r.vMf B R p.N Q s x) 1 / B.rad s x) *
          Layer.Pres2.realOm R.X p.N T s x)
      (Icc B.tIn B.τ) t) = fun x ↦ iteratedDerivWithin j' (fun s ↦ Fω s x) (Icc B.tIn B.τ) t := by
    funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hagω x s hs) ht
  rw [hθfun, hωfun]
  obtain ⟨X, hXdef⟩ : ∃ x : ℝ, x = p.N * L + ρ := ⟨_, rfl⟩
  rw [← hXdef] at hTgθ hTgω hUrows hX hX0
  have hX1 : 1 ≤ X := by
    have h := mul_le_mul hN1' hL1 zero_le_one hNpos.le
    rw [one_mul] at h; rw [hXdef]; linarith only [h, hρ0]
  have hLX : L ≤ X := by
    have h := mul_le_mul_of_nonneg_right hN1' hL0
    rw [one_mul] at h; rw [hXdef]; linarith only [h, hρ0]
  have hGm : (1 : ℝ) ≤ p.gauge Cg ^ m := one_le_pow₀ hΓ1
  have hqrAf : ∀ i ≤ j', ∀ (w : List (Fin 2)), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) g.R₀,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ qr s x) (Icc B.tIn B.τ) t) y| ≤
        Cr * p.gauge Cg ^ m * L ^ i := by
    intro i hi w hw y hy
    refine (hqrb i hi t ht w (by omega) y hy).trans ?_
    rw [one_pow, mul_one]
    have h1 : Crf j' ≤ Cr := hCrle j' (by omega)
    have h2 : p.gauge Cg ^ w.length ≤ p.gauge Cg ^ m := pow_le_pow_right₀ hΓ1 hw
    calc Crf j' * L ^ i * p.gauge Cg ^ w.length ≤ Cr * L ^ i * p.gauge Cg ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hL0 _)) h2 (by positivity)
            (by positivity)
      _ = Cr * p.gauge Cg ^ m * L ^ i := by ring
  have hKNm : ∀ Qf : R2 → ℝ, ContDiff ℝ ∞ Qf → HasCompactSupport Qf →
      tsupport Qf ⊆ Metric.closedBall 0 g.R₀ →
      velCnormRing g (B.xc t) m (KN Kop (B.xc t) Qf) ≤ CK m * Analysis.cnorm m Qf :=
    fun Qf h1 h2 h3 ↦ hCK m (B.xc t) (hH.wf.node_ok t ht) Qf h1 h2 h3
  obtain ⟨hθ, hω⟩ := time_rates_force_good_brace_ring_s_asm_5_aux_slotsR2 hab g g.R₀ g.R₀ Kop
      (B.xc t) (CK m) m j' hKNm u qr _ _ huS hqrs hThS hOmS _ hℓR' hℓR'.le hTzO t ht
    U X L Cr (p.gauge Cg ^ m) (Kθ * p.N ^ (m + 1)) (fun k ↦ Kω k * p.N ^ k) hU0 hX1 hLX hL0 hCr0 hGm
      (by positivity)
    (fun k ↦ by have := hKω0 k; positivity) hUrows hTgθ (fun k hk1 hk2 ↦
      hTgω k hk1 (by omega)) hqrAf
  rw [hFθ]
  rw [hFω]
  change _ + velCnormRing g (B.xc t) m (KN Kop (B.xc t) _) ≤ _
  have hSlθ : (1 : ℝ) ≤ p.N * p.gauge Cg * 2 ^ Mβ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1' hΓ1)
      (one_le_pow₀ (by norm_num))
  have hSlω0 : 0 ≤ B.nu κ p.N * 2 ^ jp := by positivity
  have hSlω : B.nu κ p.N * 2 ^ jp ≤ p.N * p.gauge Cg * 2 ^ Mβ :=
    mul_le_mul hνle h2jp (by positivity) (by positivity)
  have hV1 : (1 : ℝ) ≤ 12 * p.gauge Cg := by linarith only [hΓ1]
  have hcg0 : 0 ≤ max Cg 0 := le_max_right _ _
  obtain ⟨CDω, hCDω⟩ : ∃ x : ℝ, x = CD * CKs * (1 + 2 ^ mβ * Cr) * p.gauge Cg ^ mβ := ⟨_, rfl⟩
  have hCDω0 : 0 ≤ CDω := by rw [hCDω]; positivity
  obtain ⟨hCDle, hCDωle⟩ : CD ≤ CDω ∧ CDω ≤ CDr * Real.log p.N ^ (max Cg 0 * (mβ : ℝ)) := by
    rw [hCDω, hCDr]; exact time_rates_force_good_leakSelf_ring_s_lit3_1_aux_consts CD CKs Cr
        (p.gauge Cg) (Real.log p.N) (max Cg 0) mβ hCD0 hCKs1 hCr0 hΓ1 hlog0 hΓG
  have habsOf : ∀ C' : ℝ, 0 ≤ C' → C' ≤ CDr * Real.log p.N ^ (max Cg 0 * (mβ : ℝ)) →
      16 * (12 * 2 ^ (mβ + 1) * C' * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 *
        Crp (mβ + 2 + (mβ + 1)) * (2 ^ Mβ + 1) *
        (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * (((mβ + 2 : ℕ) : ℝ) + 1) * 2 ^ Mβ * ((Mβ : ℝ) + 1) * Cωm *
          2 * (4 * (2 ^ Mβ + 1)) ^ (mβ + 2) *
        (2 + Cb mβ) ^ mβ) * Real.log p.N ^ (Cωm + Cωm + Cb mβ * mβ +
          max Cg 0 * ((eD + 3 * mβ + 3 * (mβ + 2) + 5 : ℕ) : ℝ)) ≤
      p.N ^ (11 / 4 : ℝ) := by
    intro C' _ hC'
    have h := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_absorb
        (16 * (12 * 2 ^ (mβ + 1) * (2 ^ Mβ + 1) ^ eD * ((Mβ : ℝ) + 1) * Cωm * 2 *
          Crp (mβ + 2 + (mβ + 1)) * (2 ^ Mβ + 1) *
        (2 * (2 ^ Mβ + 1)) ^ (mβ + 1) * (((mβ + 2 : ℕ) : ℝ) + 1) * 2 ^ Mβ * ((Mβ : ℝ) + 1) * Cωm *
          2 * (4 * (2 ^ Mβ + 1)) ^ (mβ + 2) *
        (2 + Cb mβ) ^ mβ)) C' CDr (Real.log p.N)
      (Cωm + Cωm + Cb mβ * mβ + max Cg 0 * ((eD + 3 * mβ + 3 * (mβ + 2) + 5 : ℕ) : ℝ))
        (max Cg 0 * (mβ : ℝ)) (p.N ^ (11 / 4 : ℝ))
      (by positivity) hlog hC' (by
        have h0 := habs p.N hNabs
        refine le_trans (le_of_eq ?_) h0
        ring)
    refine le_trans (le_of_eq ?_) h
    ring
  have hfinθ := Layer.time_rates_force_good_leak_aux_final p.β p.β_pos p.β_le mβ Mβ m j' eD (mβ + 2)
      hmj hm0le' hMle' p.N (Real.log p.N)
    (max Cg 0) (p.gauge Cg) L (B.nu κ p.N) ϑc 1 1 X ((Q.om.L : ℝ) + 1)
    ((T.th.L : ℝ) + 1) cq ct CD Crp' Cωm (Cb mβ) hN1' hlog hΓ1 hΓG hL1 hν0 hνle
    hϑc0 (le_of_eq hϑc) zero_le_one hSlθ hV1
    hX0 hX hCb0 hLQ1 hLQle hLT1θ hLTθ (Nat.cast_nonneg _) hcq' (Nat.cast_nonneg _) hct'
      hCD0 hCrp'0 hCωm0
    (by rw [hCrp'] at *; exact habsOf CD hCD0 (hCDle.trans hCDωle))
  have hfinω := Layer.time_rates_force_good_leak_aux_final p.β p.β_pos p.β_le mβ Mβ m j' eD (mβ + 2)
      hmj hm0le' hMle' p.N (Real.log p.N)
    (max Cg 0) (p.gauge Cg) L (B.nu κ p.N) ϑc (B.nu κ p.N * 2 ^ jp) 1 X ((Q.om.L : ℝ) + 1)
    ((T.om.L : ℝ) + 1) cq ct CDω Crp' Cωm (Cb mβ) hN1' hlog hΓ1 hΓG hL1 hν0 hνle
    hϑc0 (le_of_eq hϑc) hSlω0 hSlω hV1
    hX0 hX hCb0 hLQ1 hLQle hLT1ω hLTω (Nat.cast_nonneg _) hcq' (Nat.cast_nonneg _) hct'
      hCDω0 hCrp'0 hCωm0
    (by rw [hCrp'] at *; exact habsOf CDω hCDω0 hCDωle)
  have hposf : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 :=
    div_nonneg (mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)) (by norm_num)
  have h1 : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        advect (u s) (Layer.Pres2.realTh R.X p.N T s) x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
    refine hθ.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hfinθ))
    rw [hUdef, hKθ, hA0θ]; ring
  have hKq : Kω m ≤ Kω (m + 1) := by
    rw [hKω]; exact time_rates_force_good_leakSelf_ring_s_lit3_1_aux_Kmono Crp' _ _ _ A0ω m (mβ + 2)
        hCrp'0 hLT1ω hΓ1 hjt0 hA0ω0
  have hAr := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_omArith U (Kω m) (Kω (m + 1)) p.N X
      (CK m) CKs Cr (p.gauge Cg) m j' mβ hmj hU0 (hKω0 m) hKq hN1' hX0
    (CK m).coe_nonneg (hCKle m hmle) hCr0 hΓ1
  have h2 : velCnormRing g (B.xc t) m (KN Kop (B.xc t) (fun x ↦ iteratedDerivWithin j' (fun s ↦
      advect (u s) (Layer.Pres2.realOm R.X p.N T s) x + (-(u s x 1 * qr s x)) *
        Layer.Pres2.realOm R.X p.N
        T s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) := by
    refine hω.trans ?_
    change (CK m : ℝ≥0∞) *
        (ENNReal.ofReal (2 ^ (m + j' + 1) * U * (Kω (m + 1) * p.N ^ (m + 1)) * X ^ j') +
      ENNReal.ofReal (2 ^ m * U *
        (2 ^ m * Cr * p.gauge Cg ^ m * (Kω m * p.N ^ m) * 2 ^ j') * 2 ^ j' * X ^ j')) ≤ _
    have hA0' : 0 ≤ 2 ^ (m + j' + 1) * U * (Kω (m + 1) * p.N ^ (m + 1)) * X ^ j' := by
      have := hKω0 (m + 1); positivity
    have hB0' : 0 ≤ 2 ^ m * U * (2 ^ m * Cr * p.gauge Cg ^ m * (Kω m * p.N ^ m) * 2 ^ j') * 2 ^
        j' * X ^ j' := by
      have := hKω0 m; positivity
    have hmulE : ∀ S : ℝ, (CK m : ℝ≥0∞) * ENNReal.ofReal S = ENNReal.ofReal ((CK m : ℝ) * S) :=
      fun S ↦ by
      norm_num
    rw [← ENNReal.ofReal_add hA0' hB0', hmulE]
    refine ENNReal.ofReal_le_ofReal (hAr.trans (le_trans (le_of_eq ?_) hfinω))
    rw [hUdef, hKω, hA0ω, hCDω]; ring
  calc _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) +
        ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add hposf hposf]; congr 1; ring

/-- Time rates of the self leak: past a threshold in `N`, the `j'`-th time derivatives of the swirl
and vorticity self leaks of piece `jp` have combined norm of order `m0 - j'` at most
`L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_leakSelf_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x)
            (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  obtain ⟨Np, hpair⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_pair g Kop hK Pr β Cg hCg
  refine ⟨Np, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH _ hA _ _ j L hBT hNL j' hj' hjm t ht jp hjp1 hjpM
  exact hpair p hpβ hpN R K Nprev hH hA j L hBT hNL j' hj' hjm t ht jp hjp1 hjpM 1 jp
      (pieceFam Pr p R Nprev jp jp)
    (sumTo (pieceFam Pr p R Nprev jp) jp) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨le_rfl, rfl⟩)

/-- Time rates of the older leak, with the same bound `L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_leakOlder_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x)
            (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  obtain ⟨Np, hpair⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_pair g Kop hK Pr β Cg hCg
  refine ⟨Np, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH _ hA _ _ j L hBT hNL j' hj' hjm t ht jp hjp1 hjpM
  exact hpair p hpβ hpN R K Nprev hH hA j L hBT hNL j' hj' hjm t ht jp hjp1 hjpM (jp - 1) 1
    (sumTo (pieceFam Pr p R Nprev jp) (jp - 1)) (pieceFam Pr p R Nprev jp jp)
    (Or.inr ⟨by omega, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

end Layer
end Ring
end EulerBlowup
