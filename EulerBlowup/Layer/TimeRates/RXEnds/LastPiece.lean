/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

public import EulerBlowup.Layer.TimeRates.Sources
import BoussinesqBlowup.Layer.TimeRates.Force.Ends
import CAS.CEGA

/-!
# Time rows of the force of the last piece

Time rows of the force left by the last piece (`time_rates_force_ends_ring_s_pot_0_aux_itemH`): its
`j'`-th time derivatives have bounded swirl and velocity-form norms. The velocity law is bounded in
the ring velocity norm on smooth sources supported in a disc
(`time_rates_force_ends_ring_s_pot_0_aux_velKN`), and
`time_rates_force_ends_ring_s_pot_0_aux_arithH` does the arithmetic of the last-piece rows.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {g : RingGeom}

/-- Arithmetic of the last-piece time rows, ending in
`64 Cr (LF + 1) A₀ (j' + 1) S ^ (k + 2 j') L ^ j' N ^ (-3)`. -/
private theorem time_rates_force_ends_ring_s_pot_0_aux_arithH (N L S b es A₀ Cr LF MX γ P : ℝ)
    (j' k m0 M : ℕ)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hS : 1 ≤ S) (hb0 : 0 ≤ b) (hb80 : b ≤ 1 / 80) (hes : 0 ≤ es)
    (hA₀ : 0 ≤ A₀) (hCr : 0 ≤ Cr)
    (hLF : 0 ≤ LF) (hMX : 0 ≤ MX) (hγ : 0 ≤ γ)
    (hjk : j' + k = m0) (hS1 : (LF + 1) * (MX + 1) ≤ S) (hS2 : 2 * (LF + 1) * γ * (MX + 1) ≤ S)
    (hS3 : P ^ 2 ≤ L) (L' : ℝ)
    (hL'L : L ≤ L') (hL'S : L' ≤ S * L)
    (hexpo : (m0 : ℝ) + 1 + b - b * ((M : ℝ) - 1) - 3 * b / 2 ≤ -2)
    (hesb : es ≤ 64 * N ^ (-1 + b) * N ^ (-(b * ((M : ℝ) - 1)))) :
    Cr * (LF + 1) * (N * (LF + 1) * (MX + 1)) ^ k *
        ∑ a ∈ Finset.range (j' + 1), (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a *
          (A₀ * (L' * N ^ (2 * b)) ^ (j' - a) * es * N ^ (-(3 * b / 2))) ≤
      (64 * Cr * (LF + 1) * A₀ * ((j' : ℝ) + 1)) * S ^ (k + 2 * j') * L ^ j' * N ^ (-(3 : ℝ)) := by
  exact Layer.time_rates_force_ends_aux_arithH_of_exp N L S b es A₀ Cr LF MX γ P 64
      (b * ((M : ℝ) - 1))
      (3 * b / 2) j' k m0
    hN hL hS hb0 hb80 hes hA₀ hCr hLF hMX hγ hjk hS1 hS2 hS3 L' hL'L hL'S (by norm_num)
      (by nlinarith) hesb

/-- The velocity law is bounded in the ring velocity norm on smooth sources supported in the disc of
radius `r ≤ R₀`: `C X` from `‖Q‖_{C^m} ≤ X`. -/
private theorem time_rates_force_ends_ring_s_pot_0_aux_velKN {g : RingGeom}
    {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ xc : R2, g.NodeOK xc →
    ∀ (Q : R2 → ℝ) (r X : ℝ),
      ContDiff ℝ ∞ Q → (∀ x : R2, r < ‖x‖ → Q x = 0) → r ≤ g.R₀ → 0 ≤ X →
      Analysis.cnorm m Q ≤ ENNReal.ofReal X → velCnormRing g xc m (velFormRing Kop xc Q) ≤
        ENNReal.ofReal (C * X) := by
  obtain ⟨C, hC⟩ := vM_ring_s_cyl_4_aux_p9_KN_cbound hK m
  refine ⟨C, C.val_nonneg, fun xc hxc Q r X hQ hz hr _ hQX ↦ ?_⟩
  have hts : tsupport Q ⊆ Metric.closedBall 0 r := @Evolution.tsupport_subset_of_vanish Q r hz
  have htsR : tsupport Q ⊆ Metric.closedBall 0 g.R₀ :=
    hts.trans (Metric.closedBall_subset_closedBall hr)
  have hcpt : HasCompactSupport Q :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) r)
      ((subset_tsupport Q).trans hts)
  have h := hC xc hxc Q hQ hcpt htsR
  unfold velFormRing
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
  gcongr

/-- Time rows of the force left by the last piece: its `j'`-th time derivatives have swirl and
velocity-form norms of order `m0 - j'` at most `L ^ j' N ^ (-1/4) / 2`. -/
theorem time_rates_force_ends_ring_s_pot_0_aux_itemH (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j')
            (fun x ↦ iteratedDerivWithin j' (fun s ↦
              Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) +
            velCnormRing g (B.xc t) (p.m0 - j')
              (velFormRing Kop (B.xc t) (fun x ↦ iteratedDerivWithin j'
                (fun s ↦ Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x)
                  (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hMβ1 : 1 ≤ Mβ := by cas
  have hexpo := m0_add_one_add_beta_sub_le β hβ0 hβ80 m0β Mβ hm0β hMβ
  obtain ⟨N₀, h48h⟩ := cnorm_last_error_le_ring g Kop hK Pr β Cg hCg
  obtain ⟨Cp, hCp0, N₁, hpieces⟩ := timeRows_pieces_ring g Pr β Cg hCg
  obtain ⟨Cr, hCr1, hCrm, N₂, hreal⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨Cx, Cb, hCxb, hCbm, N₃, hamp⟩ := timeRows_kin_ring g β Cg hCg
  have hCb1 : ∀ n, 1 ≤ Cb n := fun n ↦ (hCxb n).2
  have hjs := piece_jointSmooth_ring Pr β Cg
  obtain ⟨N₄, _⟩ : ∃ N₄ : ℝ, N₄ = 0 := ⟨0, rfl⟩
  obtain ⟨c₂, _, N₅, hphf⟩ := timeRows_phaseFactors_ring g β Cg
  choose Ck hCk0 hCk using fun m ↦ time_rates_force_ends_ring_s_pot_0_aux_velKN (g := g) hK m
  obtain ⟨CkS, hCkS⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), Ck i := ⟨_, rfl⟩
  have hCkS0 : 0 ≤ CkS := by rw [hCkS]; exact Finset.sum_nonneg fun i _ ↦ hCk0 i
  have hCkle : ∀ m ≤ m0β, Ck m ≤ CkS := fun m hm ↦ by
    rw [hCkS]; exact Finset.single_le_sum (fun i _ ↦ hCk0 i) (Finset.mem_range.mpr (by omega))
  obtain ⟨CpS, hCpS⟩ : ∃ x : ℝ, x = ∑ n ∈ Finset.range (2 * m0β + 1), Cp n := ⟨_, rfl⟩
  have hCpS0 : 0 ≤ CpS := by rw [hCpS]; exact Finset.sum_nonneg fun n _ ↦ hCp0 n
  have hCpn : ∀ n ≤ 2 * m0β, Cp n ≤ CpS := fun n hn ↦ by
    rw [hCpS]; exact Finset.single_le_sum (fun i _ ↦ hCp0 i) (Finset.mem_range.mpr (by omega))
  obtain ⟨CrM, hCrM⟩ : ∃ x : ℝ, x = Cr (2 * m0β) := ⟨_, rfl⟩
  have hCrM0 : 0 ≤ CrM := by rw [hCrM]; exact le_trans zero_le_one (hCr1 _)
  obtain ⟨LF, hLF⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (Mβ + 1) := ⟨_, rfl⟩
  have hLF1 : 1 ≤ LF := by rw [hLF]; exact one_le_pow₀ (by norm_num)
  have hLF0 : 0 ≤ LF := by linarith only [hLF1]
  have hLF10 : 0 ≤ LF + 1 := by linarith only [hLF1]
  obtain ⟨ASH, hASH⟩ : ∃ x : ℝ, x = 16 * (LF + 1) := ⟨_, rfl⟩
  have hASH1 : 1 ≤ ASH := by rw [hASH]; linarith
  obtain ⟨eH, heH⟩ : ∃ x : ℕ, x = 3 * m0β := ⟨_, rfl⟩
  obtain ⟨ATh, hATh⟩ : ∃ x : ℝ, x = 4 * (64 * CrM * (LF + 1) * CpS * ((m0β : ℝ) + 1)) *
      (ASH * Cb m0β) ^ eH := ⟨_, rfl⟩
  obtain ⟨AOm, hAOm⟩ : ∃ x : ℝ, x =
      4 * (CkS * (64 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH :=
    ⟨_, rfl⟩
  obtain ⟨N₆, hN₆⟩ := Layer.polylog_absorb ATh (CpS + Cg + (Cb m0β + 3 * Cg) * eH)
      (11 / 4) (by norm_num)
  obtain ⟨N₇, hN₇⟩ := Layer.polylog_absorb AOm (CpS + Cg + Cg + (Cb m0β + 3 * Cg) * eH)
      (7 / 4) (by norm_num)
  obtain ⟨N₈, hN₈⟩ := Layer.polylog_absorb g.R₀⁻¹ Cg (2 * β) (by linarith)
  refine ⟨max (max (max (max N₀ N₁) (max N₂ N₃)) (max (max N₄ N₅) (max (max N₆ N₇) N₈))) 4, ?_⟩
  intro p hp hN4 κ B R K Nprev hS _ hA _ _ j L hBTD hNL j' hj' hjm0 t ht
  have hG := hS.gauge
  have hN : max (max (max N₀ N₁) (max N₂ N₃)) (max (max N₄ N₅) (max (max N₆ N₇) N₈)) ≤ p.N :=
    le_trans (le_max_left _ _) hN4
  have hfour : (4 : ℝ) ≤ p.N := le_trans (le_max_right _ _) hN4
  have hN₀ : N₀ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₁ : N₁ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN₅ : N₅ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN6' :=
    hN₆ p.N
        (le_trans
          (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
            (le_max_right _ _)) hN)
  have hN7' :=
    hN₇ p.N
        (le_trans
          (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
            (le_max_right _ _)) hN)
  have hN8' :=
    hN₈ p.N
        (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN)
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 < Real.log p.N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hM1 : 1 ≤ p.M := hM ▸ hMβ1
  have hjtop : j' ≤ m0β := hm0 ▸ hjm0
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = p.gauge Cg := ⟨_, rfl⟩
  have hPG : K.P ≤ G := by rw [hGdef]; exact hG.P
  have hG1 : 1 ≤ G := le_trans K.P_one hPG
  have hG0 : 0 ≤ G := by linarith
  have hγs : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  have hγG : p.gammaStar ≤ G := by rw [hGdef]; exact hG.gammaStar
  have hγ0 : 0 < p.gammaStar := by linarith
  have hκG : κ ≤ G := by rw [hGdef]; exact hG.kappa.2.1
  have hAf1 : 1 ≤ B.Aflat := hG.Aflat.1
  have hAfG : B.Aflat ≤ G := by rw [hGdef]; exact hG.Aflat.2
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  have hσG : B.sigma κ ≤ G := by
    unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤
          Real.sqrt (G * G) := Real.sqrt_le_sqrt (mul_le_mul hκG hAfG (by linarith) hG0)
      _ = G := Real.sqrt_mul_self hG0
  have hnu0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hnuG : B.nu κ p.N ≤ p.N * G := by
    have h1 : κ / B.Aflat ≤ G * G := by
      rw [div_le_iff₀ (by linarith)]
      calc κ ≤ G := hκG
        _ = G * 1 * 1 := by ring
        _ ≤ G * G * B.Aflat := mul_le_mul (mul_le_mul_of_nonneg_left hG1 hG0) hAf1 zero_le_one
            (by positivity)
    have h2 : Real.sqrt (κ / B.Aflat) ≤ G :=
      (Real.sqrt_le_sqrt h1).trans (le_of_eq (Real.sqrt_mul_self hG0))
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * G
    exact mul_le_mul_of_nonneg_left h2 hNpos.le
  have hell : 0 < p.ell := p.ell_pos
  have hellN : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hL1 : 1 ≤ L := K.P_one.trans hBTD.planar.P_le
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = p.m0 - j' := ⟨_, rfl⟩
  have hjm : j' + m = p.m0 := by omega
  have hmle : m ≤ m0β := by omega
  have hsqrt : (2 : ℝ) ≤ p.N ^ (3 / 4 : ℝ) := by
    have h1 : Real.sqrt p.N ≤ p.N ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h2 : (2 : ℝ) ≤ Real.sqrt p.N := by
      rw [show (2 : ℝ) = Real.sqrt
          4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hfour
    linarith only [h1, h2]
  have hLj : 1 ≤ L ^ j' := one_le_pow₀ hL1
  rcases Nat.eq_zero_or_pos j' with hj0 | hjpos
  · subst hj0
    have h := h48h p hp hN₀ R K Nprev hS hA t ht
    simp only [iteratedDerivWithin_zero, Nat.sub_zero, pow_zero, one_mul]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : p.N ^ (-(1 / 4 : ℝ)) = p.N ^ (3 / 4 : ℝ) * p.N ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [e]
    calc p.N ^ (-(1 : ℝ)) = 2 * p.N ^ (-(1 : ℝ)) / 2 := by ring
      _ ≤ p.N ^ (3 / 4 : ℝ) * p.N ^ (-(1 : ℝ)) / 2 := by gcongr
  obtain ⟨jr, hjr⟩ : ∃ jr : ℕ, jr + 1 = j' := ⟨j' - 1, by omega⟩
  have hBj : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBTD hj'
  have hBjr : BgTimeDataRing κ p B K jr L := bgTimeDataRing_mono hBTD (by omega)
  obtain ⟨Λb, hΛb⟩ : ∃ x : ℝ, x = Cb m0β * Real.log p.N ^ Cb m0β := ⟨_, rfl⟩
  have hΛb1 : 1 ≤ Λb := by
    rw [hΛb]; exact one_le_mul_of_one_le_of_one_le (hCb1 _)
        (Real.one_le_rpow hlog1 (le_trans zero_le_one (hCb1 _)))
  have hΛb0 : 0 ≤ Λb := by linarith
  obtain ⟨-, -, hBa⟩ := hamp p hp hN₃ R K Nprev hS hA j' L hBj
  obtain ⟨bbar, hbbar⟩ : ∃ x : ℝ, x = Λb * L := ⟨_, rfl⟩
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  have hbbarb : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hBa a ha s hs).trans ?_
    have h1 : Cb a ≤ Cb m0β := hCbm a m0β (ha.trans hjtop)
    have h2 : Real.log p.N ^ Cb a ≤ Real.log p.N ^ Cb m0β :=
      Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : 0 ≤ Real.log p.N ^ Cb a := Real.rpow_nonneg hlog0.le _
    calc Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) =
          (Cb a * Real.log p.N ^ Cb a * L) * L ^ a := by ring
      _ ≤ (Cb m0β * Real.log p.N ^ Cb m0β * L) * L ^ a := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0 a)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (le_trans zero_le_one (hCb1 _))) hL0
      _ = bbar * L ^ a := by rw [hbbar, hΛb]
  obtain ⟨L', hL'⟩ : ∃ x : ℝ, x = L + bbar * B.sigma κ := ⟨_, rfl⟩
  have hL'L : L ≤ L' := by rw [hL']; exact le_add_of_nonneg_right (mul_nonneg hbbar0 hσ0)
  have hL'0 : 0 ≤ L' := hL0.trans hL'L
  have hsrc : ∀ (k : ℕ), ∀ t' ∈ Icc B.tIn B.τ, ∀ i ≤ j',
      SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) Cp L' p.M i k t' := by
    intro k t' ht' i hi
    rw [hL']
    exact ((hpieces p hp hN₁ R K Nprev hS hA j' L hBj hNL bbar hbbar0 hbbarb p.M hM1 le_rfl).2
        k t' ht').2 i hi
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ G ^ 2 := fun s hs ↦ by
    rw [hGdef]; exact Xt_le_gauge_ring g Cg p R K Nprev hS s hs
  have hFs : ∀ (l : ℕ) (q : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev p.M).th.g l q) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev p.M).om.g l q) := fun l q ↦
    ⟨(hjs p hp R K Nprev hS p.M hM1 l q).2.2.1, (hjs p hp R K Nprev hS p.M hM1 l q).2.2.2⟩
  have hFsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t' ∈ Icc B.tIn B.τ,
      tsupport ((Ftilde Pr p R Nprev p.M).th.g l q t') ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
      tsupport ((Ftilde Pr p R Nprev p.M).om.g l q t') ⊆ Metric.ball 0 (p.gammaStar * p.ell) := by
    intro l q t' ht'
    obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t' ht'
    obtain ⟨-, -, h3, h4⟩ := hsup p.M hM1 l q
    exact ⟨h3.trans hseed, h4.trans hseed⟩
  obtain ⟨-, -, hLth, hLom⟩ := piece_bands_ring_s_unq_2_aux_L Pr p R Nprev p.M hM1
  have hLthR : ((Ftilde Pr p R Nprev p.M).th.L : ℝ) ≤ LF := by rw [hLF, ← hM]; exact_mod_cast hLth
  have hLomR : ((Ftilde Pr p R Nprev p.M).om.L : ℝ) ≤ LF := by rw [hLF, ← hM]; exact_mod_cast hLom
  have hgr0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ R.growth t' := fun t' ht' ↦ (hA t' ht').1
  have hθ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hes0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R p.M t' := fun t' ht' ↦ by
    unfold envScale; exact mul_nonneg (mul_nonneg (hgr0 t' ht') hθ0) (Real.rpow_nonneg hNpos.le _)
  obtain ⟨A₀, hA₀⟩ : ∃ x : ℝ, x = CpS * Real.log p.N ^ CpS * G := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by
    rw [hA₀]; exact mul_nonneg (mul_nonneg hCpS0 (Real.rpow_nonneg hlog0.le _)) hG0
  obtain ⟨aθ, haθ⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun i t' ↦
      A₀ * (L' * p.N ^ (2 * p.β)) ^ i * |envScale p R p.M t'| * p.N ^ (-(3 * p.β / 2)) := ⟨_, rfl⟩
  have haθ0 : ∀ i t', 0 ≤ aθ i t' := fun i t' ↦ by rw [haθ]; positivity
  have hCpb : ∀ i ≤ j', ∀ mm ≤ m0β, Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * B.sigma κ ≤ A₀ := by
    intro i hi mm hmm
    have h1 : Cp (i + mm) ≤ CpS := hCpn (i + mm) (by omega)
    rw [hA₀]
    exact mul_le_mul (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
        (Real.rpow_nonneg hlog0.le _) hCpS0) hσG hσ0
      (mul_nonneg hCpS0 (Real.rpow_nonneg hlog0.le _))
  have hrows : ∀ i ≤ jr + 1, ∀ mm ≤ m0β, ∀ t' ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ (Ftilde Pr p R Nprev p.M).th.L →
        Analysis.cnorm mm (fun x ↦ iteratedDerivWithin i (fun s ↦
          (Ftilde Pr p R Nprev p.M).th.g l q s x) (Icc B.tIn B.τ) t') ≤
          ENNReal.ofReal (aθ i t' * (p.N ^ (2 * p.β)) ^ mm)) ∧
      (l ≤ (Ftilde Pr p R Nprev p.M).om.L →
        Analysis.cnorm mm (fun x ↦ iteratedDerivWithin i (fun s ↦
          (Ftilde Pr p R Nprev p.M).om.g l q s x) (Icc B.tIn B.τ) t') ≤
          ENNReal.ofReal ((B.nu κ p.N * LF * aθ i t') * (p.N ^ (2 * p.β)) ^ mm)) := by
    intro i hi mm hmm t' ht' l q
    have hi' : i ≤ j' := by omega
    obtain ⟨hθs, hωs⟩ := hsrc mm t' ht' i hi' l q
    have hcore : Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * L' ^ i * B.sigma κ *
        envScale p R p.M t' *
        Layer.lamPow p (mm + i) * p.N ^ (-(3 * p.β / 2)) ≤ aθ i t' * (p.N ^ (2 * p.β)) ^ mm := by
      have e : Layer.lamPow p (mm + i) = (p.N ^ (2 * p.β)) ^ i * (p.N ^ (2 * p.β)) ^ mm := by
        unfold Layer.lamPow; rw [← pow_add, ← Real.rpow_mul_natCast hNpos.le]; push_cast; ring_nf
      rw [e]; simp only [haθ]
      have hes := hes0 t' ht'
      rw [abs_of_nonneg hes]
      calc Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * L' ^ i * B.sigma κ * envScale p R p.M t' *
            ((p.N ^ (2 * p.β)) ^ i * (p.N ^ (2 * p.β)) ^ mm) * p.N ^ (-(3 * p.β / 2))
          = (Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * B.sigma κ) *
              ((L' * p.N ^ (2 * p.β)) ^ i * envScale p R p.M t' * p.N ^ (-(3 * p.β / 2)) *
                (p.N ^ (2 * p.β)) ^ mm) := by
            ring
        _ ≤ A₀ * ((L' * p.N ^ (2 * p.β)) ^ i * envScale p R p.M t' * p.N ^ (-(3 * p.β / 2)) *
            (p.N ^ (2 * p.β)) ^ mm) :=
            mul_le_mul_of_nonneg_right (hCpb i hi' mm hmm) (by positivity)
        _ = _ := by ring
    refine ⟨fun _ ↦ hθs.trans (ENNReal.ofReal_le_ofReal hcore), fun hl ↦
        hωs.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hlL : (l : ℝ) ≤ LF := le_trans (by exact_mod_cast hl) hLomR
    calc B.nu κ p.N * l * (Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * L' ^ i * B.sigma κ *
        envScale p R p.M t' *
          Layer.lamPow p (mm + i) * p.N ^ (-(3 * p.β / 2)))
        ≤ B.nu κ p.N * LF * (aθ i t' * (p.N ^ (2 * p.β)) ^ mm) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlL hnu0) hcore _ (by positivity)
          have h1 := hes0 t' ht'; have h2 := hCp0 (i + mm); have h3 :=
            Real.rpow_nonneg hlog0.le (Cp (i + mm))
          unfold Layer.lamPow; positivity
      _ = _ := by ring
  have hN2bN : p.N ^ (2 * p.β) ≤ p.N := by
    calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1
          (by rw [hp]; linarith)
      _ = p.N := Real.rpow_one _
  have haω0 : ∀ i t', 0 ≤ B.nu κ p.N * LF * aθ i t' :=
    fun i t' ↦ mul_nonneg (mul_nonneg hnu0 (by linarith)) (haθ0 i t')
  rw [show p.m0 - j' = m from hmdef.symm]
  obtain ⟨S, hSdef⟩ : ∃ x : ℝ, x = ASH * Λb * G ^ 3 := ⟨_, rfl⟩
  have hG3 : 1 ≤ G ^ 3 := one_le_pow₀ hG1
  have hS1 : 1 ≤ S := by
    rw [hSdef]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hASH1 hΛb1) hG3
  have hS0 : 0 ≤ S := by linarith
  have hSa : (LF + 1) * (G ^ 2 + 1) ≤ S := by
    rw [hSdef, hASH]
    have : G ^ 2 + 1 ≤ 2 * G ^ 3 := by
      have := pow_le_pow_right₀ hG1 (show 2 ≤ 3 by norm_num); linarith only [this, hG3]
    calc (LF + 1) * (G ^ 2 + 1) ≤ (LF + 1) * (2 * G ^ 3) := mul_le_mul_of_nonneg_left this hLF10
      _ = (2 * (LF + 1)) * 1 * G ^ 3 := by ring
      _ ≤ (16 * (LF + 1)) * Λb * G ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith only [hLF1]) hΛb1 zero_le_one (by linarith only [hLF1]))
            (by positivity)
  have hSb : 2 * (LF + 1) * p.gammaStar * (G ^ 2 + 1) ≤ S := by
    rw [hSdef, hASH]
    have : p.gammaStar * (G ^ 2 + 1) ≤ 2 * G ^ 3 := by
      have h1 : p.gammaStar * (G ^ 2 + 1) ≤ G * (G ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right hγG (by positivity)
      have h2 : G ≤ G ^ 3 :=
        le_trans (le_of_eq (pow_one G).symm) (pow_le_pow_right₀ hG1 (by norm_num))
      have h3 : G * (G ^ 2 + 1) = G ^ 3 + G := by ring
      linarith only [h1, h2, h3]
    calc 2 * (LF + 1) * p.gammaStar * (G ^ 2 + 1) =
          2 * (LF + 1) * (p.gammaStar * (G ^ 2 + 1)) := by ring
      _ ≤ 2 * (LF + 1) * (2 * G ^ 3) := mul_le_mul_of_nonneg_left this (by linarith only [hLF1])
      _ = (4 * (LF + 1)) * 1 * G ^ 3 := by ring
      _ ≤ (16 * (LF + 1)) * Λb * G ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith only [hLF1]) hΛb1 zero_le_one (by linarith only [hLF1]))
            (by positivity)
  have hSc : L' ≤ S * L := by
    rw [hL', hbbar, hSdef, hASH]
    have h1 : Λb * L * B.sigma κ ≤ Λb * L * G := mul_le_mul_of_nonneg_left hσG (by positivity)
    have h2 : L + Λb * L * G ≤ (2 * Λb * G) * L := by
      have : L ≤ Λb * G * L := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ (Λb * G) * L :=
            mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hΛb1 hG1) hL0
      linarith only [this]
    have hG13 : G ≤ G ^ 3 :=
      le_trans (le_of_eq (pow_one G).symm) (pow_le_pow_right₀ hG1 (by norm_num))
    have h16 : (2 : ℝ) ≤ 16 * (LF + 1) := by linarith only [hLF1]
    have h3' : 2 * Λb * G ≤ 16 * (LF + 1) * Λb * G ^ 3 := by
      calc 2 * Λb * G = 2 * (Λb * G) := by ring
        _ ≤ (16 * (LF + 1)) * (Λb * G ^ 3) :=
          mul_le_mul h16 (mul_le_mul_of_nonneg_left hG13 hΛb0) (by positivity) (by positivity)
        _ = _ := by ring
    have h3 : (2 * Λb * G) * L ≤ 16 * (LF + 1) * Λb * G ^ 3 * L :=
      mul_le_mul_of_nonneg_right h3' hL0
    linarith only [h1, h2, h3]
  have hA16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    have hθp : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    have hA2 := (hA t ht).2
    linarith [hA2, hθp]
  have hesb : |envScale p R p.M t| ≤ 64 * p.N ^ (-1 + p.β) * p.N ^ (-(p.β * ((p.M : ℝ) - 1))) := by
    rw [abs_of_nonneg (hes0 t ht)]
    unfold envScale
    have h := hA16
    unfold Layer.LayerParams.thetaPark at h
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hNpos.le _)
  have hexpo' : (p.m0 : ℝ) + 1 + p.β - p.β * ((p.M : ℝ) - 1) - 3 * p.β / 2 ≤ -2 := by
    rw [hm0, hM, hp]; exact hexpo
  have hSpow : ∀ e : ℕ, S ^ e = (ASH * Cb m0β) ^ e * Real.log p.N ^ ((Cb m0β + 3 * Cg) * e) := by
    intro e
    have e1 : S = (ASH * Cb m0β) * Real.log p.N ^ (Cb m0β + 3 * Cg) := by
      rw [hSdef, hΛb, hGdef]; unfold Layer.LayerParams.gauge
      rw [Real.rpow_add hlog0, show (3 : ℝ) * Cg = Cg * (3 : ℕ) by push_cast; ring,
          Real.rpow_mul_natCast hlog0.le]
      ring
    rw [e1, mul_pow, ← Real.rpow_mul_natCast hlog0.le]
  have hSe : S ^ (m + 2 * j') ≤ S ^ eH := pow_le_pow_right₀ hS1 (by omega)
  have hCrj : Cr (j' + m) ≤ CrM := by rw [hCrM]; exact hCrm _ _ (by omega)
  have hjR : (j' : ℝ) ≤ m0β := by exact_mod_cast hjtop
  have hj1 : (j' : ℝ) + 1 ≤ (m0β : ℝ) + 1 := by linarith only [hjR]
  have hthL1 : (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) ≤ LF + 1 := add_le_add hLthR le_rfl
  have hthL10 : 0 ≤ ((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1 :=
    add_nonneg (Nat.cast_nonneg _) zero_le_one
  have homL1' : (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) ≤ LF + 1 := add_le_add hLomR le_rfl
  have h2CrM0 : 0 ≤ 64 * CrM := by positivity
  have hj10 : 0 ≤ (j' : ℝ) + 1 := by positivity
  have hG21' : 0 ≤ G ^ 2 + 1 := by positivity
  have hbase : 0 ≤ L ^ j' * p.N ^ (-(3 : ℝ)) := by positivity
  have hcθ : 64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ * ((j' : ℝ) + 1) *
      S ^ (m + 2 * j') ≤
        (64 * CrM * (LF + 1) * CpS * ((m0β : ℝ) + 1)) * (ASH * Cb m0β) ^ eH * Real.log p.N ^
          (CpS + Cg + (Cb m0β + 3 * Cg) * eH) := by
      have hGe : G = Real.log p.N ^ Cg := by rw [hGdef]; rfl
      have h1 : 64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ *
          ((j' : ℝ) + 1) ≤
          64 * CrM * (LF + 1) * A₀ * ((m0β : ℝ) + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hCrj (by norm_num)) hthL1 hthL10 h2CrM0) hA₀0)
          hj1 hj10 (mul_nonneg (mul_nonneg h2CrM0 hLF10) hA₀0)
      have h2 : 0 ≤ 64 * CrM * (LF + 1) * A₀ * ((m0β : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg h2CrM0 hLF10) hA₀0) (by positivity)
      calc _ ≤ (64 * CrM * (LF + 1) * A₀ * ((m0β : ℝ) + 1)) * S ^ eH := mul_le_mul h1 hSe
            (pow_nonneg hS0 _) h2
        _ = _ := by rw [hSpow eH, hA₀, hGe, Real.rpow_add hlog0, Real.rpow_add hlog0]; ring
  have hAθ : 64 * CrM * (LF + 1) * CpS * ((m0β : ℝ) + 1) * (ASH * Cb m0β) ^ eH * Real.log p.N ^
      (CpS + Cg + (Cb m0β + 3 * Cg) * eH) ≤
      p.N ^ (11 / 4 : ℝ) / 4 := by
    have := hN6'; rw [hATh] at this; linarith only [this]
  have eθ : p.N ^ (11 / 4 : ℝ) / 4 * (L ^ j' * p.N ^ (-(3 : ℝ))) =
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    rw [show -(1 / 4 : ℝ) = 11 / 4 + -(3 : ℝ) by norm_num, Real.rpow_add hNpos]; ring
  have hθtail : 64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ *
      ((j' : ℝ) + 1) * S ^ (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ)) ≤
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    calc 64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ * ((j' : ℝ) + 1) * S ^
          (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ))
        = (64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ *
          ((j' : ℝ) + 1) * S ^ (m + 2 * j')) * (L ^ j' * p.N ^ (-(3 : ℝ))) := by ring
      _ ≤ (p.N ^ (11 / 4 : ℝ) / 4) * (L ^ j' * p.N ^ (-(3 : ℝ))) :=
        mul_le_mul_of_nonneg_right (hcθ.trans hAθ) hbase
      _ = _ := eθ
  obtain ⟨Xω, hXω⟩ : ∃ x : ℝ, x = Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
      (p.N * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
      ∑ a ∈ Finset.range (j' + 1),
        (p.N ^ (1 - 2 * p.β) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) * p.gammaStar *
          (G ^ 2 + 1) * (L + K.P ^ 2)) ^ a *
        (B.nu κ p.N * LF * A₀ * (L' * p.N ^ (2 * p.β)) ^ (j' - a) * |envScale p R p.M t| *
          p.N ^ (-(3 * p.β / 2))) := ⟨_, rfl⟩
  have homL0 : 0 ≤ ((Ftilde Pr p R Nprev p.M).om.L : ℝ) := Nat.cast_nonneg _
  have homL1 : 0 ≤ ((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1 := add_nonneg homL0 zero_le_one
  have hG21 : 0 ≤ G ^ 2 + 1 := by positivity
  have hLP2 : 0 ≤ L + K.P ^ 2 := by positivity
  have hN12 : 0 ≤ p.N ^ (1 - 2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hN2b0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hN3b0 : 0 ≤ p.N ^ (-(3 * p.β / 2)) := Real.rpow_nonneg hNpos.le _
  have hCrjm0 : 0 ≤ Cr (j' + m) := le_trans zero_le_one (hCr1 _)
  have hXω0 : 0 ≤ Xω := by
    rw [hXω]
    refine mul_nonneg (mul_nonneg (mul_nonneg hCrjm0 homL1)
        (pow_nonneg (mul_nonneg (mul_nonneg hNpos.le homL1) hG21) m)) ?_
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg ?_ a) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN12 homL1) hγ0.le) hG21) hLP2
    · exact mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hnu0 hLF0) hA₀0)
            (pow_nonneg (mul_nonneg hL'0 hN2b0) _))
        (abs_nonneg _)) hN3b0
  have hPTR := hphf p hp hN₅ R K Nprev hS hA j' L hBj (G ^ 2) hMX hL1
  have hXs : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := hPTR.1
  obtain ⟨-, hrOs⟩ := Layer.time_rates_force_ends_aux_real_smooth R.X p.N
      (Ftilde Pr p R Nprev p.M) hXs hFs
  have hFsm : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab _ hrOs j' t ht
  have hFz : ∀ x : R2, p.gammaStar * p.ell < ‖x‖ →
      iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x)
        (Icc B.tIn B.τ) t = 0 := by
    intro x hx
    have hxs : ∀ s ∈ Icc B.tIn B.τ,
        Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x = 0 := by
      intro s hs
      unfold Layer.Pres2.realOm
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hx' : x ∉ tsupport ((Ftilde Pr p R Nprev p.M).om.g l q s) := fun h ↦ by
        have := (hFsupp l q s hs).2 h
        rw [Metric.mem_ball, dist_zero_right] at this; linarith
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
    rw [iteratedDerivWithin_congr (f := fun s ↦
        Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (g := fun _ ↦ (0 : ℝ)) hxs ht,
      iteratedDerivWithin_const]
    split_ifs <;> rfl
  have hγℓR : p.gammaStar * p.ell ≤ g.R₀ := by
    have h1 : g.R₀⁻¹ * Real.log p.N ^ Cg ≤ p.N ^ (2 * β) := hN8'
    have hR0 := g.R₀_pos
    have h2 : G ≤ g.R₀ * p.N ^ (2 * p.β) := by
      rw [hGdef]; unfold Layer.LayerParams.gauge; rw [hp]
      have := mul_le_mul_of_nonneg_left h1 hR0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul] at this
    calc p.gammaStar * p.ell ≤ G * p.ell := mul_le_mul_of_nonneg_right hγG hell.le
      _ ≤ (g.R₀ * p.N ^ (2 * p.β)) * p.ell := mul_le_mul_of_nonneg_right h2 hell.le
      _ = g.R₀ := by rw [hellN, mul_assoc, ← Real.rpow_add hNpos]; simp
  have hCkm : Ck m ≤ CkS := hCkle m hmle
  have h8G0 : (0 : ℝ) ≤ CkS := hCkS0
  have hnuA : B.nu κ p.N * LF * A₀ ≤ p.N * G * LF * A₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnuG hLF0) hA₀0
  have hcω : CkS * (64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
      (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1)) * S ^ (m + 2 * j') ≤
        (CkS * (64 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
          Real.log p.N ^ (CpS + Cg + Cg + (Cb m0β + 3 * Cg) * eH) * p.N := by
      have hνA0 : 0 ≤ B.nu κ p.N * LF * A₀ := mul_nonneg (mul_nonneg hnu0 hLF0) hA₀0
      have hNGA0 : 0 ≤ p.N * G * LF * A₀ :=
        mul_nonneg (mul_nonneg (mul_nonneg hNpos.le hG0) hLF0) hA₀0
      have i1 : 64 * Cr (j' + m) ≤ 64 * CrM := by linarith only [hCrj]
      have i2 : 64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) ≤
          64 * CrM * (LF + 1) :=
        mul_le_mul i1 homL1' homL1 h2CrM0
      have i3 : 64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
          (B.nu κ p.N * LF * A₀) ≤
          64 * CrM * (LF + 1) * (p.N * G * LF * A₀) :=
            mul_le_mul i2 hnuA hνA0 (mul_nonneg h2CrM0 hLF10)
      have i4 : 64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
          (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1) ≤
          64 * CrM * (LF + 1) * (p.N * G * LF * A₀) * ((m0β : ℝ) + 1) :=
        mul_le_mul i3 hj1 hj10 (mul_nonneg (mul_nonneg h2CrM0 hLF10) hNGA0)
      have h1 := mul_le_mul_of_nonneg_left i4 h8G0
      have hm01 : (0 : ℝ) ≤ (m0β : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m0β]
      have h2 : 0 ≤ CkS * (64 * CrM * (LF + 1) * (p.N * G * LF * A₀) * ((m0β : ℝ) + 1)) :=
        mul_nonneg h8G0 (mul_nonneg (mul_nonneg (mul_nonneg h2CrM0 hLF10) hNGA0) hm01)
      have hGG : G * G = Real.log p.N ^ Cg * Real.log p.N ^ Cg := by
        rw [hGdef]; unfold Layer.LayerParams.gauge; rfl
      calc _ ≤ (CkS * (64 * CrM * (LF + 1) * (p.N * G * LF * A₀) * ((m0β : ℝ) + 1))) * S ^
            eH := mul_le_mul h1 hSe (pow_nonneg hS0 _) h2
        _ = (CkS * (64 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
            (Real.log p.N ^ CpS * (G * G) * Real.log p.N ^ ((Cb m0β + 3 * Cg) * eH)) * p.N := by
              rw [hSpow eH, hA₀]; ring
        _ = _ := by rw [hGG, Real.rpow_add hlog0, Real.rpow_add hlog0, Real.rpow_add hlog0]; ring
  have hAω : (CkS * (64 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
      Real.log p.N ^ (CpS + Cg + Cg + (Cb m0β + 3 * Cg) * eH) ≤ p.N ^ (7 / 4 : ℝ) / 4 := by
    have := hN7'; rw [hAOm] at this; linarith only [this]
  have eω : p.N ^ (7 / 4 : ℝ) / 4 * p.N * (L ^ j' * p.N ^ (-(3 : ℝ))) =
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    rw [show -(1 / 4 : ℝ) = 7 / 4 + 1 + -(3 : ℝ) by norm_num, Real.rpow_add hNpos,
        Real.rpow_add hNpos, Real.rpow_one]; ring
  have hωtail : CkS * (64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
      (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1) *
          S ^ (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ))) ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    calc CkS * (64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
        (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1) *
          S ^ (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ)))
        = (CkS * (64 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
          (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1)) * S ^ (m + 2 * j')) *
            (L ^ j' * p.N ^ (-(3 : ℝ))) := by ring
      _ ≤ ((CkS * (64 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
            Real.log p.N ^ (CpS + Cg + Cg + (Cb m0β + 3 * Cg) * eH) * p.N) * (L ^ j' * p.N ^
              (-(3 : ℝ))) := mul_le_mul_of_nonneg_right hcω hbase
      _ ≤ (p.N ^ (7 / 4 : ℝ) / 4 * p.N) * (L ^ j' * p.N ^ (-(3 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hbase; exact mul_le_mul_of_nonneg_right hAω hNpos.le
      _ = _ := by rw [eω]
  have hq : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by positivity
  have hhalf : ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4) +
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4) =
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
        rw [← ENNReal.ofReal_add hq hq]; ring_nf
  have hθ1 := time_rates_force_ends_ring_s_pot_0_aux_arithH p.N L S p.β (|envScale p R p.M t|)
      A₀ (Cr (j' + m))
    ((Ftilde Pr p R Nprev p.M).th.L : ℝ) (G ^ 2) p.gammaStar K.P j' m p.m0 p.M hN1 hL1 hS1
      (by rw [hp]; exact hβ0.le)
    (by rw [hp]; exact hβ80) (abs_nonneg _) hA₀0 (le_trans zero_le_one (hCr1 _)) (Nat.cast_nonneg _)
      (by positivity) hγ0.le hjm
    ((mul_le_mul_of_nonneg_right hthL1 hG21').trans hSa)
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthL1 (by norm_num)) hγ0.le)
      hG21').trans hSb) hBTD.planar.P2_le L' hL'L hSc hexpo' hesb
  have hω1 := time_rates_force_ends_ring_s_pot_0_aux_arithH p.N L S p.β (|envScale p R p.M t|)
      (B.nu κ p.N * LF * A₀) (Cr (j' + m))
    ((Ftilde Pr p R Nprev p.M).om.L : ℝ) (G ^ 2) p.gammaStar K.P j' m p.m0 p.M hN1 hL1 hS1
      (by rw [hp]; exact hβ0.le)
    (by rw [hp]; exact hβ80) (abs_nonneg _) (mul_nonneg (mul_nonneg hnu0 hLF0) hA₀0)
      (le_trans zero_le_one (hCr1 _)) (Nat.cast_nonneg _) (by positivity) hγ0.le hjm
    ((mul_le_mul_of_nonneg_right homL1' hG21').trans hSa)
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left homL1' (by norm_num)) hγ0.le)
      hG21').trans hSb) hBTD.planar.P2_le L' hL'L hSc hexpo' hesb
  have hω2 := mul_le_mul_of_nonneg_left hω1 h8G0
  have hRP := hreal p hp hN₂ R K Nprev hS hA jr L hBjr (G ^ 2) hMX (Ftilde Pr p R Nprev p.M) m0β
      (p.N ^ (2 * p.β)) aθ
    (fun i t' ↦ B.nu κ p.N * LF * aθ i t') hN2b hN2bN haθ0 haω0 hFs hrows hFsupp j'
      (by omega) m hmle t ht
  obtain ⟨hθb, hωb⟩ := hRP
  have hθfin : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4) := by
    refine hθb.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [haθ]
    exact hθ1.trans hθtail
  have hωb' : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal Xω := by
    refine hωb.trans (le_of_eq ?_)
    rw [hXω]; simp only [haθ]
    congr 1; congr 1
    exact Finset.sum_congr rfl (fun a _ ↦ by ring)
  have hωfin : velCnormRing g (B.xc t) m
      (velFormRing Kop (B.xc t) (fun x ↦
        iteratedDerivWithin j' (fun s ↦
          Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4) := by
    have hvel := hCk m (B.xc t) (hwf.node_ok t ht) _ (p.gammaStar * p.ell) Xω hFsm
        hFz hγℓR hXω0 hωb'
    refine hvel.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Ck m * Xω ≤ CkS * Xω := mul_le_mul_of_nonneg_right hCkm hXω0
    refine h1.trans ?_
    rw [hXω]
    exact hω2.trans hωtail
  exact (add_le_add hθfin hωfin).trans (le_of_eq hhalf)

end Layer
end Ring
end EulerBlowup
