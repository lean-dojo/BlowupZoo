/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.Fields.Packets

public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Ends.Insertion

/-!
# Time rates of the end terms of the layer force

The layer force begins with the insertion force, which switches the seed on along its ramp, and
ends with the real packet of the force that the last piece leaves behind. The time rows of the
insertion force (`time_rates_force_ends_aux_itemA`) and of the last error
(`time_rates_force_ends_aux_itemH`) bound the time derivatives of both in the `C^k` norms of the
layer (`time_rates_force_ends`). The packet, ramp and seed rows and the form of the insertion force
are in `BoussinesqBlowup.Layer.TimeRates.Force.Ends.Insertion`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of the insertion force. Above a threshold, under the hypotheses of Lemma 4.8 and
background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀` and every time
of the stage, the `j'`-th time derivative of the good force of piece 0 has `C^(m₀ - j')` norm at
most `L^j' N^(-1/4) / 2`, and the velocity norm of its vorticity part is at most
`L^j' N^(-1/4) / 2`. -/
private theorem time_rates_force_ends_aux_itemA (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) ∧
        velCnorm (p.m0 - j')
            (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
              FgoodOm Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  by_cases hPT : PotentialTheoryR2
  swap
  · exact ⟨0, fun p _ _ κ B R K Nprev _ _ _ _ hP ↦ absurd hP hPT⟩
  have hMβ1 : 1 ≤ Mβ := by cas
  obtain ⟨itop, hitop⟩ : ∃ itop : ℕ, itop = m0β + 2 * Mβ + 2 := ⟨_, rfl⟩
  choose Cpl hCpl0 hCpl using fun jm ↦ phaseLeibniz_rows jm itop
  choose C45 hC45 e45 h45 using exists_cnorm_mul_sin_cos_phase_le
  choose Cv hCv ev hvel using fun m ↦ exists_velCnorm_biotSavart_packet_le m Mβ
  obtain ⟨c₁, hc₁, Cp, _, N₁, hsol⟩ := timeRows_solOp Pr β Cg
  obtain ⟨c₂, hc₂, N₂, hphf⟩ := timeRows_phaseFactors β Cg
  obtain ⟨Cb, hCb1, hCbm, N₃, hamp⟩ := timeRows_ampGen β Cg
  obtain ⟨N₄, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Wb, hWb0, hramp⟩ := time_rates_force_ends_aux_ramp Pr itop
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = Analysis.cn (itop + m0β) Pr.f := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; exact Analysis.cn_nonneg _ _
  obtain ⟨CplM, hCplM⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), Cpl i := ⟨_, rfl⟩
  obtain ⟨C45M, hC45M⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), C45 i := ⟨_, rfl⟩
  obtain ⟨e45M, he45M⟩ : ∃ x : ℕ, x = ∑ i ∈ Finset.range (m0β + 1), e45 i := ⟨_, rfl⟩
  obtain ⟨CvM, hCvM⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), Cv i := ⟨_, rfl⟩
  obtain ⟨evM, hevM⟩ : ∃ x : ℕ, x = ∑ i ∈ Finset.range (m0β + 1), ev i := ⟨_, rfl⟩
  have hCplM0 : 0 ≤ CplM := by rw [hCplM]; exact Finset.sum_nonneg fun i _ ↦ hCpl0 i
  have hC45M0 : 0 ≤ C45M := by rw [hC45M]; exact Finset.sum_nonneg fun i _ ↦ hC45 i
  have hCvM0 : 0 ≤ CvM := by rw [hCvM]; exact Finset.sum_nonneg fun i _ ↦ hCv i
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℝ, x = rowG c₁ (m0β + itop) := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ x : ℝ, x = rowG c₂ (m0β + 1) := ⟨_, rfl⟩
  have hR₁1 : 1 ≤ R₁ := by rw [hR₁]; exact one_le_pow₀ hc₁
  have hR₂1 : 1 ≤ R₂ := by rw [hR₂]; exact one_le_pow₀ hc₂
  obtain ⟨KU, hKU⟩ : ∃ x : ℝ, x = Wb * R₁ * Cf * Real.exp 3 := ⟨_, rfl⟩
  have hKU0 : 0 ≤ KU := by rw [hKU]; have := Real.exp_pos 3; positivity
  obtain ⟨AS, hAS⟩ : ∃ x : ℝ, x = 64 * c₂ * (10 + 2 * R₂) := ⟨_, rfl⟩
  obtain ⟨eTh, heTh⟩ : ∃ x : ℕ, x = e45M + 2 * m0β + 1 := ⟨_, rfl⟩
  obtain ⟨eOm, heOm⟩ : ∃ x : ℕ, x = evM + 2 * m0β + Mβ + 2 := ⟨_, rfl⟩
  obtain ⟨ATh, hATh⟩ : ∃ x : ℝ, x = 2 * C45M * CplM * ((m0β : ℝ) + 1) * KU := ⟨_, rfl⟩
  obtain ⟨AOm, hAOm⟩ : ∃ x : ℝ, x = 2 * CvM * CplM * (1 + 2 ^ m0β) * KU := ⟨_, rfl⟩
  obtain ⟨N₅, hN₅⟩ := polylog_absorb (2 * ATh * (AS * Cb m0β) ^ eTh) ((Cb m0β + 4 * Cg) * eTh)
      (3 / 4) (by norm_num)
  obtain ⟨N₆, hN₆⟩ := polylog_absorb (2 * AOm * (AS * Cb m0β) ^ eOm) ((Cb m0β + 4 * Cg) * eOm)
      (3 / 4) (by norm_num)
  obtain ⟨N₇, hN₇⟩ := polylog_absorb 2 Cg (1 - 2 * β) (by linarith)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) N₇), ?_⟩
  intro p hp hN κ B R K Nprev hG hS _ hA hP hramp3 _ j L hBTD hNL j' hj' hjm0 t ht
  have hN₁ : N₁ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN₄ : N₄ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN5' :=
    hN₅ p.N
        (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN)
  have hN6' :=
    hN₆ p.N
        (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN)
  have hN7' := hN₇ p.N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 < Real.log p.N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjtop : j' ≤ m0β := hm0 ▸ hjm0
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = p.gauge Cg := ⟨_, rfl⟩
  have hPG : K.P ≤ G := by rw [hGdef]; exact hG.P
  have hG1 : 1 ≤ G := le_trans K.P_one hPG
  have hG0 : 0 ≤ G := by linarith
  have hγs : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  have hγG : p.gammaStar ≤ G := by rw [hGdef]; exact hG.gammaStar
  have hγ0 : 0 < p.gammaStar := by linarith
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have hNpG : Nprev ≤ G := by rw [hGdef]; exact hG.Nprev.2
  have hκG : κ ≤ G := by rw [hGdef]; exact hG.kappa.2.1
  have hAfG : B.Aflat ≤ G := by rw [hGdef]; exact hG.Aflat.2
  have hCXG : K.CX ≤ G := by rw [hGdef]; exact hG.CX
  have hκ0 : 0 < κ := hG.kappa.1
  have hAf1 : 1 ≤ B.Aflat := hG.Aflat.1
  have hσG : B.sigma κ ≤ G := by
    unfold Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤
          Real.sqrt (G * G) := Real.sqrt_le_sqrt (mul_le_mul hκG hAfG (by linarith) hG0)
      _ = G := Real.sqrt_mul_self hG0
  have hσ0 : 0 ≤ B.sigma κ := by unfold Background.sigma; exact Real.sqrt_nonneg _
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
  have hnu0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hell : 0 < p.ell := p.ell_pos
  have hellN : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hellinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by rw [hellN, Real.rpow_neg hNpos.le, inv_inv]
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hell1 : p.ell ≤ 1 := by rw [← inv_inv p.ell, hellinv]; exact inv_le_one_of_one_le₀ hN2b
  have hθS : p.thetaSeed = p.N ^ (-(1 : ℝ) - p.m0) := rfl
  have hθ0 : 0 ≤ p.thetaSeed := by rw [hθS]; exact Real.rpow_nonneg hNpos.le _
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hL1 : 1 ≤ L := K.P_one.trans hBTD.P_le
  have hL0 : 0 ≤ L := by linarith
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  have hB' : BgTimeData κ p B K j' L := bgTimeData_mono hBTD hj'
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = p.m0 - j' := ⟨_, rfl⟩
  have hjm : j' + m = p.m0 := by omega
  have hmle : m ≤ m0β := by omega
  have him : m + 2 * Mβ + 2 ≤ itop := by omega
  obtain ⟨Λb, hΛb⟩ : ∃ x : ℝ, x = Cb m0β * Real.log p.N ^ Cb m0β := ⟨_, rfl⟩
  have hΛb1 : 1 ≤ Λb := by
    rw [hΛb]; exact one_le_mul_of_one_le_of_one_le (hCb1 _)
        (Real.one_le_rpow hlog1 (le_trans zero_le_one (hCb1 _)))
  obtain ⟨S, hSdef⟩ : ∃ x : ℝ, x = AS * Λb * G ^ 4 := ⟨_, rfl⟩
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ G ^ 2 := fun s hs ↦ by
    rw [hGdef]; exact Xt_le_gauge p R K hS hG s hs
  obtain ⟨-, hBa⟩ := hamp p hp hN₃ R K Nprev hG hS hA j' L hB'
  obtain ⟨bbar, hbbar⟩ : ∃ x : ℝ, x = Λb * L := ⟨_, rfl⟩
  have hbbarb : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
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
  have hMΦ : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ p.gammaStar :=
    fun s hs t' ht' ↦ hS.deform s hs t' ht'
  obtain ⟨h, hh0, hhm, hhs, hhb, hhsz, hL1s, hL2s⟩ :=
    time_rates_force_ends_aux_seed Pr p κ B hN1 B.tIn
  have hsolH := (hsol p hp hN₁ R K Nprev hG hS hA j' L hB' hNL bbar p.gammaStar hbbarb hMΦ).1
      (seedMode Pr p) B.tIn p.ell h htIn hab
    hell.le hh0 hhm hhs hhb
  obtain ⟨⟨hGθs, hGθr⟩, ⟨hGωs, hGωr⟩⟩ := hsolH
  obtain ⟨Gθ, hGθ⟩ : ∃ G' : ℝ → R2 → ℝ, G' = (solOp R p.N B.tIn (seedMode Pr p)).th.g 1 0 :=
    ⟨_, rfl⟩
  obtain ⟨Gω, hGω⟩ : ∃ G' : ℝ → R2 → ℝ, G' = (solOp R p.N B.tIn (seedMode Pr p)).om.g 1 0 :=
    ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ x : ℝ, x = L + bbar * B.sigma κ := ⟨_, rfl⟩
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  obtain ⟨νe, hνe⟩ : ∃ x : ℝ, x = 2 * p.gammaStar * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  obtain ⟨Θe, hΘe⟩ : ∃ x : ℝ, x = L' * p.gammaStar ^ 2 * (1 + p.ell) * (2 * p.N ^ (2 * p.β)) :=
    ⟨_, rfl⟩
  have hνe1 : 1 ≤ νe := by rw [hνe]; exact one_le_mul_of_one_le_of_one_le (by linarith) hN2b
  obtain ⟨K₀, hK₀⟩ : ∃ x : ℝ, x = R₁ * p.thetaSeed * Cf := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hrowG : ∀ j'' ≤ j', ∀ k ≤ itop, rowG c₁ (j'' + k) ≤ R₁ := by
    intro j'' hj'' k hk; rw [hR₁]; unfold rowG
    exact pow_le_pow_right₀ hc₁ (Nat.pow_le_pow_left (by omega) 2)
  have hAbd : ∀ j'' ≤ j', ∀ k ≤ itop, ∀ t ∈ Icc B.tIn B.τ,
      rowG c₁ (j'' + k) * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') * (1 + p.ell) ^
        j'' * ‖R.Rhat t B.tIn‖ * h (k + j'') ≤
        K₀ * ‖R.Rhat t B.tIn‖ * νe ^ k * Θe ^ j'' := by
    intro j'' hj'' k hk t' _
    have h1 := hrowG j'' hj'' k hk
    have h2 := hhsz (itop + m0β) (k + j'') (by omega)
    rw [← hCf] at h2
    have e : K₀ * ‖R.Rhat t' B.tIn‖ * νe ^ k * Θe ^ j'' =
        R₁ * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') * (1 + p.ell) ^ j'' *
          ‖R.Rhat t' B.tIn‖ *
          (p.thetaSeed * Cf * (2 * p.N ^ (2 * p.β)) ^ (k + j'')) := by
      rw [hK₀, hνe, hΘe, hL', pow_add p.gammaStar k (2 * j''), pow_mul,
          pow_add (2 * p.N ^ (2 * p.β)) k j'']
      simp only [mul_pow]
      ring
    rw [e]
    have hrest : 0 ≤ (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') * (1 + p.ell) ^
        j'' * ‖R.Rhat t' B.tIn‖ := by positivity
    calc rowG c₁ (j'' + k) * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') *
          (1 + p.ell) ^ j'' * ‖R.Rhat t' B.tIn‖ * h (k + j'')
        = rowG c₁ (j'' + k) * ((L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') *
          (1 + p.ell) ^ j'' * ‖R.Rhat t' B.tIn‖) * h (k + j'') := by ring
      _ ≤ R₁ * ((L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') * (1 + p.ell) ^
          j'' * ‖R.Rhat t' B.tIn‖) *
          (p.thetaSeed * Cf * (2 * p.N ^ (2 * p.β)) ^ (k + j'')) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hrest) h2 (hh0 _) (by positivity)
      _ = _ := by ring
  have hGθb : ∀ j'' ≤ j', ∀ k ≤ itop, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j'' (fun s ↦ Gθ s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K₀ * ‖R.Rhat t B.tIn‖ * νe ^ k * Θe ^ j'') := fun j'' hj'' k hk t' ht' ↦ by
    rw [hGθ]; exact (hGθr j'' (by omega) k t' ht' 1 0).trans
        (ENNReal.ofReal_le_ofReal (hAbd j'' hj'' k hk t' ht'))
  have hGωb : ∀ j'' ≤ j', ∀ k ≤ itop, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j'' (fun s ↦ Gω s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal ((B.nu κ p.N * K₀) * ‖R.Rhat t B.tIn‖ * νe ^ k * Θe ^ j'') := by
    intro j'' hj'' k hk t' ht'
    rw [hGω]
    refine (hGωr j'' (by omega) k t' ht' 1 0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hL1s, hL2s]
    simp only [max_eq_left (Nat.zero_le 1), Nat.cast_one, mul_one]
    calc B.nu κ p.N * (rowG c₁ (j'' + k) * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^
        (k + 2 * j'') * (1 + p.ell) ^ j'' * ‖R.Rhat t' B.tIn‖ * h (k + j''))
        ≤ B.nu κ p.N * (K₀ * ‖R.Rhat t' B.tIn‖ * νe ^ k * Θe ^ j'') :=
          mul_le_mul_of_nonneg_left (hAbd j'' hj'' k hk t' ht') hnu0
      _ = _ := by ring
  obtain ⟨hws, hwr, hwz⟩ := hramp B Nprev hNp1 hab
  obtain ⟨eθ, eω, eThf, eOmf⟩ := time_rates_force_ends_aux_insF_eq Pr p R Nprev
  have hΘe1 : 1 ≤ Θe := by
    rw [hΘe, hL']
    have h1 : (1 : ℝ) ≤ L + bbar * B.sigma κ := le_add_of_le_of_nonneg hL1 (mul_nonneg hbbar0 hσ0)
    have h2 : (1 : ℝ) ≤ p.gammaStar ^ 2 := one_le_pow₀ hγs
    have h3 : (1 : ℝ) ≤ 1 + p.ell := le_add_of_nonneg_right hell.le
    have h4 : (1 : ℝ) ≤ 2 * p.N ^ (2 * p.β) := by linarith only [hN2b]
    exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  have hGθs' : EnvSmooth (Icc B.tIn B.τ) Gθ := by rw [hGθ]; exact hGθs 1 0
  have hGωs' : EnvSmooth (Icc B.tIn B.τ) Gω := by rw [hGω]; exact hGωs 1 0
  have hinsθ := time_rates_force_ends_aux_ins_rows hab (fun s _ ↦ rampDeriv Pr B Nprev s) Gθ
      (B.tIn + Nprev⁻¹) (Real.exp 3) hws
    (fun _ _ ↦ rfl) hGθs' j' itop Wb Nprev K₀ νe Θe hWb0 hNp1 hK₀0 hνe1 hΘe1 (Real.exp_pos 3).le
    (fun t ↦ ‖R.Rhat t B.tIn‖) (fun _ ↦ norm_nonneg _) hramp3 (fun i hi t' ht' ↦
      hwr i (hi.trans (by omega)) t' ht') hwz hGθb
  have hinsω := time_rates_force_ends_aux_ins_rows hab (fun s _ ↦ rampDeriv Pr B Nprev s) Gω
      (B.tIn + Nprev⁻¹) (Real.exp 3) hws
    (fun _ _ ↦ rfl) hGωs' j' itop Wb Nprev (B.nu κ p.N * K₀) νe Θe hWb0 hNp1 (mul_nonneg hnu0 hK₀0)
      hνe1 hΘe1 (Real.exp_pos 3).le
    (fun t ↦ ‖R.Rhat t B.tIn‖) (fun _ ↦ norm_nonneg _) hramp3 (fun i hi t' ht' ↦
      hwr i (hi.trans (by omega)) t' ht') hwz hGωb
  obtain ⟨Ξ₀, hΞ₀⟩ : ∃ x : ℝ, x = c₂ * (1 + |G ^ 2|) := ⟨_, rfl⟩
  obtain ⟨ΘX, hΘX⟩ : ∃ x : ℝ, x = rowG c₂ (j' + 1) * (L + K.P ^ 2) := ⟨_, rfl⟩
  have hPTR : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) (j' + 1) Ξ₀ K.P ΘX := by
    rw [hΞ₀, hΘX]; exact hphf p hp hN₂ R K Nprev hG hS hA j' L hB' (G ^ 2) hMX hL1
  have hXs : EnvSmooth (Icc B.tIn B.τ) R.X := hPTR.1
  have hΞ₀1 : 1 ≤ Ξ₀ := hPTR.2.1
  have hΘX1 : 1 ≤ ΘX := hPTR.2.2.2.1
  have hN12b : (1 : ℝ) ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by rw [hp]; linarith)
  have hNℓ : 1 ≤ p.N * p.ell := by
    rw [hellN, show p.N * p.N ^ (-(2 * p.β)) =
        p.N ^ (1 : ℝ) * p.N ^ (-(2 * p.β)) by rw [Real.rpow_one], ← Real.rpow_add hNpos,
      show (1 : ℝ) + -(2 * p.β) = 1 - 2 * p.β by ring]; exact hN12b
  have hℓE : p.ell * p.N ^ (2 * p.β) = 1 := by rw [← hellinv]; exact mul_inv_cancel₀ hell.ne'
  have hr₂ : rowG c₂ (j' + 1) ≤ R₂ := by
    rw [hR₂]; unfold rowG; exact pow_le_pow_right₀ hc₂ (Nat.pow_le_pow_left (by omega) 2)
  have hr₂0 : 0 ≤ rowG c₂ (j' + 1) := by unfold rowG; positivity
  obtain ⟨hS1, hGS, hGGS, hγCXS, hΞ00, hM1, hM2, hM3, hM4⟩ :=
    time_rates_force_ends_aux_master p.N L G Λb c₂ R₂ (rowG c₂ (j' + 1))
    p.gammaStar K.CX Nprev (B.sigma κ) K.P p.ell (p.N ^ (2 * p.β)) Ξ₀ hL1 hG1 hΛb1 hc₂
      hR₂1 hr₂ hγs hγG
    hCXG hNpG hσG K.P_one hPG hBTD.P2_le hell hell1 hN2b hℓE hNℓ hΞ₀
  rw [← hAS, ← hSdef] at hS1 hGS hGGS hγCXS hM1 hM2 hM4
  have hS0 : 0 ≤ S := by linarith
  have hX0 : ∀ s ∈ Icc B.tIn B.τ, R.X s 0 = 0 := fun s hs ↦ by
    have h := (hS.phaseHX s hs).odd 0
    rw [neg_zero] at h; linarith only [h]
  have hℓ' : 0 < p.gammaStar * p.ell := mul_pos hγ0 hell
  have hXrows := time_rates_force_ends_aux_phase_rows hab R.X (p.gammaStar * p.ell) Ξ₀ K.P ΘX
      (j' + 1) itop hPTR hℓ' hX0
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ x : ℝ, x = 4 * (p.gammaStar * p.ell) * Ξ₀ := ⟨_, rfl⟩
  obtain ⟨νs, hνs⟩ : ∃ x : ℝ, x = max νe (max K.P (p.gammaStar * p.ell)⁻¹) := ⟨_, rfl⟩
  obtain ⟨Θs, hΘs⟩ : ∃ x : ℝ, x = max (Nprev + Θe) ΘX := ⟨_, rfl⟩
  have hΦ₁0 : 0 ≤ Φ₁ := by rw [hΦ₁]; positivity
  have hνeνs : νe ≤ νs := by rw [hνs]; exact le_max_left _ _
  have hνs1 : 1 ≤ νs := hνe1.trans hνeνs
  have hνsℓ : 1 ≤ νs * (p.gammaStar * p.ell) := by
    have h1 : (p.gammaStar * p.ell)⁻¹ ≤ νs := by
      rw [hνs]; exact le_max_of_le_right (le_max_right _ _)
    calc (1 : ℝ) = (p.gammaStar * p.ell)⁻¹ * (p.gammaStar * p.ell) := by field_simp
      _ ≤ νs * (p.gammaStar * p.ell) := mul_le_mul_of_nonneg_right h1 hℓ'.le
  have hΘXΘs : ΘX ≤ Θs := by rw [hΘs]; exact le_max_right _ _
  have hΘeΘs : Nprev + Θe ≤ Θs := by rw [hΘs]; exact le_max_left _ _
  have hΘs1 : 1 ≤ Θs := hΘX1.trans hΘXΘs
  have hXr : ∀ n', 1 ≤ n' → n' ≤ j' → ∀ t' ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), w.length ≤ itop →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ R.X s x) (Icc B.tIn B.τ) t')
          y| ≤ Φ₁ * νs ^ w.length * Θs ^ n' := by
    intro n' hn1 hn' t' ht' w hw y hy
    have h := hXrows n' hn1 (by omega) t' ht' w hw y hy
    rw [hΦ₁]
    exact time_rates_force_ends_aux_weaken h (by positivity)
      (le_trans hP0 (le_max_left _ _)) (by rw [hνs]; exact le_max_right _ _)
        (by linarith only [hΘX1]) hΘXΘs
  have hUθ0 : 0 ≤ Wb * Nprev * K₀ * Real.exp 3 := by have := Real.exp_pos 3; positivity
  have hUω0 : 0 ≤ Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 3 := by
    have := Real.exp_pos 3; positivity
  have hNΘe0 : 0 ≤ Nprev + Θe := by positivity
  have hgθr : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), w.length ≤ itop →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gθ s x) (Icc B.tIn B.τ) t') y| ≤
        (Wb * Nprev * K₀ * Real.exp 3) * νs ^ w.length * Θs ^ n' := fun n' hn' t' ht' w hw y _ ↦
    time_rates_force_ends_aux_weaken (hinsθ.2 n' hn' t' ht' w hw y) hUθ0 (by linarith only [hνe1])
          hνeνs hNΘe0 hΘeΘs
  have hgωr : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), w.length ≤ itop →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gω s x) (Icc B.tIn B.τ) t') y| ≤
        (Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 3) * νs ^ w.length * Θs ^ n' :=
          fun n' hn' t' ht' w hw y _ ↦
    time_rates_force_ends_aux_weaken (hinsω.2 n' hn' t' ht' w hw y) hUω0 (by linarith only [hνe1])
          hνeνs hNΘe0 hΘeΘs
  obtain ⟨r₁, hr₁, hzero⟩ := time_rates_force_ends_aux_insF_zero Pr p R K Nprev hS
  have hphT : ∀ t' ∈ Icc B.tIn B.τ, PhaseHyp (R.X t') p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t' ht' ↦ hph p hp hN₄ R K Nprev hG hS t' ht'
  have hCX0 : 0 < K.CX := (hphT t ht).CX_pos
  have h2G : 2 * G * p.N ^ (2 * p.β) ≤ p.N := by
    have h1 : 2 * G ≤ p.N ^ (1 - 2 * β) := by rw [hGdef]; unfold LayerParams.gauge; exact hN7'
    have h2 : p.N ^ (1 - 2 * β) * p.N ^ (2 * p.β) = p.N := by
      rw [hp, ← Real.rpow_add hNpos, show (1 : ℝ) - 2 * β + 2 * β = 1 by ring, Real.rpow_one]
    calc 2 * G * p.N ^ (2 * p.β) ≤ p.N ^ (1 - 2 * β) * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_right
          h1 (by positivity)
      _ = p.N := h2
  have hνsS : νs ≤ 2 * G * p.N ^ (2 * p.β) := by rw [hνs, hνe]; exact hM3
  have hνsN : νs ≤ p.N := hνsS.trans h2G
  have hgθz : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, r₁ < ‖y‖ →
      (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s y * Gθ s y = 0 := by
    intro s hs y hy
    have h := (hzero s hs y hy).1
    rw [eθ] at h; rw [hGθ]; exact h
  have hgωz : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, r₁ < ‖y‖ →
      (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s y * Gω s y = 0 := by
    intro s hs y hy
    have h := (hzero s hs y hy).2
    rw [eω] at h; rw [hGω]; exact h
  have eTf :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gθ s x *
        Real.cos (p.N * R.X s x + (Analysis.slotPhase 0 - Real.pi / 2))) (Icc B.tIn B.τ) t := by cas
  have eOf :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodOm Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gω s x *
        Real.cos (p.N * R.X s x + Analysis.slotPhase 0)) (Icc B.tIn B.τ) t := by cas
  have hN12b : (1 : ℝ) ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by rw [hp]; linarith)
  have h1 : 1 + p.N * Φ₁ ≤ S * p.N ^ (1 - 2 * p.β) := by
    have e1 : p.N * p.ell = p.N ^ (1 - 2 * p.β) := by
      rw [hellN, show (1 : ℝ) - 2 * p.β = 1 + -(2 * p.β) by ring,
          Real.rpow_add hNpos, Real.rpow_one]
    rw [hΦ₁, ← e1]; exact hM1
  have h2 : Θs ≤ S * L * p.N ^ (2 * p.β) := by rw [hΘs, hΘe, hL', hbbar, hΘX]; exact hM2
  have h4θ : Wb * Nprev * K₀ * Real.exp 3 ≤ KU * S * p.N ^ (-(1 : ℝ) - p.m0) := by
    rw [hK₀, hKU, ← hθS]
    have : Nprev ≤ S := hNpG.trans hGS
    calc Wb * Nprev * (R₁ * p.thetaSeed * Cf) * Real.exp 3 =
          (Wb * R₁ * Cf * Real.exp 3) * Nprev * p.thetaSeed := by ring
      _ ≤ (Wb * R₁ * Cf * Real.exp 3) * S * p.thetaSeed :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left this (by rw [← hKU]; exact hKU0)) hθ0
  have h4ω : Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 3 ≤
      KU * S * p.N * p.N ^ (-(1 : ℝ) - p.m0) := by
    rw [hK₀, hKU, ← hθS]
    have hG2S : G * G ≤ S := hGGS
    calc Wb * Nprev * (B.nu κ p.N * (R₁ * p.thetaSeed * Cf)) * Real.exp 3
        = (Wb * R₁ * Cf * Real.exp 3) * (Nprev * B.nu κ p.N) * p.thetaSeed := by ring
      _ ≤ (Wb * R₁ * Cf * Real.exp 3) * (G * (p.N * G)) * p.thetaSeed :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul hNpG hnuG hnu0 hG0)
              (by rw [← hKU]; exact hKU0)) hθ0
      _ = (Wb * R₁ * Cf * Real.exp 3) * (G * G) * p.N * p.thetaSeed := by ring
      _ ≤ (Wb * R₁ * Cf * Real.exp 3) * S * p.N * p.thetaSeed :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG2S (by rw [← hKU]; exact hKU0)) hNpos.le) hθ0
  have h5 : p.gammaStar + K.CX ≤ S := hγCXS
  have hγC0 : 0 ≤ p.gammaStar + K.CX := by linarith
  have hSpow : ∀ e : ℕ, S ^ e = (AS * Cb m0β) ^ e * Real.log p.N ^ ((Cb m0β + 4 * Cg) * e) := by
    intro e
    have e1 : S = (AS * Cb m0β) * Real.log p.N ^ (Cb m0β + 4 * Cg) := by
      rw [hSdef, hΛb, hGdef]; unfold LayerParams.gauge
      rw [Real.rpow_add hlog0, show (4 : ℝ) * Cg = Cg * (4 : ℕ) by push_cast; ring,
          Real.rpow_mul_natCast hlog0.le]
      ring
    rw [e1, mul_pow, ← Real.rpow_mul_natCast hlog0.le]
  have hfinal : ∀ (A : ℝ) (e : ℕ) (X : ℝ), 0 ≤ A →
      2 * A * (AS * Cb m0β) ^ e * Real.log p.N ^ ((Cb m0β + 4 * Cg) * e) ≤ p.N ^ (3 / 4 : ℝ) →
      X ≤ A * S ^ e * L ^ j' * p.N ^ (-(1 : ℝ)) → X ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 := by
    intro A e X _ habs hX
    have h1 : A * S ^ e ≤ p.N ^ (3 / 4 : ℝ) / 2 := by
      rw [hSpow e, ← mul_assoc]; linarith only [habs]
    have e2 : p.N ^ (3 / 4 : ℝ) / 2 * (L ^ j' * p.N ^ (-(1 : ℝ))) =
        L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 := by
      rw [show -(1 / 4 : ℝ) = 3 / 4 + -(1 : ℝ) by norm_num, Real.rpow_add hNpos]; ring
    calc X ≤ A * S ^ e * L ^ j' * p.N ^ (-(1 : ℝ)) := hX
      _ = (A * S ^ e) * (L ^ j' * p.N ^ (-(1 : ℝ))) := by ring
      _ ≤ p.N ^ (3 / 4 : ℝ) / 2 * (L ^ j' * p.N ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := e2
  have hCplj : Cpl j' ≤ CplM := by
    rw [hCplM]; exact Finset.single_le_sum (fun i _ ↦ hCpl0 i) (Finset.mem_range.mpr (by omega))
  have hC45m : C45 m ≤ C45M := by
    rw [hC45M]; exact Finset.single_le_sum (fun i _ ↦ hC45 i) (Finset.mem_range.mpr (by omega))
  have hCvm : Cv m ≤ CvM := by
    rw [hCvM]; exact Finset.single_le_sum (fun i _ ↦ hCv i) (Finset.mem_range.mpr (by omega))
  have he45m : e45 m ≤ e45M := by
    rw [he45M]; exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hevm : ev m ≤ evM := by
    rw [hevM]; exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hbase : 0 ≤ L ^ j' * p.N ^ (-(1 : ℝ)) := by positivity
  have hCplj0 : 0 ≤ Cpl j' := hCpl0 j'
  have hmR : (m : ℝ) ≤ m0β := by exact_mod_cast hmle
  have hm1 : (m : ℝ) + 1 ≤ (m0β : ℝ) + 1 := by linarith only [hmR]
  have hΘs0 : 0 ≤ Θs := by linarith only [hΘs1]
  have hνs0 : 0 ≤ νs := by linarith only [hνs1]
  have hATh0 : 0 ≤ ATh := by rw [hATh]; positivity
  have hAOm0 : 0 ≤ AOm := by rw [hAOm]; positivity
  have hb80' : p.β ≤ 1 / 80 := by rw [hp]; exact hβ80
  have haTh := time_rates_force_ends_aux_arithTh p.N L S p.β Φ₁ Θs νs (Wb * Nprev * K₀ * Real.exp 3)
      (p.gammaStar + K.CX)
    (C45 m) (Cpl j') KU (e45 m) j' m p.m0 hN1 hL1 hS1 (hC45 m) (hCpl0 j') hUθ0 hΘs0 hνs0 hγC0 hΦ₁0
      hKU0 hjm h1 h2 hνsN h4θ h5
  have haOm := time_rates_force_ends_aux_arithOm p.N L S p.β Φ₁ Θs νs
      (Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 3) (p.gammaStar + K.CX)
    (Cv m) (Cpl j') KU (ev m) j' m p.m0 Mβ hN1 hL1 hS1 (hCv m) (hCpl0 j') hUω0 hΘs0 hνs0 hγC0 hΦ₁0
      hKU0 hb80' hMβ1 hjm h1 h2
    (hνsS.trans hM4) h4ω h5
  have hSeT : S ^ (e45 m + 2 * j' + 1) ≤ S ^ eTh := pow_le_pow_right₀ hS1 (by omega)
  have h2C45 : 0 ≤ 2 * C45M := mul_nonneg (by norm_num) hC45M0
  have hm10 : 0 ≤ (m : ℝ) + 1 := by positivity
  have hm010 : 0 ≤ (m0β : ℝ) + 1 := by positivity
  have hconstT : 2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU ≤ 2 * C45M * CplM * ((m0β : ℝ) + 1) * KU :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC45m (by norm_num)) hCplj hCplj0 h2C45)
        hm1 hm10
      (mul_nonneg h2C45 hCplM0)) hKU0
  have hR0T : 0 ≤ 2 * C45M * CplM * ((m0β : ℝ) + 1) * KU :=
    mul_nonneg (mul_nonneg (mul_nonneg h2C45 hCplM0) hm010) hKU0
  have hfinT : 2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU * S ^ (e45 m + 2 * j' + 1) * L ^ j' *
      p.N ^ (-(1 : ℝ)) ≤
      ATh * S ^ eTh * L ^ j' * p.N ^ (-(1 : ℝ)) := by
    rw [hATh]
    calc 2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU * S ^ (e45 m + 2 * j' + 1) * L ^
          j' * p.N ^ (-(1 : ℝ))
        = ((2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU) * S ^ (e45 m + 2 * j' + 1)) *
          (L ^ j' * p.N ^ (-(1 : ℝ))) := by ring
      _ ≤ ((2 * C45M * CplM * ((m0β : ℝ) + 1) * KU) * S ^ eTh) * (L ^ j' * p.N ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hconstT hSeT (pow_nonneg hS0 _) hR0T) hbase
      _ = _ := by ring
  have hθreal := hfinal ATh eTh _ hATh0 hN5' (haTh.trans hfinT)
  have hSeO : S ^ (ev m + 2 * j' + Mβ + 2) ≤ S ^ eOm := pow_le_pow_right₀ hS1 (by omega)
  have h2m : (1 : ℝ) + 2 ^ m ≤ 1 + 2 ^ m0β := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmle; linarith only [this]
  have h2Cv : 0 ≤ 2 * CvM := mul_nonneg (by norm_num) hCvM0
  have h2m0 : (0 : ℝ) ≤ 1 + 2 ^ m := by positivity
  have h2m00 : (0 : ℝ) ≤ 1 + 2 ^ m0β := by positivity
  have hconstO : 2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU ≤ 2 * CvM * CplM * (1 + 2 ^ m0β) * KU :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCvm (by norm_num)) hCplj hCplj0 h2Cv)
        h2m h2m0
      (mul_nonneg h2Cv hCplM0)) hKU0
  have hR0O : 0 ≤ 2 * CvM * CplM * (1 + 2 ^ m0β) * KU :=
    mul_nonneg (mul_nonneg (mul_nonneg h2Cv hCplM0) h2m00) hKU0
  have hfinO : 2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU * S ^ (ev m + 2 * j' + Mβ + 2) * L ^ j' *
      p.N ^ (-(1 : ℝ)) ≤
      AOm * S ^ eOm * L ^ j' * p.N ^ (-(1 : ℝ)) := by
    rw [hAOm]
    calc 2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU * S ^ (ev m + 2 * j' + Mβ + 2) * L ^
          j' * p.N ^ (-(1 : ℝ))
        = ((2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU) * S ^ (ev m + 2 * j' + Mβ + 2)) *
          (L ^ j' * p.N ^ (-(1 : ℝ))) := by ring
      _ ≤ ((2 * CvM * CplM * (1 + 2 ^ m0β) * KU) * S ^ eOm) * (L ^ j' * p.N ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hconstO hSeO (pow_nonneg hS0 _) hR0O) hbase
      _ = _ := by ring
  have hωreal := hfinal AOm eOm _ hAOm0 hN6' (haOm.trans hfinO)
  have hpkθ := time_rates_force_ends_aux_packet_rows j' itop Mβ (Cpl j') (hCpl0 j') (hCpl j') m
      (C45 m) (e45 m) (hC45 m) (h45 m)
    (Cv m) (ev m) (hCv m) (hvel m) hab R.X _ p.N p.gammaStar K.CX (p.gammaStar * p.ell)
      r₁ Φ₁ νs Θs _ p.M
    (Analysis.slotPhase 0 - Real.pi / 2) hXs hinsθ.1 hphT hΦ₁0 hνs1 hνsN hνsℓ hΘs1
      hUθ0 hr₁ him hXr
      hgθr hgθz j' le_rfl t ht
  have hpkω := time_rates_force_ends_aux_packet_rows j' itop Mβ (Cpl j') (hCpl0 j') (hCpl j') m
      (C45 m) (e45 m) (hC45 m) (h45 m)
    (Cv m) (ev m) (hCv m) (hvel m) hab R.X _ p.N p.gammaStar K.CX (p.gammaStar * p.ell)
      r₁ Φ₁ νs Θs _ p.M
    (Analysis.slotPhase 0) hXs hinsω.1 hphT hΦ₁0 hνs1 hνsN hνsℓ hΘs1 hUω0 hr₁ him hXr hgωr
      hgωz j' le_rfl t ht
  obtain ⟨-, -, -, hθb, -⟩ := hpkθ
  obtain ⟨-, -, -, -, hωb⟩ := hpkω
  rw [show p.m0 - j' = m from hmdef.symm, eTf, eOf]
  exact ⟨hθb.trans (ENNReal.ofReal_le_ofReal hθreal), hωb.trans (ENNReal.ofReal_le_ofReal hωreal)⟩

/-- The arithmetic of the high-frequency force end: for a seed bound `es ≤ c N^(-1+b) N^(-d)` and a
loss `N^(-e)` whose exponents add up to at most `-3`, the weighted sum is at most a constant times
`N^(-3)`. -/
theorem time_rates_force_ends_aux_arithH_of_exp (N L S b es A₀ Cr LF MX γ P c d e : ℝ) (j' k m0 : ℕ)
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hS : 1 ≤ S) (hb0 : 0 ≤ b) (hb80 : b ≤ 1 / 80) (hes : 0 ≤ es)
    (hA₀ : 0 ≤ A₀) (hCr : 0 ≤ Cr)
    (hLF : 0 ≤ LF) (hMX : 0 ≤ MX) (hγ : 0 ≤ γ) (hjk : j' + k = m0) (hS1 : (LF + 1) * (MX + 1) ≤ S)
    (hS2 : 2 * (LF + 1) * γ * (MX + 1) ≤ S)
    (hS3 : P ^ 2 ≤ L) (L' : ℝ) (hL'L : L ≤ L') (hL'S : L' ≤ S * L) (hc : 0 ≤ c)
    (hexpo : (m0 : ℝ) + (-1 + b) + -d + -e ≤ -3) (hesb : es ≤ c * N ^ (-1 + b) * N ^ (-d)) :
    Cr * (LF + 1) * (N * (LF + 1) * (MX + 1)) ^ k *
        ∑ a ∈ Finset.range (j' + 1), (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a *
          (A₀ * (L' * N ^ (2 * b)) ^ (j' - a) * es * N ^ (-e)) ≤
      (c * Cr * (LF + 1) * A₀ * ((j' : ℝ) + 1)) * S ^ (k + 2 * j') * L ^ j' * N ^ (-(3 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hL'0 : 0 ≤ L' := hL0.trans hL'L
  have hterm : ∀ a ∈ Finset.range (j' + 1),
      (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a *
        (A₀ * (L' * N ^ (2 * b)) ^ (j' - a) * es * N ^ (-e)) ≤
        A₀ * es * N ^ (-e) * (S ^ (2 * j') * L ^ j' * N ^ (j' : ℝ)) := by
    intro a ha
    have haj : a ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : (LF + 1) * γ * (MX + 1) * (L + P ^ 2) ≤ S * L := by
      calc (LF + 1) * γ * (MX + 1) * (L + P ^ 2) ≤ (LF + 1) * γ * (MX + 1) * (2 * L) := by
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * (LF + 1) * γ * (MX + 1)) * L := by ring
        _ ≤ S * L := mul_le_mul_of_nonneg_right hS2 hL0
    have hfa : (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a ≤
        (N ^ (1 - 2 * b)) ^ a * (S * L) ^ a := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      calc N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2) =
            N ^ (1 - 2 * b) * ((LF + 1) * γ * (MX + 1) * (L + P ^ 2)) := by ring
        _ ≤ N ^ (1 - 2 * b) * (S * L) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hfb : (L' * N ^ (2 * b)) ^ (j' - a) ≤ (S * L) ^ (j' - a) * (N ^ (2 * b)) ^ (j' - a) := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity); exact mul_le_mul_of_nonneg_right hL'S
          (by positivity)
    have hSL : (S * L) ^ a * (S * L) ^ (j' - a) = (S * L) ^ j' := by
      rw [← pow_add, Nat.add_sub_cancel' haj]
    have hNpow : (N ^ (1 - 2 * b)) ^ a * (N ^ (2 * b)) ^ (j' - a) ≤ N ^ (j' : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
          ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have haj' : (a : ℝ) ≤ j' := by exact_mod_cast haj
      have hsub : ((j' - a : ℕ) : ℝ) = (j' : ℝ) - a := by rw [Nat.cast_sub haj]
      rw [hsub]
      nlinarith [mul_nonneg hb0 ha0, mul_nonneg hb0 (sub_nonneg.mpr haj')]
    have hSj : (S * L) ^ j' ≤ S ^ (2 * j') * L ^ j' := by
      rw [mul_pow, pow_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc S ^ j' = (S ^ 1) ^ j' := by rw [pow_one]
        _ ≤ (S ^ 2) ^ j' := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hS (by norm_num)) j'
    calc (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a * (A₀ * (L' * N ^ (2 * b)) ^
        (j' - a) * es * N ^ (-e))
        ≤ ((N ^ (1 - 2 * b)) ^ a * (S * L) ^ a) *
          (A₀ * ((S * L) ^ (j' - a) * (N ^ (2 * b)) ^ (j' - a)) * es * N ^ (-e)) := by
          gcongr
      _ = A₀ * es * N ^ (-e) * (((S * L) ^ a * (S * L) ^ (j' - a)) *
          ((N ^ (1 - 2 * b)) ^ a * (N ^ (2 * b)) ^ (j' - a))) := by ring
      _ ≤ A₀ * es * N ^ (-e) * ((S ^ (2 * j') * L ^ j') * N ^ (j' : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hSL]
          exact mul_le_mul hSj hNpow (by positivity) (by positivity)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hk : (N * (LF + 1) * (MX + 1)) ^ k ≤ N ^ k * S ^ k := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    calc N * (LF + 1) * (MX + 1) = N * ((LF + 1) * (MX + 1)) := by ring
      _ ≤ N * S := mul_le_mul_of_nonneg_left hS1 hN0.le
  have hNall : (N : ℝ) ^ k * N ^ (j' : ℝ) * (es * N ^ (-e)) ≤ c * N ^ (-(3 : ℝ)) := by
    have e1 : (N : ℝ) ^ k * N ^ (j' : ℝ) = N ^ (m0 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN0]; congr 1; rw [← hjk]; push_cast; ring
    rw [e1]
    calc N ^ (m0 : ℝ) * (es * N ^ (-e)) ≤
          N ^ (m0 : ℝ) * ((c * N ^ (-1 + b) * N ^ (-d)) * N ^ (-e)) := by
          gcongr
      _ = c * N ^ ((m0 : ℝ) + (-1 + b) + -d + -e) := by
          rw [Real.rpow_add hN0 ((m0 : ℝ) + (-1 + b) + -d) (-e),
            Real.rpow_add hN0 ((m0 : ℝ) + (-1 + b)) (-d), Real.rpow_add hN0 (m0 : ℝ) (-1 + b)]
          ring
      _ ≤ c * N ^ (-(3 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hc
          exact Real.rpow_le_rpow_of_exponent_le hN hexpo
  calc Cr * (LF + 1) * (N * (LF + 1) * (MX + 1)) ^ k *
        ∑ a ∈ Finset.range (j' + 1), (N ^ (1 - 2 * b) * (LF + 1) * γ * (MX + 1) * (L + P ^ 2)) ^ a *
          (A₀ * (L' * N ^ (2 * b)) ^ (j' - a) * es * N ^ (-e))
      ≤ Cr * (LF + 1) * (N ^ k * S ^ k) *
        (((j' : ℝ) + 1) * (A₀ * es * N ^ (-e) * (S ^ (2 * j') * L ^ j' * N ^ (j' : ℝ)))) := by
        have : ((j' + 1 : ℕ) : ℝ) = (j' : ℝ) + 1 := by push_cast; ring
        rw [this] at hsum
        gcongr
    _ = (Cr * (LF + 1) * A₀ * ((j' : ℝ) + 1)) * (S ^ k * S ^ (2 * j')) * L ^ j' *
        (N ^ k * N ^ (j' : ℝ) * (es * N ^ (-e))) := by ring
    _ ≤ (Cr * (LF + 1) * A₀ * ((j' : ℝ) + 1)) * (S ^ k * S ^ (2 * j')) * L ^ j' *
        (c * N ^ (-(3 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hNall (by positivity)
    _ = _ := by rw [← pow_add]; ring

/-- Time rows of the last error. Above a threshold, under the hypotheses of Lemma 4.8 and background
time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀` and every time of the
stage, the `j'`-th time derivative of the realized error passed on by the last piece `M` has
`C^(m₀ - j')` norm plus velocity norm at most `L^j' N^(-1/4) / 2`. -/
private theorem time_rates_force_ends_aux_itemH (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j')
            (fun x ↦ iteratedDerivWithin j' (fun s ↦
              Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) +
            velCnorm (p.m0 - j')
              (biotSavart (fun x ↦ iteratedDerivWithin j'
                (fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  by_cases hPT : PotentialTheoryR2
  swap
  · exact ⟨0, fun p _ _ κ B R K Nprev _ _ _ _ hP ↦ absurd hP hPT⟩
  have hMβ1 : 1 ≤ Mβ := by cas
  have hexpo := m0_add_three_beta_sub_le β hβ0 hβ80 m0β Mβ hm0β hMβ
  obtain ⟨N₀, h48h⟩ := cnorm_last_error_le Pr β Cg
  obtain ⟨Cp, hCp0, N₁, hpieces⟩ := timeRows_pieces Pr β Cg
  obtain ⟨Cr, hCr1, hCrm, N₂, hreal⟩ := timeRows_realPacket β Cg
  obtain ⟨Cb, hCb1, hCbm, N₃, hamp⟩ := timeRows_ampGen β Cg
  obtain ⟨N₄, hjs⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨c₂, _, N₅, hphf⟩ := timeRows_phaseFactors β Cg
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
  obtain ⟨ATh, hATh⟩ : ∃ x : ℝ, x = 4 * (2 * CrM * (LF + 1) * CpS * ((m0β : ℝ) + 1)) *
      (ASH * Cb m0β) ^ eH := ⟨_, rfl⟩
  obtain ⟨AOm, hAOm⟩ : ∃ x : ℝ, x = 4 * (8 * (2 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) *
      (ASH * Cb m0β) ^ eH := ⟨_, rfl⟩
  obtain ⟨N₆, hN₆⟩ := polylog_absorb ATh (CpS + (Cb m0β + 3 * Cg) * eH) (11 / 4) (by norm_num)
  obtain ⟨N₇, hN₇⟩ := polylog_absorb AOm (CpS + Cg + Cg + (Cb m0β + 3 * Cg) * eH)
      (7 / 4) (by norm_num)
  obtain ⟨N₈, _⟩ := polylog_absorb 1 Cg (1 - 2 * β) (by linarith)
  refine ⟨max (max (max (max N₀ N₁) (max N₂ N₃)) (max (max N₄ N₅) (max (max N₆ N₇) N₈))) 4, ?_⟩
  intro p hp hN4 κ B R K Nprev hG hS _ hA hP _ _ j L hBTD hNL j' hj' hjm0 t ht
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
  have hN₄ : N₄ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN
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
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 < Real.log p.N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hM1 : 1 ≤ p.M := hM ▸ hMβ1
  have hjtop : j' ≤ m0β := hm0 ▸ hjm0
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = p.gauge Cg := ⟨_, rfl⟩
  have hPG : K.P ≤ G := by rw [hGdef]; exact hG.P
  have hG1 : 1 ≤ G := le_trans K.P_one hPG
  have hG0 : 0 ≤ G := by linarith
  have hγs : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  have hγG : p.gammaStar ≤ G := by rw [hGdef]; exact hG.gammaStar
  have hγ0 : 0 < p.gammaStar := by linarith
  have hκG : κ ≤ G := by rw [hGdef]; exact hG.kappa.2.1
  have hAf1 : 1 ≤ B.Aflat := hG.Aflat.1
  have hAfG : B.Aflat ≤ G := by rw [hGdef]; exact hG.Aflat.2
  have hσ0 : 0 ≤ B.sigma κ := by unfold Background.sigma; exact Real.sqrt_nonneg _
  have hσG : B.sigma κ ≤ G := by
    unfold Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤
          Real.sqrt (G * G) := Real.sqrt_le_sqrt (mul_le_mul hκG hAfG (by linarith) hG0)
      _ = G := Real.sqrt_mul_self hG0
  have hnu0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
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
  have hellinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by rw [hellN, Real.rpow_neg hNpos.le, inv_inv]
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hell1 : p.ell ≤ 1 := by rw [← inv_inv p.ell, hellinv]; exact inv_le_one_of_one_le₀ hN2b
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hL1 : 1 ≤ L := K.P_one.trans hBTD.P_le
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
    have h := h48h p hp hN₀ R K Nprev hG hS hA hP t ht
    simp only [iteratedDerivWithin_zero, Nat.sub_zero, pow_zero, one_mul]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : p.N ^ (-(1 / 4 : ℝ)) = p.N ^ (3 / 4 : ℝ) * p.N ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [e]
    calc p.N ^ (-(1 : ℝ)) = 2 * p.N ^ (-(1 : ℝ)) / 2 := by ring
      _ ≤ p.N ^ (3 / 4 : ℝ) * p.N ^ (-(1 : ℝ)) / 2 := by gcongr
  obtain ⟨jr, hjr⟩ : ∃ jr : ℕ, jr + 1 = j' := ⟨j' - 1, by omega⟩
  have hBj : BgTimeData κ p B K j' L := bgTimeData_mono hBTD hj'
  have hBjr : BgTimeData κ p B K jr L := bgTimeData_mono hBTD (by omega)
  obtain ⟨Λb, hΛb⟩ : ∃ x : ℝ, x = Cb m0β * Real.log p.N ^ Cb m0β := ⟨_, rfl⟩
  have hΛb1 : 1 ≤ Λb := by
    rw [hΛb]; exact one_le_mul_of_one_le_of_one_le (hCb1 _)
        (Real.one_le_rpow hlog1 (le_trans zero_le_one (hCb1 _)))
  have hΛb0 : 0 ≤ Λb := by linarith
  obtain ⟨-, hBa⟩ := hamp p hp hN₃ R K Nprev hG hS hA j' L hBj
  obtain ⟨bbar, hbbar⟩ : ∃ x : ℝ, x = Λb * L := ⟨_, rfl⟩
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  have hbbarb : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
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
      SrcTimeBoundAt Pr p R Nprev Cp L' p.M i k t' := by
    intro k t' ht' i hi
    rw [hL']
    exact (hpieces p hp hN₁ R K Nprev hG hS hA j' L hBj hNL bbar hbbar0 hbbarb
        p.M hM1 le_rfl k t' ht').2 i hi
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ G ^ 2 := fun s hs ↦ by
    rw [hGdef]; exact Xt_le_gauge p R K hS hG s hs
  have hFs : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev p.M).th.g l q) ∧
      EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev p.M).om.g l q) := fun l q ↦
    ⟨(hjs p hp hN₄ R K Nprev hG hS p.M hM1 l q).2.2.1,
      (hjs p hp hN₄ R K Nprev hG hS p.M hM1 l q).2.2.2⟩
  have hFsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t' ∈ Icc B.tIn B.τ,
      tsupport ((Ftilde Pr p R Nprev p.M).th.g l q t') ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
      tsupport ((Ftilde Pr p R Nprev p.M).om.g l q t') ⊆ Metric.ball 0 (p.gammaStar * p.ell) := by
    intro l q t' ht'
    obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t' ht'
    obtain ⟨-, -, h3, h4⟩ := hsup p.M hM1 l q
    exact ⟨h3.trans hseed, h4.trans hseed⟩
  obtain ⟨-, -, hLth, hLom, -⟩ := piece_bands Pr p R Nprev p.M hM1
  have hLthR : ((Ftilde Pr p R Nprev p.M).th.L : ℝ) ≤ LF := by rw [hLF, ← hM]; exact_mod_cast hLth
  have hLomR : ((Ftilde Pr p R Nprev p.M).om.L : ℝ) ≤ LF := by rw [hLF, ← hM]; exact_mod_cast hLom
  have hgr0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ R.growth t' := fun t' ht' ↦ (hA t' ht').1
  have hθ0 : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_nonneg hNpos.le _
  have hes0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R p.M t' := fun t' ht' ↦ by
    unfold envScale; exact mul_nonneg (mul_nonneg (hgr0 t' ht') hθ0) (Real.rpow_nonneg hNpos.le _)
  obtain ⟨A₀, hA₀⟩ : ∃ x : ℝ, x = CpS * Real.log p.N ^ CpS := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; exact mul_nonneg hCpS0 (Real.rpow_nonneg hlog0.le _)
  obtain ⟨aθ, haθ⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun i t' ↦
      A₀ * (L' * p.N ^ (2 * p.β)) ^ i * |envScale p R p.M t'| * p.N ^ (-(3 * p.β)) := ⟨_, rfl⟩
  have haθ0 : ∀ i t', 0 ≤ aθ i t' := fun i t' ↦ by rw [haθ]; positivity
  have hCpb : ∀ i ≤ j', ∀ mm ≤ m0β, Cp (i + mm) * Real.log p.N ^ Cp (i + mm) ≤ A₀ := by
    intro i hi mm hmm
    have h1 : Cp (i + mm) ≤ CpS := hCpn (i + mm) (by omega)
    rw [hA₀]
    exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
        (Real.rpow_nonneg hlog0.le _) hCpS0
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
    have hcore : Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * L' ^ i * envScale p R p.M t' *
        lamPow p (mm + i) * p.N ^ (-(3 * p.β)) ≤
        aθ i t' * (p.N ^ (2 * p.β)) ^ mm := by
      have e : lamPow p (mm + i) = (p.N ^ (2 * p.β)) ^ i * (p.N ^ (2 * p.β)) ^ mm := by
        unfold lamPow; rw [← pow_add, ← Real.rpow_mul_natCast hNpos.le]; push_cast; ring_nf
      rw [e]; simp only [haθ]
      have hes := hes0 t' ht'
      rw [abs_of_nonneg hes]
      calc Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * L' ^ i * envScale p R p.M t' *
            ((p.N ^ (2 * p.β)) ^ i * (p.N ^ (2 * p.β)) ^ mm) * p.N ^ (-(3 * p.β))
          = (Cp (i + mm) * Real.log p.N ^ Cp (i + mm)) *
            ((L' * p.N ^ (2 * p.β)) ^ i * envScale p R p.M t' * p.N ^ (-(3 * p.β)) *
              (p.N ^ (2 * p.β)) ^ mm) := by
            ring
        _ ≤ A₀ * ((L' * p.N ^ (2 * p.β)) ^ i * envScale p R p.M t' * p.N ^ (-(3 * p.β)) *
            (p.N ^ (2 * p.β)) ^ mm) :=
            mul_le_mul_of_nonneg_right (hCpb i hi' mm hmm) (by positivity)
        _ = _ := by ring
    refine ⟨fun _ ↦ hθs.trans (ENNReal.ofReal_le_ofReal hcore), fun hl ↦
        hωs.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hlL : (l : ℝ) ≤ LF := le_trans (by exact_mod_cast hl) hLomR
    calc B.nu κ p.N * l * (Cp (i + mm) * Real.log p.N ^ Cp (i + mm) * L' ^ i * envScale p R p.M t' *
        lamPow p (mm + i) * p.N ^ (-(3 * p.β)))
        ≤ B.nu κ p.N * LF * (aθ i t' * (p.N ^ (2 * p.β)) ^ mm) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlL hnu0) hcore _ (by positivity)
          have h1 := hes0 t' ht'; have h2 := hCp0 (i + mm); have h3 :=
            Real.rpow_nonneg hlog0.le (Cp (i + mm))
          unfold lamPow; positivity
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
  have hesb : |envScale p R p.M t| ≤
      2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((p.M : ℝ) - 1))) := by
    rw [abs_of_nonneg (hes0 t ht)]
    unfold envScale
    have h := (hA t ht).2
    unfold LayerParams.thetaPark at h
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hNpos.le _)
  have hexpo' : (p.m0 : ℝ) + (-1 + p.β) + -(2 * p.β * ((p.M : ℝ) - 1)) + -(3 * p.β) ≤ -3 := by
    have h : (p.m0 : ℝ) + 3 * p.β - 2 * p.β * (p.M : ℝ) ≤ -2 := by rw [hm0, hM, hp]; exact hexpo
    have e : (p.m0 : ℝ) + (-1 + p.β) + -(2 * p.β * ((p.M : ℝ) - 1)) + -(3 * p.β) =
        ((p.m0 : ℝ) + 3 * p.β - 2 * p.β * (p.M : ℝ)) - 1 - 3 * p.β := by ring
    linarith only [h, e, p.β_pos]
  have hSpow : ∀ e : ℕ, S ^ e = (ASH * Cb m0β) ^ e * Real.log p.N ^ ((Cb m0β + 3 * Cg) * e) := by
    intro e
    have e1 : S = (ASH * Cb m0β) * Real.log p.N ^ (Cb m0β + 3 * Cg) := by
      rw [hSdef, hΛb, hGdef]; unfold LayerParams.gauge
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
  have h2CrM0 : 0 ≤ 2 * CrM := by positivity
  have hj10 : 0 ≤ (j' : ℝ) + 1 := by positivity
  have hG21' : 0 ≤ G ^ 2 + 1 := by positivity
  have hbase : 0 ≤ L ^ j' * p.N ^ (-(3 : ℝ)) := by positivity
  have hcθ : 2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ * ((j' : ℝ) + 1) *
      S ^ (m + 2 * j') ≤
        (2 * CrM * (LF + 1) * CpS * ((m0β : ℝ) + 1)) * (ASH * Cb m0β) ^ eH * Real.log p.N ^
          (CpS + (Cb m0β + 3 * Cg) * eH) := by
      have h1 : 2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ * ((j' : ℝ) + 1) ≤
          2 * CrM * (LF + 1) * A₀ * ((m0β : ℝ) + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hCrj (by norm_num)) hthL1 hthL10 h2CrM0) hA₀0)
          hj1 hj10 (mul_nonneg (mul_nonneg h2CrM0 hLF10) hA₀0)
      have h2 : 0 ≤ 2 * CrM * (LF + 1) * A₀ * ((m0β : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg h2CrM0 hLF10) hA₀0) (by positivity)
      calc _ ≤ (2 * CrM * (LF + 1) * A₀ * ((m0β : ℝ) + 1)) * S ^ eH := mul_le_mul h1 hSe
            (pow_nonneg hS0 _) h2
        _ = _ := by rw [hSpow eH, hA₀, Real.rpow_add hlog0]; ring
  have hAθ : 2 * CrM * (LF + 1) * CpS * ((m0β : ℝ) + 1) * (ASH * Cb m0β) ^ eH * Real.log p.N ^
      (CpS + (Cb m0β + 3 * Cg) * eH) ≤
      p.N ^ (11 / 4 : ℝ) / 4 := by
    have := hN6'; rw [hATh] at this; linarith only [this]
  have eθ : p.N ^ (11 / 4 : ℝ) / 4 * (L ^ j' * p.N ^ (-(3 : ℝ))) =
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    rw [show -(1 / 4 : ℝ) = 11 / 4 + -(3 : ℝ) by norm_num, Real.rpow_add hNpos]; ring
  have hθtail : 2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ * ((j' : ℝ) + 1) *
      S ^ (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ)) ≤
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    calc 2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ * ((j' : ℝ) + 1) * S ^
          (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ))
        = (2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).th.L : ℝ) + 1) * A₀ *
          ((j' : ℝ) + 1) * S ^ (m + 2 * j')) * (L ^ j' * p.N ^ (-(3 : ℝ))) := by ring
      _ ≤ (p.N ^ (11 / 4 : ℝ) / 4) * (L ^ j' * p.N ^ (-(3 : ℝ))) :=
        mul_le_mul_of_nonneg_right (hcθ.trans hAθ) hbase
      _ = _ := eθ
  obtain ⟨Xω, hXω⟩ : ∃ x : ℝ, x = Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
      (p.N * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
      ∑ a ∈ Finset.range (j' + 1),
        (p.N ^ (1 - 2 * p.β) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) * p.gammaStar *
          (G ^ 2 + 1) * (L + K.P ^ 2)) ^ a *
        (B.nu κ p.N * LF * A₀ * (L' * p.N ^ (2 * p.β)) ^ (j' - a) *
          |envScale p R p.M t| * p.N ^ (-(3 * p.β))) := ⟨_, rfl⟩
  have homL0 : 0 ≤ ((Ftilde Pr p R Nprev p.M).om.L : ℝ) := Nat.cast_nonneg _
  have homL1 : 0 ≤ ((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1 := add_nonneg homL0 zero_le_one
  have hG21 : 0 ≤ G ^ 2 + 1 := by positivity
  have hLP2 : 0 ≤ L + K.P ^ 2 := by positivity
  have hN12 : 0 ≤ p.N ^ (1 - 2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hN2b0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hN3b0 : 0 ≤ p.N ^ (-(3 * p.β)) := Real.rpow_nonneg hNpos.le _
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
  have hPTR := hphf p hp hN₅ R K Nprev hG hS hA j' L hBj (G ^ 2) hMX hL1
  have hXs : EnvSmooth (Icc B.tIn B.τ) R.X := hPTR.1
  obtain ⟨-, hrOs⟩ := time_rates_force_ends_aux_real_smooth R.X p.N
      (Ftilde Pr p R Nprev p.M) hXs hFs
  have hFsm : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) :=
    timeRows_mul_fun_aux_xsmooth hab _ hrOs j' t ht
  have hFz : ∀ x : R2, p.gammaStar * p.ell < ‖x‖ →
      iteratedDerivWithin j' (fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x)
        (Icc B.tIn B.τ) t = 0 := by
    intro x hx
    have hxs : ∀ s ∈ Icc B.tIn B.τ, Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x = 0 := by
      intro s hs
      unfold Pres2.realOm
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hx' : x ∉ tsupport ((Ftilde Pr p R Nprev p.M).om.g l q s) := fun h ↦ by
        have := (hFsupp l q s hs).2 h
        rw [Metric.mem_ball, dist_zero_right] at this; linarith
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
    rw [iteratedDerivWithin_congr (f := fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x)
        (g := fun _ ↦ (0 : ℝ)) hxs ht,
      iteratedDerivWithin_const]
    split_ifs <;> rfl
  have hρ : 0 < 2 * (p.gammaStar * p.ell) := by positivity
  have htsF := (@Evolution.tsupport_subset_of_vanish _ _ hFz).trans
      (Metric.closedBall_subset_ball
        (by linarith [mul_pos hγ0 hell] : p.gammaStar * p.ell < 2 * (p.gammaStar * p.ell)))
  have hvel := velCnorm_biotSavart_le_cn _ hρ _ hFsm htsF m
  have hγℓG : 4 * (2 * (p.gammaStar * p.ell)) ≤ 4 * (2 * (G * 1)) := by
    have : p.gammaStar * p.ell ≤ G * 1 := mul_le_mul hγG hell1 hell.le hG0
    linarith only [this]
  have h8G0 : (0 : ℝ) ≤ 8 * G := by positivity
  have h8GX : 0 ≤ 4 * (2 * (G * 1)) := by positivity
  have hnuA : B.nu κ p.N * LF * A₀ ≤ p.N * G * LF * A₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnuG hLF0) hA₀0
  have hcω : 8 * G * (2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
      (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1)) * S ^ (m + 2 * j') ≤
        (8 * (2 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
          Real.log p.N ^ (CpS + Cg + Cg + (Cb m0β + 3 * Cg) * eH) * p.N := by
      have h1 : 8 * G * (2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
          (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1)) ≤
          8 * G * (2 * CrM * (LF + 1) * (p.N * G * LF * A₀) * ((m0β : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hCrj (by norm_num)) homL1' homL1 h2CrM0)
          hnuA (mul_nonneg (mul_nonneg hnu0 hLF0) hA₀0) (mul_nonneg h2CrM0 hLF10)) hj1 hj10
          (mul_nonneg (mul_nonneg h2CrM0 hLF10)
            (mul_nonneg (mul_nonneg (mul_nonneg hNpos.le hG0) hLF0) hA₀0))) h8G0
      have h2 : 0 ≤ 8 * G * (2 * CrM * (LF + 1) * (p.N * G * LF * A₀) * ((m0β : ℝ) + 1)) :=
        mul_nonneg h8G0 (mul_nonneg
          (mul_nonneg (mul_nonneg h2CrM0 hLF10)
            (mul_nonneg (mul_nonneg (mul_nonneg hNpos.le hG0) hLF0) hA₀0)) (by positivity))
      have hGG : G * G = Real.log p.N ^ Cg * Real.log p.N ^ Cg := by
        rw [hGdef]; unfold LayerParams.gauge; rfl
      calc _ ≤ (8 * G * (2 * CrM * (LF + 1) * (p.N * G * LF * A₀) * ((m0β : ℝ) + 1))) * S ^
            eH := mul_le_mul h1 hSe (pow_nonneg hS0 _) h2
        _ = (8 * (2 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
            (Real.log p.N ^ CpS * (G * G) * Real.log p.N ^ ((Cb m0β + 3 * Cg) * eH)) * p.N := by
              rw [hSpow eH, hA₀]; ring
        _ = _ := by rw [hGG, Real.rpow_add hlog0, Real.rpow_add hlog0, Real.rpow_add hlog0]; ring
  have hAω : (8 * (2 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
      Real.log p.N ^ (CpS + Cg + Cg + (Cb m0β + 3 * Cg) * eH) ≤ p.N ^ (7 / 4 : ℝ) / 4 := by
    have := hN7'; rw [hAOm] at this; linarith only [this]
  have eω : p.N ^ (7 / 4 : ℝ) / 4 * p.N * (L ^ j' * p.N ^ (-(3 : ℝ))) =
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    rw [show -(1 / 4 : ℝ) = 7 / 4 + 1 + -(3 : ℝ) by norm_num, Real.rpow_add hNpos,
        Real.rpow_add hNpos, Real.rpow_one]; ring
  have hωtail : 8 * G * (2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
      (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1) *
          S ^ (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ))) ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4 := by
    calc 8 * G * (2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
        (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1) *
          S ^ (m + 2 * j') * L ^ j' * p.N ^ (-(3 : ℝ)))
        = (8 * G * (2 * Cr (j' + m) * (((Ftilde Pr p R Nprev p.M).om.L : ℝ) + 1) *
          (B.nu κ p.N * LF * A₀) * ((j' : ℝ) + 1)) * S ^ (m + 2 * j')) *
            (L ^ j' * p.N ^ (-(3 : ℝ))) := by ring
      _ ≤ ((8 * (2 * CrM * (LF + 1) * (CpS * LF) * ((m0β : ℝ) + 1))) * (ASH * Cb m0β) ^ eH *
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
  have hθ1 := time_rates_force_ends_aux_arithH_of_exp p.N L S p.β (|envScale p R p.M t|)
      A₀ (Cr (j' + m))
    ((Ftilde Pr p R Nprev p.M).th.L : ℝ) (G ^ 2) p.gammaStar K.P 2 (2 * p.β * ((p.M : ℝ) - 1))
      (3 * p.β) j' m p.m0 hN1 hL1 hS1 (by rw [hp]; exact hβ0.le)
    (by rw [hp]; exact hβ80) (abs_nonneg _) hA₀0 (le_trans zero_le_one (hCr1 _)) (Nat.cast_nonneg _)
      (by positivity) hγ0.le hjm
    ((mul_le_mul_of_nonneg_right hthL1 hG21').trans hSa)
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthL1 (by norm_num)) hγ0.le)
      hG21').trans hSb) hBTD.P2_le L' hL'L hSc (by norm_num) hexpo' hesb
  have hω1 := time_rates_force_ends_aux_arithH_of_exp p.N L S p.β (|envScale p R p.M t|)
      (B.nu κ p.N * LF * A₀) (Cr (j' + m))
    ((Ftilde Pr p R Nprev p.M).om.L : ℝ) (G ^ 2) p.gammaStar K.P 2 (2 * p.β * ((p.M : ℝ) - 1))
      (3 * p.β) j' m p.m0 hN1 hL1 hS1 (by rw [hp]; exact hβ0.le)
    (by rw [hp]; exact hβ80) (abs_nonneg _) (mul_nonneg (mul_nonneg hnu0 hLF0) hA₀0)
      (le_trans zero_le_one (hCr1 _)) (Nat.cast_nonneg _) (by positivity) hγ0.le hjm
    ((mul_le_mul_of_nonneg_right homL1' hG21').trans hSa)
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left homL1' (by norm_num)) hγ0.le)
      hG21').trans hSb) hBTD.P2_le L' hL'L hSc (by norm_num) hexpo' hesb
  have hω2 := mul_le_mul_of_nonneg_left hω1 h8G0
  have hRP := hreal p hp hN₂ R K Nprev hG hS hA jr L hBjr (G ^ 2) hMX (Ftilde Pr p R Nprev p.M) m0β
      (p.N ^ (2 * p.β)) aθ
    (fun i t' ↦ B.nu κ p.N * LF * aθ i t') hN2b hN2bN haθ0 haω0 hFs hrows hFsupp j'
      (by omega) m hmle t ht
  obtain ⟨hθb, hωb⟩ := hRP
  have hθfin : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4) := by
    refine hθb.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [haθ]
    exact hθ1.trans hθtail
  have hωb' : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal Xω := by
    refine hωb.trans (le_of_eq ?_)
    rw [hXω]; simp only [haθ]
    congr 1; congr 1
    exact Finset.sum_congr rfl (fun a _ ↦ by ring)
  have hcnF : Analysis.cn m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) ≤ Xω :=
    (Analysis.cnorm_le_ofReal_iff (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hωb') hXω0).1 hωb'
  have hωfin :
      velCnorm m (biotSavart (fun x ↦
        iteratedDerivWithin j' (fun s ↦
          Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t)) ≤
      ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 4) := by
    refine hvel.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 4 * (2 * (p.gammaStar * p.ell)) * Analysis.cn m _ ≤ 8 * G * Xω :=
      (mul_le_mul hγℓG hcnF (Analysis.cn_nonneg _ _) h8GX).trans (le_of_eq (by ring))
    refine h1.trans ?_
    rw [hXω]
    exact hω2.trans hωtail
  exact (add_le_add hθfin hωfin).trans (le_of_eq hhalf)

/-- Time rows of the two end terms of the layer force. Above a threshold, under the hypotheses of
Lemma 4.8 and background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`
and every time of the stage, the `j'`-th time derivative of the insertion force, the good force of
piece 0, is at most `L^j' N^(-1/4)` in `C^(m₀ - j')` plus velocity norm, and that of the error
passed on by the last piece is at most `L^j' N^(-1/4) / 2`. -/
theorem time_rates_force_ends (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ FgoodTh Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) +
            velCnorm (p.m0 - j')
              (biotSavart (fun x ↦ iteratedDerivWithin j' (fun s ↦
                FgoodOm Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ))) ∧
        Analysis.cnorm (p.m0 - j')
            (fun x ↦ iteratedDerivWithin j' (fun s ↦
              Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) +
            velCnorm (p.m0 - j')
              (biotSavart (fun x ↦ iteratedDerivWithin j'
                (fun s ↦ Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  obtain ⟨NA, hNA⟩ := time_rates_force_ends_aux_itemA Pr β Cg
  obtain ⟨NH, hNH⟩ := time_rates_force_ends_aux_itemH Pr β Cg
  refine ⟨max NA NH,
      fun p hp hN κ B R K Nprev hG hS hGlob hA hP hramp3 hburn j L hBTD hNL j' hj' hjm0 t ht ↦
      ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hNA p hp (le_trans (le_max_left _ _) hN) R K Nprev hG hS hGlob hA hP hramp3
        hburn j L hBTD hNL j' hj' hjm0 t ht
    have hNpos : 0 < p.N := p.N_pos
    have hq : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 := by
      have : 0 ≤ L := le_trans (le_trans zero_le_one K.P_one) hBTD.P_le
      positivity
    calc _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) +
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ))) := by
        rw [← ENNReal.ofReal_add hq hq]; ring_nf
  · exact hNH p hp (le_trans (le_max_right _ _) hN) R K Nprev hG hS hGlob hA hP hramp3 hburn j L
        hBTD hNL j' hj' hjm0 t ht

end Layer
end BoussinesqBlowup
