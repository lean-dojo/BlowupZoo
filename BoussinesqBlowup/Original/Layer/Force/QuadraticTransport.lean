/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation

public import BoussinesqBlowup.Original.Layer.Force.QuadraticTransport.Quadratic

/-!
# The transport and last piece terms

Parts (f) and (h) of Lemma 4.8: the transport term (`cnorm_transport_term_le`) and the error passed
on by the last piece, which is at most `N ^ (-1)` (`cnorm_last_error_le`), with the temperature and
vorticity bounds of that error (`cnorm_last_error_temperature_le`,
`velCnorm_last_error_vorticity_le`). The quadratic terms and the Taylor remainder on a ball are in
`BoussinesqBlowup.Layer.Force.QuadraticTransport.Quadratic`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- Core of Lemma 4.8(f). Above a threshold, the transport terms `FgTh_transport` and
`FgOm_transport` of piece `1 ≤ j ≤ M` are at most `A (log N) ^ e N ^ (-2 - 4β)` in `C^m₀`, and the
vorticity term is smooth and supported in the ball of radius `γ* ℓ`. -/
private theorem transport_term_smooth_bound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) ∧
        ContDiff ℝ ∞ (Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t) ∧
        tsupport (Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨CT, hCT0, hCT⟩ := taylor_rem_ball Mβ
  obtain ⟨N₁, htar⟩ := exists_piece_cnorm_targets Pr β Cg
  choose T hT1 hT using fun n : ℕ ↦ htar n Mβ
  set Ts : ℝ := ∑ n ∈ Finset.range (k + 2), T n with hTsdef
  have hTn : ∀ n ≤ k + 1, T n ≤ Ts := fun n hn ↦ by
    rw [hTsdef]
    exact Finset.single_le_sum (f := T) (fun i _ ↦ zero_le_one.trans (hT1 i))
      (Finset.mem_range.mpr (by omega))
  have hTs1 : 1 ≤ Ts := (hT1 0).trans (hTn 0 (by omega))
  have hTs0 : 0 ≤ Ts := by linarith
  obtain ⟨N₂, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₃, hN₃⟩ := polylog_absorb 2 Cg (2 * β) (by linarith)
  have hexpo := m0_add_one_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ + 1 := by
    have : (k : ℝ) ≤ (Mβ : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  set A : ℝ := 2 * 2 ^ k * CT * (((k : ℝ) + 1) * Ts) * 2 ^ (Mβ + 1) with hAdef
  refine ⟨max (max N₁ N₂) N₃, A, Cg * (2 * Mβ + 3) + Ts, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hPH := hph p hp hN₂ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1 : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := h1
  have hL1 : 1 ≤ (2 * ℓ')⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN : (2 * ℓ')⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  set Fθ := Pres2.realTh R.X p.N (piece Pr p R Nprev j) t
  set Fω := Pres2.realOm R.X p.N (piece Pr p R Nprev j) t
  set Tc : Fin 2 → R2 → ℝ := fun i x ↦ B.U t x i - B.PMU p.M t x i with hTc
  set KT : ℝ := CT * K.P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) with hKT
  have hKT0 : 0 ≤ KT := by positivity
  set Gz : ℝ := Ts * Real.log p.N ^ Ts * p.N ^ β with hGz
  have hGz0 : 0 ≤ Gz := by positivity
  set X : ℝ := 2 ^ k * KT * (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hrem : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (Tc i) ∧
      ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (Tc i) y| ≤ KT * ((2 * ℓ')⁻¹) ^ v.length := by
    intro i
    have e1 : Tc i = fun x ↦ B.U t x i - Analysis.taylorTrunc Mβ (fun z ↦ B.U t z i) x := by
      funext x; simp only [hTc, PMU_apply_eq_taylorTrunc, hM]
    rw [e1, hKT]
    exact velocity_taylor_remainder_ball_le Mβ CT hCT0 hCT p R K hS hM t ht i ℓ' hℓpos h2ℓ k hkM
  obtain ⟨⟨hFθs, hFθsupp, -⟩, ⟨hFωs, hFωsupp, -⟩, -, -⟩ :=
    hT 0 p hp hN₁ R K Nprev hG hS hA j hj hjMβ t ht
  have hFbθ : ∀ n ≤ k + 1, Analysis.cn n Fθ ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨⟨-, -, hb⟩, -, -, -⟩ := hT n p hp hN₁ R K Nprev hG hS hA j hj hjMβ t ht
    have hT0 : 0 ≤ T n := zero_le_one.trans (hT1 n)
    have h0 : 0 ≤ T n * Real.log p.N ^ T n * (p.N ^ (-1 + p.β) * p.N ^ (n : ℝ)) := by positivity
    refine (cn_le_of_cnorm_le h0 hb).trans ?_
    rw [hp, Real.rpow_natCast, hGz]
    have h1 : T n ≤ Ts := hTn n hn
    have h2 : Real.log p.N ^ T n ≤ Real.log p.N ^ Ts := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : p.N ^ (-1 + β) ≤ p.N ^ β := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc T n * Real.log p.N ^ T n * (p.N ^ (-1 + β) * p.N ^ n)
        ≤ Ts * Real.log p.N ^ Ts * (p.N ^ β * p.N ^ n) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) hTs0)
            (mul_le_mul_of_nonneg_right h3 (by positivity))
            (by positivity) (by positivity)
      _ = Ts * Real.log p.N ^ Ts * p.N ^ β * p.N ^ n := by ring
  have hFbω : ∀ n ≤ k + 1, Analysis.cn n Fω ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨-, ⟨-, -, hb⟩, -, -⟩ := hT n p hp hN₁ R K Nprev hG hS hA j hj hjMβ t ht
    have hT0 : 0 ≤ T n := zero_le_one.trans (hT1 n)
    have h0 : 0 ≤ T n * Real.log p.N ^ T n * p.N ^ (p.β + (n : ℝ)) := by positivity
    refine (cn_le_of_cnorm_le h0 hb).trans ?_
    rw [hp, Real.rpow_add hNpos, Real.rpow_natCast, hGz]
    have h1 : T n ≤ Ts := hTn n hn
    have h2 : Real.log p.N ^ T n ≤ Real.log p.N ^ Ts := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc T n * Real.log p.N ^ T n * (p.N ^ β * p.N ^ n)
        ≤ Ts * Real.log p.N ^ Ts * (p.N ^ β * p.N ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hTs0) (by positivity)
      _ = Ts * Real.log p.N ^ Ts * p.N ^ β * p.N ^ n := by ring
  have hprodθ : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ Tc i x * pd i Fθ x) ∧
      tsupport (fun x ↦ Tc i x * pd i Fθ x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ Tc i x * pd i Fθ x) ≤ ENNReal.ofReal X := fun i ↦
    cnorm_mul_pd_envelope_le k Fθ (Tc i) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N hFθs hFθsupp
      (hrem i).1 hKT0 hL1 hLN
      hGz0 (hrem i).2 hFbθ i
  have hprodω : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ Tc i x * pd i Fω x) ∧
      tsupport (fun x ↦ Tc i x * pd i Fω x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm k (fun x ↦ Tc i x * pd i Fω x) ≤ ENNReal.ofReal X := fun i ↦
    cnorm_mul_pd_envelope_le k Fω (Tc i) ℓ' KT ((2 * ℓ')⁻¹) Gz p.N hFωs hFωsupp
      (hrem i).1 hKT0 hL1 hLN
      hGz0 (hrem i).2 hFbω i
  have hfunθ : Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev j) j t =
      fun x ↦ Tc 0 x * pd 0 Fθ x + Tc 1 x * pd 1 Fθ x := by rfl
  have hfunω : Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t =
      fun x ↦ Tc 0 x * pd 0 Fω x + Tc 1 x * pd 1 Fω x := by rfl
  have h2X : 2 * X ≤ A * Real.log p.N ^ (Cg * (2 * Mβ + 3) + Ts) * p.N ^ (-2 - 4 * β) := by
    have harith := transport_term_arith k Mβ p.N (p.gauge Cg) β Cg CT K.P p.gammaStar Ts
        Gz (Real.log p.N)
      hN1 hGdef hlog1 hCT0 hP1 hPG hγs hγG hTs0 hGz0 (le_of_eq (by rw [hGz])) hβ0 hexpo
    calc 2 * X = 2 * (2 ^ k *
        (CT * K.P ^ (Mβ + 2) * (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ (Mβ + 1)) *
          (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1)))) := by rw [hX, hKT, hℓ'def, hell]
      _ ≤ _ := harith
      _ = _ := by rw [hAdef]
  have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (k : ℕ∞) f := fun hf ↦
    hf.of_le (by exact_mod_cast le_top)
  rw [hm0, hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfunθ]
    refine (Analysis.cnorm_add_le (hcast (hprodθ 0).1) (hcast (hprodθ 1).1)).trans ?_
    refine (add_le_add (hprodθ 0).2.2 (hprodθ 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X
  · rw [hfunω]; exact (hprodω 0).1.add (hprodω 1).1
  · rw [hfunω]
    exact (tsupport_add (fun x ↦ Tc 0 x * pd 0 Fω x) (fun x ↦ Tc 1 x * pd 1 Fω x)).trans
      (Set.union_subset (hprodω 0).2.1 (hprodω 1).2.1)
  · rw [hfunω]
    refine (Analysis.cnorm_add_le (hcast (hprodω 0).1) (hcast (hprodω 1).1)).trans ?_
    refine (add_le_add (hprodω 0).2.2 (hprodω 1).2.2).trans ?_
    rw [← ENNReal.ofReal_add hX0 hX0, ← two_mul]
    exact ENNReal.ofReal_le_ofReal h2X

/-- Lemma 4.8(f), the transport term. Above a threshold, for each piece `1 ≤ j ≤ M` the transport of
the piece by the part of the background velocity above its Taylor polynomial is at most `N ^ (-2)`
in `C^m₀`, and the vorticity term has velocity force norm at most `N ^ (-2)`. -/
theorem cnorm_transport_term_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnorm p.m0 (biotSavart (Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨N₀, A, e, hA0, hcore⟩ := transport_term_smooth_bound Pr β Cg
  obtain ⟨N₁, hN₁⟩ := polylog_absorb (4 * A) e (4 * β) (by linarith)
  obtain ⟨N₂, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨max (max N₀ N₁) N₂, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA hP j hj hjM t ht
  have hN₀ : N₀ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h4A := hN₁ p.N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN₂ : N₂ ≤ p.N := le_trans (le_max_right _ _) hN
  obtain ⟨hθ, hsm, hsupp, hω⟩ := hcore p hp hN₀ R K Nprev hG hS hA j hj hjM t ht
  have hPH := hph p hp hN₂ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  set X : ℝ := A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β) with hX
  have hX0 : 0 ≤ X := by positivity
  have h4X : 4 * X ≤ p.N ^ (-(2 : ℝ)) := by
    calc 4 * X = (4 * A * Real.log p.N ^ e) * p.N ^ (-2 - 4 * p.β) := by rw [hX]; ring
      _ ≤ p.N ^ (4 * β) * p.N ^ (-2 - 4 * p.β) := mul_le_mul_of_nonneg_right h4A (by positivity)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos, hp]; congr 1; ring
  constructor
  · exact hθ.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · have hℓpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
    have hℓ1 : p.gammaStar * p.ell ≤ 1 := hPH.ℓ'_le.trans (min_le_left _ _)
    refine (velCnorm_biotSavart_le _ hsm _ hℓpos hsupp p.m0 X hX0 hω).trans
        (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * (2 * (p.gammaStar * p.ell) * X) ≤ 2 * (2 * 1 * X) := by gcongr
      _ = 4 * X := by ring
      _ ≤ _ := h4X

/-- For `0 < β ≤ 1/80` and the orders of the layer, `m₀ + 3β - 2βM ≤ -2`. -/
theorem m0_add_three_beta_sub_le (β : ℝ) (hβ0 : 0 < β) (hβ80 : β ≤ 1 / 80) (m0 M : ℕ)
    (hm0 : m0 = Nat.floor (1 / (8 * β)) - 10) (hM : M = Nat.ceil (1 / β ^ 2)) :
    (m0 : ℝ) + 3 * β - 2 * β * M ≤ -2 := by
  linarith [m0_add_one_sub_le β hβ0 hβ80 m0 M hm0 hM]

/-- Above a threshold, the temperature of the error `Ftilde M` passed on by the last piece is at
most `A (log N) ^ a N ^ (-2)` in `C^m₀`. -/
private theorem cnorm_last_error_temperature_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-2 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hM1 : 1 ≤ Mβ := by cas
  set j : ℕ := Mβ + 1 with hjdef
  obtain ⟨N₁, h47⟩ := exists_srcBoundAt Pr β Cg
  obtain ⟨N₂, hsm⟩ := piece_smooth Pr β Cg
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨C45, hC45, e45, h45⟩ := cnorm_trig_modeSum_le k
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAt Pr p R Nprev C Mβ i t := fun i ↦ h47 i Mβ hM1
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ k, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ := ((2 : ℝ) ^ j + 1) * 2 * (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 * 2 ^ (j * k))))
    with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max (max N₁ N₂) N₃, A, Cg * e45 + Cs, hA0, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hFt : Ftilde Pr p R Nprev p.M = Ftilde Pr p R Nprev Mβ := congrArg (Ftilde Pr p R Nprev) hM
  obtain ⟨-, -, hLft, -, -, -, hz, -⟩ := piece_bands Pr p R Nprev Mβ hM1
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE : envScale p R Mβ t * p.N ^ (-(3 * p.β)) ≤
      2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := by
    unfold envScale
    have h1 : R.growth t * p.thetaSeed ≤ 2 * p.N ^ (-1 + p.β) := hgr
    have h2 : p.N ^ (-(2 * p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β)) ≤
        p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := by
      rw [← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      rw [hjdef]; push_cast; nlinarith [p.β_pos]
    calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β))
        = (R.growth t * p.thetaSeed) *
          (p.N ^ (-(2 * p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β))) := by
          linarith
      _ ≤ (2 * p.N ^ (-1 + p.β)) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  set P := Ftilde Pr p R Nprev Mβ
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) := fun l q ↦
    (hsm p hp hN₂ R K Nprev hG hS Mβ hM1 t ht l q).2.2.1.1
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll Mβ hM1 l q).2.2.1.trans hseed
  have hgenv : ∀ i ≤ k, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cn i (P.th.g l q t) ≤ Cs * Real.log p.N ^ Cs *
        (envScale p R Mβ t * p.N ^ (-(3 * p.β))) * p.N ^ (2 * p.β * i) := by
    intro i hi l q
    have h := (hCenv i p hp hN₁ R K Nprev hG hS hA t ht l q).1
    have henv0 : 0 ≤ envScale p R Mβ t := by
      unfold envScale
      have : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; positivity
      positivity
    have hrhs0 : 0 ≤ Cs * Real.log p.N ^ Cs * (envScale p R Mβ t * p.N ^ (-(3 * p.β))) *
        p.N ^ (2 * p.β * i) := by positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hle : Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t * lamPow p i *
        p.N ^ (-(3 * p.β)) ≤
        Cs * Real.log p.N ^ Cs * (envScale p R Mβ t * p.N ^ (-(3 * p.β))) * p.N ^
          (2 * p.β * i) := by
      unfold lamPow
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC henv0)
        (mul_nonneg (Real.rpow_nonneg hNpos.le (2 * p.β * i))
          (Real.rpow_nonneg hNpos.le (-(3 * p.β))))
      calc Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t * p.N ^ (2 * p.β * ↑i) *
            p.N ^ (-(3 * p.β))
          = Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t *
            (p.N ^ (2 * p.β * ↑i) * p.N ^ (-(3 * p.β))) :=
            by ring
        _ ≤ Cs * Real.log p.N ^ Cs * envScale p R Mβ t *
            (p.N ^ (2 * p.β * ↑i) * p.N ^ (-(3 * p.β))) :=
            this
        _ = _ := by ring
    by_cases htop : Analysis.cnorm i (P.th.g l q t) = ⊤
    · have : ENNReal.ofReal (Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t * lamPow p i *
          p.N ^ (-(3 * p.β))) = ⊤ := eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  set Sc : ℝ := 2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) with hSc
  set T : ℝ := C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ))))
  have hT0 : 0 ≤ T := by positivity
  have hstep3 : Analysis.cnorm k (Pres2.realTh R.X p.N P t) ≤
      ENNReal.ofReal (((P.th.L : ℝ) + 1) * (2 * T)) := by
    refine (h45 R.X p.M p.gammaStar K.CX _ t hPH p.N hN1 P.th.L (fun l q ↦ P.th.g l q t) T hT0 hgs
      (fun l _ q ↦ hgsupp l q) (fun q ↦ hz q t) fun l hl1 hlP q ↦ ?_).1
    have hlL : l ≤ 2 ^ j := by rw [hjdef]; omega
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
      have heach : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
            Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact piece_size_th_aux_arith p.N p.β k i j l _ _ Cs (Real.log p.N ^ Cs) hN1 hβ2 hik
          hlL hE hCs0 (Real.rpow_nonneg hlog0 _) (hgenv i hik l q)
      calc ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1),
              Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)) :=
            Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hgauge := piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0
      K.CX_pos.le hG.gammaStar hG.CX
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    calc C45 * (p.gammaStar + K.CX) ^ e45 *
          ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
        ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) hsum hs0 (by positivity)
      _ = T := rfl
  rw [hFt, hm0]
  refine hstep3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (P.th.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.th.L : ℝ) ≤ (2 : ℝ) ^ j := by rw [hjdef]; exact_mod_cast hLft
    linarith
  have hlogs : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs = Real.log p.N ^ (Cg * e45 + Cs) := by
    cas
  have hexpo := m0_add_three_beta_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hNk : Sc * p.N ^ (k : ℝ) ≤ 2 * p.N ^ (-2 : ℝ) := by
    rw [hSc, mul_assoc, mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
    rw [hjdef, hp]; push_cast; linarith [hexpo, hβ0]
  calc ((P.th.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ j + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = ((2 : ℝ) ^ j + 1) * 2 * (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 ^ (j * k)))) *
          (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) * (Sc * p.N ^ (k : ℝ)) := by linarith
    _ ≤ ((2 : ℝ) ^ j + 1) * 2 * (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 ^ (j * k)))) *
          (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) * (2 * p.N ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hNk (by positivity)
    _ = A * Real.log p.N ^ (Cg * ↑e45 + Cs) * p.N ^ (-2 : ℝ) := by rw [hlogs, hAdef]; ring

/-- Above a threshold, the vorticity of the error `Ftilde M` passed on by the last piece has
velocity force norm at most `A (log N) ^ a N ^ (-2)`. -/
private theorem velCnorm_last_error_vorticity_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ t ∈ Icc B.tIn B.τ,
        velCnorm p.m0 (biotSavart (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-2 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  by_cases hPT : PotentialTheoryR2
  swap
  · exact ⟨0, 0, 0, le_rfl, fun p _ _ κ B R K Nprev _ _ _ hP ↦ absurd hP hPT⟩
  have hM1 : 1 ≤ Mβ := by cas
  set j : ℕ := Mβ + 1 with hjdef
  set imax : ℕ := k + 2 * Mβ + 2
  obtain ⟨N₁, h47⟩ := exists_srcBoundAt Pr β Cg
  obtain ⟨N₂, hsm⟩ := piece_smooth Pr β Cg
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Cv, hCv, ev, hvel⟩ := exists_velCnorm_biotSavart_packet_le k Mβ
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAt Pr p R Nprev C Mβ i t := fun i ↦ h47 i Mβ hM1
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (imax + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (imax + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ imax, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (imax + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ := ((2 : ℝ) ^ j + 1) * 2 *
      (Cv * 2 ^ ev * ((2 : ℝ) ^ j * Cs) * ((1 + 2 ^ k) * 2 ^ (j * k)) * 2) with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max (max N₁ N₂) N₃, A, Cg * ev + Cg + Cs, hA0, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA hP t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hFt : Ftilde Pr p R Nprev p.M = Ftilde Pr p R Nprev Mβ := congrArg (Ftilde Pr p R Nprev) hM
  obtain ⟨-, -, -, hLft, -, -, -, hz⟩ := piece_bands Pr p R Nprev Mβ hM1
  obtain ⟨hnu0, hnuG⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hCX0 := K.CX_pos
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have henv0 : 0 ≤ envScale p R Mβ t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; positivity
    positivity
  set E : ℝ := envScale p R Mβ t * p.N ^ (-(3 * p.β)) with hEdef
  set Sc : ℝ := 2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) with hSc
  have hE : E ≤ Sc := by
    rw [hEdef, hSc]; unfold envScale
    have h1 : R.growth t * p.thetaSeed ≤ 2 * p.N ^ (-1 + p.β) := hgr
    have h2 : p.N ^ (-(2 * p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β)) ≤
        p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := by
      rw [← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      rw [hjdef]; push_cast; nlinarith [p.β_pos]
    calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β))
        = (R.growth t * p.thetaSeed) *
          (p.N ^ (-(2 * p.β * ((Mβ : ℝ) - 1))) * p.N ^ (-(3 * p.β))) := by
          linarith
      _ ≤ (2 * p.N ^ (-1 + p.β)) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  set P := Ftilde Pr p R Nprev Mβ
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) := fun l q ↦
    (hsm p hp hN₂ R K Nprev hG hS Mβ hM1 t ht l q).2.2.2.1
  have hgc : ∀ (l : ℕ) (q : Fin 2), HasCompactSupport (P.om.g l q t) := fun l q ↦
    (hsm p hp hN₂ R K Nprev hG hS Mβ hM1 t ht l q).2.2.2.2
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll Mβ hM1 l q).2.2.2.trans hseed
  have hgenv : ∀ i ≤ imax, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cn i (P.om.g l q t) ≤ B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * E) * p.N ^
        (2 * p.β * i) := by
    intro i hi l q
    have h := (hCenv i p hp hN₁ R K Nprev hG hS hA t ht l q).2
    have hνl : 0 ≤ B.nu κ p.N * l := by positivity
    have hrhs0 : 0 ≤ B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * E) * p.N ^ (2 * p.β * i) := by
      positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hle : B.nu κ p.N * l *
        (Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t * lamPow p i * p.N ^ (-(3 * p.β))) ≤
        B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * E) * p.N ^ (2 * p.β * i) := by
      unfold lamPow; rw [hEdef]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC henv0)
        (mul_nonneg (Real.rpow_nonneg hNpos.le (2 * p.β * i))
          (Real.rpow_nonneg hNpos.le (-(3 * p.β))))
      calc B.nu κ p.N * l *
            (Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t * p.N ^
              (2 * p.β * ↑i) * p.N ^ (-(3 * p.β)))
          = B.nu κ p.N * l * (Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t *
              (p.N ^ (2 * p.β * ↑i) * p.N ^ (-(3 * p.β)))) := by ring
        _ ≤ B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R Mβ t *
              (p.N ^ (2 * p.β * ↑i) * p.N ^ (-(3 * p.β)))) := mul_le_mul_of_nonneg_left this hνl
        _ = _ := by ring
    by_cases htop : Analysis.cnorm i (P.om.g l q t) = ⊤
    · have : ENNReal.ofReal (B.nu κ p.N * l * (Cenv i * Real.log p.N ^ Cenv i * envScale p R Mβ t *
          lamPow p i * p.N ^ (-(3 * p.β)))) = ⊤ := eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  have hphase : ∀ (l : ℕ) (q : Fin 2) (x : R2),
      Pres2.phase R.X p.N l q t x = phaseΦ p.N l (R.X t) (Analysis.slotPhase q) x := by
    intro l q x; simp only [Pres2.phase, phaseΦ, phiL]; ring
  set pk : ℕ → Fin 2 → R2 → ℝ :=
    fun l q ↦ packet p.N l (R.X t) (Analysis.slotPhase q) (P.om.g l q t)
    with hpkdef
  have hpk_s : ∀ l q, ContDiff ℝ ∞ (pk l q) := fun l q ↦ by
    rw [hpkdef]; exact (hgs l q).mul
        (contDiff_sin_cos_phase (R.X t) p.M p.gammaStar K.CX _ hPH p.N l _).2
  have hpk_c : ∀ l q, HasCompactSupport (pk l q) := fun l q ↦ by
    rw [hpkdef]; exact (hgc l q).mul_right
  set Tω : ℝ := Cv * (2 ^ ev * Real.log p.N ^ (Cg * ev)) *
      ((p.N * p.gauge Cg) * (2 : ℝ) ^ j * (Cs * Real.log p.N ^ Cs * Sc)) *
      ((1 + 2 ^ k) * 2 ^ (j * k) * p.N ^ (k : ℝ)) with hTω
  have hTω0 : 0 ≤ Tω := by positivity
  have hterm : ∀ l ∈ Finset.range (P.om.L + 1), ∀ q : Fin 2,
      velCnorm k (biotSavart (pk l q)) ≤ ENNReal.ofReal Tω := by
    intro l hl q
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · subst hl0
      have h0 : pk 0 q = fun _ ↦ (0 : ℝ) := by
        funext x; rw [hpkdef]; change P.om.g 0 q t x * _ = 0; rw [hz q t]; simp
      rw [h0, biotSavart_zero]
      unfold velCnorm
      simp only [show (fun x : R2 ↦ ((fun _ : R2 ↦ (0 : R2)) x) 0) = fun _ ↦ (0 : ℝ) from rfl,
        show (fun x : R2 ↦ ((fun _ : R2 ↦ (0 : R2)) x) 1) = fun _ ↦ (0 : ℝ) from rfl,
        Analysis.cnorm_zero, add_zero]
      exact bot_le
    · have hl1 : 1 ≤ l := hlpos
      have hlL : l ≤ 2 ^ j := by have := Finset.mem_range.mp hl; rw [hjdef]; omega
      have hlR : (l : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hlL
      have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have hNl : 1 ≤ p.N * l := one_le_mul_of_one_le_of_one_le hN1 hl1R
      set G0 : ℝ := B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * E) with hG0
      have hG00 : 0 ≤ G0 := by positivity
      have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
      have hEnv : EnvHyp (P.om.g l q t) (p.gammaStar * p.ell) G0 (p.N ^ (2 * p.β))
          (p.N * l) imax := by
        refine ⟨hgs l q, hgsupp l q, hG00, hlam1, ?_, ?_, ?_⟩
        · calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_le])
            _ = p.N * 1 := by rw [Real.rpow_one, mul_one]
            _ ≤ p.N * l := by gcongr
        · unfold LayerParams.ell
          rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
            p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
          norm_num; exact hγs
        · intro i hi
          have htop : Analysis.cnorm i (P.om.g l q t) ≠ ⊤ :=
            (Analysis.cnorm_lt_top ((hgs l q).of_le (by exact_mod_cast le_top)) (hgc l q)).ne
          rw [Analysis.cnorm_le_ofReal_iff htop (by positivity), hG0, ← Real.rpow_natCast,
            ← Real.rpow_mul hNpos.le]
          exact hgenv i hi l q
      have h1 := hvel (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl1 _ _ _ hEnv
          (Analysis.slotPhase q)
      rw [hpkdef]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hbr : (p.N * l) ^ k / (p.N * l) + (2 * p.N * l) ^ k *
          (p.N ^ (2 * p.β) / (p.N * l)) ^ (Mβ + 1)
          ≤ (1 + 2 ^ k) * 2 ^ (j * k) * p.N ^ (k : ℝ) := by
        have hNl0 : 0 < p.N * l := by positivity
        have hr1 : p.N ^ (2 * p.β) / (p.N * l) ≤ 1 := (div_le_one hNl0).mpr hEnv.lam_le
        have hr0 : 0 ≤ p.N ^ (2 * p.β) / (p.N * l) := by positivity
        have hpowr : (p.N ^ (2 * p.β) / (p.N * l)) ^ (Mβ + 1) ≤ 1 := pow_le_one₀ hr0 hr1
        have hNlk : (p.N * l) ^ k ≤ 2 ^ (j * k) * p.N ^ (k : ℝ) := by
          calc (p.N * l) ^ k ≤ (p.N * 2 ^ j) ^ k :=
                pow_le_pow_left₀ hNl0.le (mul_le_mul_of_nonneg_left hlR hNpos.le) k
            _ = 2 ^ (j * k) * p.N ^ (k : ℝ) := by rw [mul_pow, ← pow_mul, Real.rpow_natCast]; ring
        have t1 : (p.N * l) ^ k / (p.N * l) ≤ (p.N * l) ^ k := div_le_self (by positivity) hNl
        have t2 : (2 * p.N * l) ^ k * (p.N ^ (2 * p.β) / (p.N * l)) ^ (Mβ + 1) ≤
            2 ^ k * (p.N * l) ^ k := by
          calc (2 * p.N * l) ^ k * (p.N ^ (2 * p.β) / (p.N * l)) ^ (Mβ + 1)
              ≤ (2 * p.N * l) ^ k * 1 := by gcongr
            _ = 2 ^ k * (p.N * l) ^ k := by
              rw [mul_one, show 2 * p.N * l = 2 * (p.N * l) by ring, mul_pow]
        calc (p.N * l) ^ k / (p.N * l) + (2 * p.N * l) ^ k *
              (p.N ^ (2 * p.β) / (p.N * l)) ^ (Mβ + 1)
            ≤ (p.N * l) ^ k + 2 ^ k * (p.N * l) ^ k := add_le_add t1 t2
          _ = (1 + 2 ^ k) * (p.N * l) ^ k := by ring
          _ ≤ (1 + 2 ^ k) * (2 ^ (j * k) * p.N ^ (k : ℝ)) := by gcongr
          _ = _ := by ring
      have hG0le : G0 ≤ (p.N * p.gauge Cg) * (2 : ℝ) ^ j * (Cs * Real.log p.N ^ Cs * Sc) := by
        rw [hG0]
        exact mul_le_mul (mul_le_mul hnuG hlR (Nat.cast_nonneg l) (by positivity))
          (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity) (by positivity)
      have hgauge := piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX ev hlog0
        (by linarith) hCX0.le hG.gammaStar hG.CX
      calc Cv * (p.gammaStar + K.CX) ^ ev * G0 *
            ((p.N * l) ^ k / (p.N * l) + (2 * p.N * l) ^ k *
              (p.N ^ (2 * p.β) / (p.N * l)) ^ (Mβ + 1))
          ≤ Cv * (2 ^ ev * Real.log p.N ^ (Cg * ev)) *
              ((p.N * p.gauge Cg) * (2 : ℝ) ^ j * (Cs * Real.log p.N ^ Cs * Sc)) *
              ((1 + 2 ^ k) * 2 ^ (j * k) * p.N ^ (k : ℝ)) := by
            apply mul_le_mul _ hbr (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hgauge hCv) hG0le hG00 (by positivity)
        _ = Tω := by rw [hTω]
  set F : ℕ → R2 → ℝ := fun l x ↦ pk l 0 x + pk l 1 x with hFdef
  have hF_s : ∀ l, ContDiff ℝ ∞ (F l) := fun l ↦ (hpk_s l 0).add (hpk_s l 1)
  have hF_c : ∀ l, HasCompactSupport (F l) := fun l ↦ (hpk_c l 0).add (hpk_c l 1)
  have hreal : Pres2.realOm R.X p.N P t = fun x ↦ ∑ l ∈ Finset.range (P.om.L + 1), F l x := by
    funext x
    unfold Pres2.realOm
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fin.sum_univ_two, hFdef, hpkdef]
    simp only [packet, hphase]
  obtain ⟨-, hbs_sum⟩ := biotSavart_sum_range F (P.om.L + 1) fun l _ ↦ ⟨hF_s l, hF_c l⟩
  have hbsF : ∀ l, biotSavart (F l) = fun x ↦
      biotSavart (pk l 0) x + biotSavart (pk l 1) x := fun l ↦
    biotSavart_add _ _ (hpk_s l 0) (hpk_c l 0) (hpk_s l 1) (hpk_c l 1)
  have hbspk_s : ∀ l q, ContDiff ℝ ∞ (biotSavart (pk l q)) := fun l q ↦
    biotSavart_contDiff hP _ (hpk_s l q) (hpk_c l q)
  have hbsF_s : ∀ l, ContDiff ℝ ∞ (biotSavart (F l)) := fun l ↦
    biotSavart_contDiff hP _ (hF_s l) (hF_c l)
  have hstep : velCnorm k (biotSavart (Pres2.realOm R.X p.N P t)) ≤
      ENNReal.ofReal (((P.om.L : ℝ) + 1) * (2 * Tω)) := by
    rw [hreal, hbs_sum]
    refine (velCnorm_sum_range_le k _ (P.om.L + 1) (fun l _ ↦ hbsF_s l)).trans ?_
    have heach : ∀ l ∈ Finset.range (P.om.L + 1),
        velCnorm k (biotSavart (F l)) ≤ ENNReal.ofReal (2 * Tω) := by
      intro l hl
      rw [hbsF l]
      calc velCnorm k (fun x ↦ biotSavart (pk l 0) x + biotSavart (pk l 1) x)
          ≤ velCnorm k (biotSavart (pk l 0)) + velCnorm k (biotSavart (pk l 1)) :=
            velCnorm_add_le k _ _ (hbspk_s l 0) (hbspk_s l 1)
        _ ≤ ENNReal.ofReal Tω + ENNReal.ofReal Tω := add_le_add (hterm l hl 0) (hterm l hl 1)
        _ = ENNReal.ofReal (2 * Tω) := by rw [← ENNReal.ofReal_add hTω0 hTω0, two_mul]
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast; ring_nf
  rw [hFt, hm0]
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (P.om.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.om.L : ℝ) ≤ (2 : ℝ) ^ j := by rw [hjdef]; exact_mod_cast hLft
    linarith
  have hexpo := m0_add_three_beta_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hNk : p.N * Sc * p.N ^ (k : ℝ) ≤ 2 * p.N ^ (-2 : ℝ) := by
    rw [hSc]
    have e : p.N * (2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1)))) * p.N ^ (k : ℝ) =
        2 * (p.N ^ (1 : ℝ) * p.N ^ (-1 + p.β) * p.N ^
          (-(2 * p.β * ((j : ℝ) - 1))) * p.N ^ (k : ℝ)) := by
      cas
    rw [e, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by norm_num)
    rw [hjdef, hp]; push_cast; linarith [hexpo, hβ0]
  have hlogs : Real.log p.N ^ (Cg * ev) * p.gauge Cg * Real.log p.N ^ Cs =
      Real.log p.N ^ (Cg * ev + Cg + Cs) := by
    unfold LayerParams.gauge
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
  calc ((P.om.L : ℝ) + 1) * (2 * Tω) ≤ ((2 : ℝ) ^ j + 1) * (2 * Tω) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = ((2 : ℝ) ^ j + 1) * 2 * (Cv * 2 ^ ev * ((2 : ℝ) ^ j * Cs) * ((1 + 2 ^ k) * 2 ^ (j * k))) *
          (Real.log p.N ^ (Cg * ev) * p.gauge Cg * Real.log p.N ^ Cs) *
            (p.N * Sc * p.N ^ (k : ℝ)) := by
        linarith
    _ ≤ ((2 : ℝ) ^ j + 1) * 2 * (Cv * 2 ^ ev * ((2 : ℝ) ^ j * Cs) * ((1 + 2 ^ k) * 2 ^ (j * k))) *
          (Real.log p.N ^ (Cg * ev) * p.gauge Cg * Real.log p.N ^ Cs) * (2 * p.N ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hNk
        have : 0 ≤ p.gauge Cg := by linarith
        positivity
    _ = A * Real.log p.N ^ (Cg * ↑ev + Cg + Cs) * p.N ^ (-2 : ℝ) := by rw [hlogs, hAdef]; ring

/-- Lemma 4.8(h), the last error. Above a threshold, the error passed on by the last piece `M`,
which no further piece cancels, is at most `N ^ (-1)` in `C^m₀` plus velocity force norm at every
time of the stage. -/
theorem cnorm_last_error_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) +
            velCnorm p.m0 (biotSavart (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
  obtain ⟨Nθ, Aθ, aθ, hAθ0, hθ⟩ := cnorm_last_error_temperature_le Pr β Cg
  obtain ⟨Nω, Aω, aω, hAω0, hω⟩ := velCnorm_last_error_vorticity_le Pr β Cg
  obtain ⟨N₁, hN₁⟩ := polylog_absorb (Aθ + Aω) (max aθ aω) 1 one_pos
  refine ⟨max (max Nθ Nω) N₁, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA hP t ht
  have hNθ : Nθ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNω : Nω ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1' := hN₁ p.N (le_trans (le_max_right _ _) hN)
  have h1 := hθ p hp hNθ R K Nprev hG hS hA t ht
  have h2 := hω p hp hNω R K Nprev hG hS hA hP t ht
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hl1 : Real.log p.N ^ aθ ≤ Real.log p.N ^ (max aθ aω) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  have hl2 : Real.log p.N ^ aω ≤ Real.log p.N ^ (max aθ aω) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hQ0 : 0 ≤ p.N ^ (-2 : ℝ) := by positivity
  have hθ0 : 0 ≤ Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) := by positivity
  have hω0 : 0 ≤ Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ) := by positivity
  have hsum : Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) + Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ) ≤
      p.N ^ (-1 : ℝ) := by
    calc Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) + Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ)
        ≤ Aθ * Real.log p.N ^ (max aθ aω) * p.N ^ (-2 : ℝ) +
            Aω * Real.log p.N ^ (max aθ aω) * p.N ^ (-2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 hAθ0) hQ0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 hAω0) hQ0)
      _ = ((Aθ + Aω) * Real.log p.N ^ (max aθ aω)) * p.N ^ (-2 : ℝ) := by ring
      _ ≤ p.N ^ (1 : ℝ) * p.N ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hN1' hQ0
      _ = p.N ^ (-1 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  calc Analysis.cnorm p.m0 (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) +
        velCnorm p.m0 (biotSavart (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t))
      ≤ ENNReal.ofReal (Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ)) +
          ENNReal.ofReal (Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ)) := add_le_add h1 h2
    _ = ENNReal.ofReal (Aθ * Real.log p.N ^ aθ * p.N ^ (-2 : ℝ) +
          Aω * Real.log p.N ^ aω * p.N ^ (-2 : ℝ)) := (ENNReal.ofReal_add hθ0 hω0).symm
    _ ≤ ENNReal.ofReal (p.N ^ (-1 : ℝ)) := ENNReal.ofReal_le_ofReal hsum

end Layer
end BoussinesqBlowup
