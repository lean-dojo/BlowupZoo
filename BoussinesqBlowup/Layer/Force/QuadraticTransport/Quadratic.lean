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
import BoussinesqBlowup.Analysis.Taylor
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Layer.Force.InsertionLeak

/-!
# The quadratic terms and the Taylor remainder

Parts (b) and (c) of Lemma 4.8: the quadratic terms of the temperature and vorticity forces
(`cnorm_quad_temperature_le`, `cnorm_quad_vorticity_le`), with the Biot–Savart bound
`velCnorm_biotSavart_le_cn`. The Taylor remainder of a function on a ball is bounded by its higher
derivatives (`taylor_rem_ball`, `taylor_remainder_ball_le`). Also proves the smoothness and support
of the quadratic terms above a threshold (`contDiff_quad_terms`) and the product and arithmetic
bounds for the transport term (`cnorm_mul_pd_envelope_le`, `transport_term_arith`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- For `0 < β ≤ 1/80` the order `k = ⌊1/(8β)⌋ - 10` satisfies `k ≤ 1/(8β) - 10`. -/
theorem m0_le_inv_eight_beta_sub_ten (β : ℝ) (hβ0 : 0 < β) (hβ80 : β ≤ 1 / 80) (k : ℕ)
    (hk : k = Nat.floor (1 / (8 * β)) - 10) : (k : ℝ) ≤ 1 / (8 * β) - 10 := by
  have hx : 10 ≤ 1 / (8 * β) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  by_cases h10 : 10 ≤ Nat.floor (1 / (8 * β))
  · have : (k : ℝ) = (Nat.floor (1 / (8 * β)) : ℝ) - 10 := by
      rw [hk, Nat.cast_sub h10]; norm_num
    rw [this]
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 1 / (8 * β) by positivity)]
  · have : k = 0 := by rw [hk]; omega
    rw [this]; push_cast; linarith

/-- Arithmetic for the quadratic terms: the product bound of two pieces in `C^k`, with
`k ≤ 1/(8β) - 10`, is at most a gauge power times `N ^ (-7/4 - 16β)`. -/
theorem quadratic_term_arith (N G b Cq Cs sq E1 lgN β Cg c₁ c₂ : ℝ) (eq k Mβ L : ℕ) (Cp : ℝ)
    (hN : 1 ≤ N) (hb0 : 0 ≤ b) (hbG : b ≤ 2 * G) (hCq : 0 ≤ Cq) (hCs : 1 ≤ Cs)
    (hsq : 0 ≤ sq) (hE0 : 0 ≤ E1) (hE : E1 ≤ 2 * N ^ (-1 + β)) (hlg : 1 ≤ lgN)
    (hGdef : G = lgN ^ Cg)
    (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ Cs * lgN ^ Cs) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ * c₂ ≤ Mβ)
    (hβ : 0 < β) (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) :
    Cq * b ^ eq * ((N * sq * (c₁ * (Cp * E1))) * (c₂ * (Cp * E1)) * ((L : ℝ) + 1) ^ 3 / N *
      (N ^ (2 * β)) ^ (k + 1)) ≤
      (Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * (((L : ℝ) + 1) ^ 3 * 4)))) * lgN ^
        (Cg * eq + 2 * Cs) * sq *
        N ^ (-(7 / 4 : ℝ) - 16 * β) := by
  have hN0 : 0 < N := by linarith
  have hlg0 : 0 ≤ lgN := by linarith
  have hNpow : (E1 * E1) * (N ^ (2 * β)) ^ (k + 1) ≤ 4 * N ^ (-(7 / 4 : ℝ) - 16 * β) := by
    have hEE : E1 * E1 ≤ (2 * N ^ (-1 + β)) * (2 * N ^ (-1 + β)) :=
      mul_le_mul hE hE hE0 (by positivity)
    have hlam : (N ^ (2 * β)) ^ (k + 1) = N ^ (2 * β * ((k : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
    rw [hlam]
    calc E1 * E1 * N ^ (2 * β * ((k : ℝ) + 1))
        ≤ (2 * N ^ (-1 + β)) * (2 * N ^ (-1 + β)) * N ^ (2 * β * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hEE (by positivity)
      _ = 4 * (N ^ (-1 + β) * N ^ (-1 + β) * N ^ (2 * β * ((k : ℝ) + 1))) := by ring
      _ = 4 * N ^ ((-1 + β) + (-1 + β) + 2 * β * ((k : ℝ) + 1)) := by cas
      _ ≤ 4 * N ^ (-(7 / 4 : ℝ) - 16 * β) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN ?_) (by norm_num)
          have h2 : 2 * β * (k : ℝ) ≤ 1 / 4 - 20 * β := by
            have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * β)
            have e : 2 * β * (1 / (8 * β) - 10) = 1 / 4 - 20 * β := by field_simp; ring
            linarith
          nlinarith
  have hbpow : b ^ eq ≤ 2 ^ eq * lgN ^ (Cg * eq) := by
    calc b ^ eq ≤ (2 * G) ^ eq := pow_le_pow_left₀ hb0 hbG eq
      _ = 2 ^ eq * lgN ^ (Cg * eq) := by
          rw [mul_pow, hGdef, ← Real.rpow_natCast (lgN ^ Cg), ← Real.rpow_mul hlg0]
  have hCp2 : Cp * Cp ≤ Cs ^ 2 * lgN ^ (2 * Cs) := by
    calc Cp * Cp ≤ (Cs * lgN ^ Cs) * (Cs * lgN ^ Cs) := mul_le_mul hCp hCp hCp0 (by positivity)
      _ = Cs ^ 2 * (lgN ^ Cs * lgN ^ Cs) := by ring
      _ = Cs ^ 2 * lgN ^ (2 * Cs) := by rw [← Real.rpow_add (by linarith)]; ring_nf
  have e : Cq * b ^ eq * ((N * sq * (c₁ * (Cp * E1))) * (c₂ * (Cp * E1)) * ((L : ℝ) + 1) ^ 3 / N *
      (N ^ (2 * β)) ^ (k + 1)) =
      Cq * b ^ eq * (Cp * Cp) * (c₁ * c₂) * ((L : ℝ) + 1) ^ 3 * sq *
        ((E1 * E1) * (N ^ (2 * β)) ^ (k + 1)) *
        (N / N) := by ring
  rw [e, div_self hN0.ne', mul_one]
  calc Cq * b ^ eq * (Cp * Cp) * (c₁ * c₂) * ((L : ℝ) + 1) ^ 3 * sq * ((E1 * E1) *
      (N ^ (2 * β)) ^ (k + 1))
      ≤ Cq * (2 ^ eq * lgN ^ (Cg * eq)) * (Cs ^ 2 * lgN ^ (2 * Cs)) * (Mβ : ℝ) *
        ((L : ℝ) + 1) ^ 3 * sq *
          (4 * N ^ (-(7 / 4 : ℝ) - 16 * β)) := by
        gcongr
    _ = (Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * (((L : ℝ) + 1) ^ 3 * 4)))) *
        (lgN ^ (Cg * eq) * lgN ^ (2 * Cs)) * sq *
          N ^ (-(7 / 4 : ℝ) - 16 * β) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith)]

/-- `PhaseHyp` transported along an equality of degrees `M = M'`. -/
theorem phaseHyp_cast {M M' : ℕ} (hM : M = M') (X : R2 → ℝ) {γ CX ℓ' : ℝ}
    (h : PhaseHyp X M γ CX ℓ') : PhaseHyp X M' γ CX ℓ' := by grind

/-- Every coefficient of the truncated piece family vanishes outside the transported seed. -/
private theorem pieceFam_eq_zero_off_seedSupp (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (hS : S4Hyp R p K)
    (j : ℕ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (pieceFam Pr p R Nprev j i).th.g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
        (pieceFam Pr p R Nprev j i).om.g l sl t x = 0) := by
  obtain ⟨hsuppAll, -⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hstab := pieceFam_stable Pr p R Nprev j
  intro i
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have : pieceFam Pr p R Nprev j 0 = Pres2.zero := (hstab 0).1 (Nat.zero_le _)
    rw [this]; exact ⟨pres_zero_eq_zero_off t _, pres_zero_eq_zero_off t _⟩
  rcases le_or_gt i j with hij | hij
  · have : pieceFam Pr p R Nprev j i = piece Pr p R Nprev i := (hstab i).1 hij
    rw [this]
    constructor
    · intro l sl x hx
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hsuppAll i hpos l sl).1 h)
    · intro l sl x hx
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hsuppAll i hpos l sl).2.1 h)
  · have : pieceFam Pr p R Nprev j i = Pres2.zero := (hstab i).2 hij
    rw [this]; exact ⟨pres_zero_eq_zero_off t _, pres_zero_eq_zero_off t _⟩

/-- Core of Lemma 4.8(b). Above a threshold, the quadratic temperature term `FgTh_quad` of piece
`1 ≤ j ≤ M` is smooth, supported in the ball of radius `γ* ℓ`, and at most
`A (log N) ^ a √(κ/Aflat) N ^ (-7/4 - 16β)` in `C^m₀`. -/
private theorem quad_temperature_smooth_bound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ContDiff ℝ ∞ (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ∧
        tsupport (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * Real.sqrt (κ / B.Aflat) * p.N ^
            (-(7 / 4 : ℝ) - 16 * p.β)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set mtop : ℕ := k + 2 * Mβ + 2
  set L : ℕ := 2 ^ Mβ
  obtain ⟨Cq, hCq, eq, hquad⟩ := exists_cnorm_quad_pres_le k Mβ L
  obtain ⟨N₁, hup⟩ := exists_envBoundUpTo_uniform Pr β Cg
  obtain ⟨Cs, hCs1, hC₀⟩ := hup Mβ mtop
  obtain ⟨N₂, hsumE⟩ := sumTo_envHyp Pr β Cg
  obtain ⟨N₃, hEH⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N₄, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  set A1 : ℝ := Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * (((L : ℝ) + 1) ^ 3 * 4)))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), 2 * A1, Cg * eq + 2 * Cs, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hEnv := hC₀ p hp hN₁ R K Nprev hG hS hA j hj hjMβ
  have hPH := hph p hp hN₄ R K Nprev hG hS t ht
  have hPH' : PhaseHyp (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    phaseHyp_cast hM (R.X t) hPH
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXG : K.CX ≤ p.gauge Cg := hG.CX
  have hCX0 := K.CX_pos
  have hb0 : 0 ≤ p.gammaStar + K.CX := by linarith
  have hbG : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith
  set sq : ℝ := Real.sqrt (κ / B.Aflat)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := rfl
  set Cp : ℝ := max 0 (Cs * Real.log p.N ^ Cs)
  have hCp0 : 0 ≤ Cp := le_max_left _ _
  have hCpCs : Cp ≤ Cs * Real.log p.N ^ Cs :=
    max_le (mul_nonneg (zero_le_one.trans hCs1) (Real.rpow_nonneg (by linarith) _)) le_rfl
  set E1 : ℝ := envScale p R 1 t with hE1def
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := (envScale_le_envScale_one p R t hgr0 hN1 1 le_rfl).1
  have hE1 : E1 ≤ 2 * p.N ^ (-1 + p.β) := by
    rw [hE1def]; unfold envScale
    have : p.N ^ (-(2 * p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [this, mul_one]; exact hgr
  have hk := m0_le_inv_eight_beta_sub_ten β hβ0 hβ80 k hkdef
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := rfl
  obtain ⟨hLth_j, hLom_j, -, -, hzth_j, hzom_j, -⟩ := piece_bands Pr p R Nprev j hj
  have hpow : (2 : ℕ) ^ j ≤ L := Nat.pow_le_pow_right (by norm_num) hjMβ
  have hPjE : ∀ (l : ℕ), 1 ≤ l → ∀ s : Fin 2,
      EnvHyp ((piece Pr p R Nprev j).om.g l s t) (p.gammaStar * p.ell)
        ((p.N * sq * (1 * (Cp * E1))) * l)
        (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
      EnvHyp ((piece Pr p R Nprev j).th.g l s t) (p.gammaStar * p.ell) (1 * (Cp * E1))
        (p.N ^ (2 * p.β)) (p.N * l) mtop := by
    intro l hl s
    obtain ⟨hth, hom⟩ := hEH p hp hN₃ R K Nprev hG hS Cs j mtop hEnv j hj le_rfl t ht l hl s
    obtain ⟨hEj0, hEj⟩ := envScale_le_envScale_one p R t hgr0 hN1 j hj
    have h1 : max 0 (Cs * Real.log p.N ^ Cs * envScale p R j t) ≤ 1 * (Cp * E1) := by
      rw [one_mul]
      refine max_le (by positivity) ?_
      calc Cs * Real.log p.N ^ Cs * envScale p R j t ≤ Cp * envScale p R j t :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hEj0
        _ ≤ Cp * E1 := mul_le_mul_of_nonneg_left hEj hCp0
    have h2 : max 0 (B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R j t)) ≤
        (p.N * sq * (1 * (Cp * E1))) * l := by
      refine max_le (by positivity) ?_
      rw [hν]
      calc p.N * sq * l * (Cs * Real.log p.N ^ Cs * envScale p R j t)
          ≤ p.N * sq * l * (1 * (Cp * E1)) :=
            mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h1) (by positivity)
        _ = _ := by ring
    exact ⟨envHyp_mono_size hom h2, envHyp_mono_size hth h1⟩
  set D₁ := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (Z j).om q)
    (fun q ↦ presGrad R.X p.N q (Def46.sumTo Z j).th) with hD₁
  set D₂ := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (Def46.sumTo Z (j - 1)).om q)
    (fun q ↦ presGrad R.X p.N q (Z j).th) with hD₂
  obtain ⟨hz1, ⟨hL1, -⟩, hE1Q⟩ := hsumE p hp hN₂ R K Nprev hG hS hA Cs j mtop hEnv j le_rfl t ht
  have hb1 := hquad R.X t p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1 (Z j).om
      (Def46.sumTo Z j).th
    (p.N * sq * (1 * (Cp * E1))) (j * (Cp * E1)) (p.N ^ (2 * p.β)) (by positivity) (by positivity)
    (by rw [hZj]; exact hLom_j.trans hpow) (hL1.trans hpow) (by rw [hZj]; exact fun s ↦ hzom_j s t)
    (fun s ↦ (hz1 s).1) (fun l hl _ s ↦ by rw [hZj]; exact (hPjE l hl s).1)
    (fun l hl _ s ↦ (hE1Q l hl s).1) 0 1
  obtain ⟨hz2, ⟨-, hL2⟩, hE2P⟩ :=
    hsumE p hp hN₂ R K Nprev hG hS hA Cs j mtop hEnv (j - 1) (Nat.sub_le j 1) t ht
  have hpow' : (2 : ℕ) ^ (j - 1) ≤ L :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)).trans hpow
  have hb2 := hquad R.X t p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1
      (Def46.sumTo Z (j - 1)).om (Z j).th
    (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1))) (1 * (Cp * E1)) (p.N ^ (2 * p.β)) (by positivity)
      (by positivity)
    (hL2.trans hpow') (by rw [hZj]; exact hLth_j.trans hpow) (fun s ↦ (hz2 s).2)
    (by rw [hZj]; exact fun s ↦ hzth_j s t)
    (fun l hl _ s ↦ by
      have := (hE2P l hl s).2
      rw [hν] at this
      have heq : p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) * l =
          p.N * sq * (((j - 1 : ℕ) : ℝ) *
            (max 0 (Cs * Real.log p.N ^ Cs) * envScale p R 1 t)) * l := by
        rfl
      rw [heq]; exact this)
    (fun l hl _ s ↦ by rw [hZj]; exact (hPjE l hl s).2) 0 1
  have hUM : ∀ (P : Analysis.Pres) (q : Fin 2), uMpres p.M R.X p.N P q = uMpres Mβ R.X p.N P q :=
    fun P q ↦ congrArg (fun M' : ℕ ↦ uMpres M' R.X p.N P q) hM
  have hF : Def46.FgTh_quad R p.N Z j t = fun x ↦ D₁.g 0 1 t x + D₂.g 0 1 t x := by
    funext x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ uMpres p.M R.X p.N (Z j).om q)
        (fun q ↦ presGrad R.X p.N q (Def46.sumTo Z j).th)) 0 1 t x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        uMpres p.M R.X p.N (Def46.sumTo Z (j - 1)).om q)
        (fun q ↦ presGrad R.X p.N q (Z j).th)) 0 1 t x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₁, hD₂]
  obtain ⟨-, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hKc : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hZv := pieceFam_eq_zero_off_seedSupp Pr p R K Nprev hS j t ht
  have hUMj : ∀ m, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (uMpres p.M R.X p.N (Z j).om m).g l sl t x = 0 :=
    fun m ↦ uMpres_eq_zero_off hKc p.M (hZv j).2 m
  have hUMs : ∀ m, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (uMpres p.M R.X p.N (Def46.sumTo Z (j - 1)).om m).g l sl t x = 0 :=
    fun m ↦ uMpres_eq_zero_off hKc p.M (pres2_sum_eq_zero_off (F := fun i ↦ Z (i + 1))
      (fun i ↦ hZv (i + 1)) (j - 1)).2 m
  have hQv : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (Def46.quadTh R p.N Z j).g l sl t x = 0 := by
    unfold Def46.quadTh
    exact pres_add_eq_zero_off (pres_dot_eq_zero_off hUMj) (pres_dot_eq_zero_off hUMs)
  have hTsupp : tsupport (Def46.FgTh_quad R p.N Z j t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    refine (closure_minimal (fun x hx ↦ ?_) hKc).trans hseed
    by_contra hxK
    exact hx (hQv 0 1 x hxK)
  refine ⟨by rw [hF]; exact hb1.1.add hb2.1, hTsupp, ?_⟩
  rw [hF, hm0]
  have hsm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ k F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le (hsm hb1.1) (hsm hb2.1)).trans ?_
  refine (add_le_add hb1.2 hb2.2).trans ?_
  have hjR : (1 : ℝ) * j ≤ Mβ := by rw [one_mul]; exact_mod_cast hjMβ
  have hjR' : ((j - 1 : ℕ) : ℝ) * 1 ≤ Mβ := by
    rw [mul_one]; exact_mod_cast (Nat.sub_le j 1).trans hjMβ
  have a1 := quadratic_term_arith p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    1 j eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs zero_le_one
    (Nat.cast_nonneg j) hjR (hp ▸ hβ0) (hp ▸ hk)
  have a2 := quadratic_term_arith p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    ((j - 1 : ℕ) : ℝ) 1 eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs
    (Nat.cast_nonneg _) zero_le_one hjR' (hp ▸ hβ0) (hp ▸ hk)
  set T : ℝ := A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) * sq * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
  have hx1 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq * (p.N * sq * (1 * (Cp * E1)) * (↑j * (Cp * E1)) *
      ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by positivity
  have hx2 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq *
      (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) * (1 * (Cp * E1)) *
      ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by positivity
  rw [← ENNReal.ofReal_add hx1 hx2]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ T + T := add_le_add a1 a2
    _ = 2 * A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) * Real.sqrt (κ / B.Aflat) * p.N ^
        (-(7 / 4 : ℝ) - 16 * p.β) := by
        ring

/-- Lemma 4.8(b), the quadratic temperature term. Above a threshold, for each piece `1 ≤ j ≤ M` the
term `FgTh_quad` is at most `C (log N) ^ C √(κ/Aflat) N ^ (-7/4 - 16β)` in `C^m₀`, and so at most
`N ^ (-1)`. -/
theorem cnorm_quad_temperature_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * Real.sqrt (κ / B.Aflat) *
            p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) ∧
        Analysis.cnorm p.m0 (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
  obtain ⟨N₀, A, a, hA0, hcore⟩ := quad_temperature_smooth_bound Pr β Cg
  obtain ⟨N₁, hN₁⟩ := polylog_absorb A (a + Cg) (3 / 4) (by norm_num)
  refine ⟨max N₀ N₁, max A a, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA _ j hj hjM t ht
  have hN₀ : N₀ ≤ p.N := le_trans (le_max_left _ _) hN
  have hN1' := hN₁ p.N (le_trans (le_max_right _ _) hN)
  have h := (hcore p hp hN₀ R K Nprev hG hS hA j hj hjM t ht).2.2
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  obtain ⟨_, hnuG⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hsqG : Real.sqrt (κ / B.Aflat) ≤ p.gauge Cg := by
    have : p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * p.gauge Cg := hnuG
    exact le_of_mul_le_mul_left this hNpos
  have hX0 : 0 ≤ Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by positivity
  constructor
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : A ≤ max A a := le_max_left _ _
    have h2 : Real.log p.N ^ a ≤ Real.log p.N ^ (max A a) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
    calc A * Real.log p.N ^ a * Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
        = (A * Real.log p.N ^ a) *
          (Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) := by ring
      _ ≤ (max A a * Real.log p.N ^ (max A a)) *
          (Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) (hA0.trans h1)) hX0
      _ = _ := by ring
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
    have h3 : Real.log p.N ^ a * p.gauge Cg = Real.log p.N ^ (a + Cg) := by
      rw [hGdef, ← Real.rpow_add (by linarith)]
    have hNe : p.N ^ (3 / 4 : ℝ) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) ≤ p.N ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [hG.N_ge, Real.add_one_le_exp (1 : ℝ)])
      linarith [p.β_pos]
    calc A * Real.log p.N ^ a * Real.sqrt (κ / B.Aflat) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
        ≤ A * Real.log p.N ^ a * p.gauge Cg * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by gcongr
      _ = (A * Real.log p.N ^ (a + Cg)) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by rw [← h3]; ring
      _ ≤ p.N ^ (3 / 4 : ℝ) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) :=
        mul_le_mul_of_nonneg_right hN1' (by positivity)
      _ ≤ p.N ^ (-1 : ℝ) := hNe
      _ = p.N ^ (-(1 : ℝ)) := by norm_num

/-- The Biot–Savart velocity of a smooth `F` supported in the ball of radius `ρ` has `velCnorm m`
at most `4ρ cn m F`. -/
theorem velCnorm_biotSavart_le_cn (ρ : ℝ) (hρ : 0 < ρ) (F : R2 → ℝ)
    (hF : ContDiff ℝ ∞ F) (hs : tsupport F ⊆ Metric.ball (0 : R2) ρ) (m : ℕ) :
    velCnorm m (biotSavart F) ≤ ENNReal.ofReal (4 * ρ * Analysis.cn m F) := by
  have hc : HasCompactSupport F :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ) (isClosed_tsupport _)
      (hs.trans Metric.ball_subset_closedBall)
  have htop : Analysis.cnorm m F ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hF.of_le (by exact_mod_cast le_top)) hc).ne
  exact (velCnorm_biotSavart_le F hF ρ hρ hs m _ (Analysis.cn_nonneg _ _)
      (ENNReal.ofReal_toReal htop).ge).trans_eq
    (by congr 1; ring)

/-- `omToTrig` keeps the number of harmonics and keeps harmonic 0 zero. -/
theorem omToTrig_harmonic_zero (P : Analysis.Pres) (t : ℝ)
    (h : ∀ q : Fin 2, P.g 0 q t = fun _ ↦ 0) :
    (omToTrig P).L = P.L ∧ ∀ s : Fin 2, (omToTrig P).g 0 s t = fun _ ↦ 0 := by
  refine ⟨rfl, fun s ↦ ?_⟩
  funext x
  change (if s = 0 then -P.g 0 1 t x else P.g 0 0 t x) = 0
  rw [h 0, h 1]; simp

/-- Arithmetic for the quadratic vorticity term, with one extra factor `N sq L` from the vorticity
scale. -/
private theorem quad_vorticity_arith (N G b Cq Cs sq E1 lgN β Cg c₁ c₂ : ℝ) (eq k Mβ L : ℕ) (Cp : ℝ)
    (hN : 1 ≤ N) (hb0 : 0 ≤ b) (hbG : b ≤ 2 * G) (hCq : 0 ≤ Cq) (hCs : 1 ≤ Cs)
    (hsq : 0 ≤ sq) (hE0 : 0 ≤ E1) (hE : E1 ≤ 2 * N ^ (-1 + β)) (hlg : 1 ≤ lgN)
    (hGdef : G = lgN ^ Cg)
    (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ Cs * lgN ^ Cs) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ * c₂ ≤ Mβ)
    (hβ : 0 < β) (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) :
    Cq * b ^ eq * ((N * sq * (c₁ * (Cp * E1))) * (N * sq * (c₂ * (Cp * E1)) * L) *
      ((L : ℝ) + 1) ^ 3 / N *
        (N ^ (2 * β)) ^ (k + 1)) ≤
      (Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) ^ 3 * 4))))) * lgN ^
        (Cg * eq + 2 * Cs) *
        (sq * sq) * N ^ (-(3 / 4 : ℝ) - 16 * β) := by
  have hN0 : 0 < N := by linarith
  have h :=
    mul_le_mul_of_nonneg_right (quadratic_term_arith N G b Cq Cs sq E1 lgN β Cg c₁ c₂ eq k Mβ L Cp
    hN hb0 hbG hCq hCs hsq hE0 hE hlg hGdef hCp0 hCp hc₁ hc₂ hc hβ hk)
      (by positivity : 0 ≤ N * sq * L)
  rw [show -(3 / 4 : ℝ) - 16 * β = -(7 / 4 : ℝ) - 16 * β + 1 by ring, Real.rpow_add_one hN0.ne']
  convert h using 1 <;> ring

/-- The quadratic vorticity term `FgOm_quad` of piece `j` is supported in the ball of radius
`γ* ℓ`: every factor of `quadOm` vanishes outside the transported seed. -/
private theorem tsupport_FgOm_quad_subset (Pr : Profiles) (p : LayerParams)
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (hS : S4Hyp R p K)
    (j : ℕ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    tsupport (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  set Z := pieceFam Pr p R Nprev j
  obtain ⟨-, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hKc : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hZv := pieceFam_eq_zero_off_seedSupp Pr p R K Nprev hS j t ht
  have hUMj : ∀ m, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (uMpres p.M R.X p.N (Z j).om m).g l sl t x = 0 :=
    fun m ↦ uMpres_eq_zero_off hKc p.M (hZv j).2 m
  have hUMs : ∀ m, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (uMpres p.M R.X p.N (Def46.sumTo Z (j - 1)).om m).g l sl t x = 0 :=
    fun m ↦ uMpres_eq_zero_off hKc p.M (pres2_sum_eq_zero_off (F := fun i ↦ Z (i + 1))
      (fun i ↦ hZv (i + 1)) (j - 1)).2 m
  have hQv : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (Def46.quadOm R p.N Z j).g l sl t x = 0 := by
    unfold Def46.quadOm
    exact pres_add_eq_zero_off (pres_dot_eq_zero_off hUMj) (pres_dot_eq_zero_off hUMs)
  refine (closure_minimal (fun x hx ↦ ?_) hKc).trans hseed
  by_contra hxK
  exact hx (hQv 0 1 x hxK)

/-- Core of Lemma 4.8(c). Above a threshold, the quadratic vorticity term `FgOm_quad` of piece
`1 ≤ j ≤ M` is smooth, supported in the ball of radius `γ* ℓ`, and of size a gauge power times
`(κ/Aflat) N ^ (-3/4 - 16β)` in `C^m₀`. -/
theorem quad_vorticity_smooth_bound (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ContDiff ℝ ∞ (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ∧
        tsupport (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a *
            (Real.sqrt (κ / B.Aflat) * Real.sqrt (κ / B.Aflat)) *
            p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set mtop : ℕ := k + 2 * Mβ + 2
  set L : ℕ := 2 ^ Mβ
  obtain ⟨Cq, hCq, eq, hquad⟩ := exists_cnorm_quad_pres_le k Mβ L
  obtain ⟨N₁, hup⟩ := exists_envBoundUpTo_uniform Pr β Cg
  obtain ⟨Cs, hCs1, hC₀⟩ := hup Mβ mtop
  obtain ⟨N₂, hsumE⟩ := sumTo_envHyp Pr β Cg
  obtain ⟨N₃, hEH⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N₄, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  set A1 : ℝ := Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) ^ 3 * 4))))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), 2 * A1, Cg * eq + 2 * Cs, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hEnv := hC₀ p hp hN₁ R K Nprev hG hS hA j hj hjMβ
  have hPH := hph p hp hN₄ R K Nprev hG hS t ht
  have hPH' : PhaseHyp (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    phaseHyp_cast hM (R.X t) hPH
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXG : K.CX ≤ p.gauge Cg := hG.CX
  have hCX0 := K.CX_pos
  have hb0 : 0 ≤ p.gammaStar + K.CX := by linarith
  have hbG : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith
  set sq : ℝ := Real.sqrt (κ / B.Aflat) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := rfl
  set Cp : ℝ := max 0 (Cs * Real.log p.N ^ Cs)
  have hCp0 : 0 ≤ Cp := le_max_left _ _
  have hCpCs : Cp ≤ Cs * Real.log p.N ^ Cs :=
    max_le (mul_nonneg (zero_le_one.trans hCs1) (Real.rpow_nonneg (by linarith) _)) le_rfl
  set E1 : ℝ := envScale p R 1 t with hE1def
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := (envScale_le_envScale_one p R t hgr0 hN1 1 le_rfl).1
  have hE1 : E1 ≤ 2 * p.N ^ (-1 + p.β) := by
    rw [hE1def]; unfold envScale
    have : p.N ^ (-(2 * p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [this, mul_one]; exact hgr
  have hk := m0_le_inv_eight_beta_sub_ten β hβ0 hβ80 k hkdef
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := rfl
  obtain ⟨_, hLom_j, -, -, _, hzom_j, -⟩ := piece_bands Pr p R Nprev j hj
  have hpow : (2 : ℕ) ^ j ≤ L := Nat.pow_le_pow_right (by norm_num) hjMβ
  have hpow' : (2 : ℕ) ^ (j - 1) ≤ L :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)).trans hpow
  have hPjE : ∀ (l : ℕ), 1 ≤ l → l ≤ (piece Pr p R Nprev j).om.L → ∀ q : Fin 2,
      EnvHyp ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
        ((p.N * sq * (1 * (Cp * E1))) * l)
        (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
      EnvHyp ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
        (p.N * sq * (1 * (Cp * E1)) * L)
        (p.N ^ (2 * p.β)) (p.N * l) mtop := by
    intro l hl hlL q
    obtain ⟨-, hom⟩ := hEH p hp hN₃ R K Nprev hG hS Cs j mtop hEnv j hj le_rfl t ht l hl q
    obtain ⟨hEj0, hEj⟩ := envScale_le_envScale_one p R t hgr0 hN1 j hj
    have hlR : (l : ℝ) ≤ L := by exact_mod_cast hlL.trans (hLom_j.trans hpow)
    have h1 : Cs * Real.log p.N ^ Cs * envScale p R j t ≤ 1 * (Cp * E1) := by
      rw [one_mul]
      calc Cs * Real.log p.N ^ Cs * envScale p R j t ≤ Cp * envScale p R j t :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hEj0
        _ ≤ Cp * E1 := mul_le_mul_of_nonneg_left hEj hCp0
    have h2 : max 0 (B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R j t)) ≤
        (p.N * sq * (1 * (Cp * E1))) * l := by
      refine max_le (by positivity) ?_
      rw [hν]
      calc p.N * sq * l * (Cs * Real.log p.N ^ Cs * envScale p R j t)
          ≤ p.N * sq * l * (1 * (Cp * E1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have h3 : (p.N * sq * (1 * (Cp * E1))) * l ≤ p.N * sq * (1 * (Cp * E1)) * L :=
      mul_le_mul_of_nonneg_left hlR (by positivity)
    exact ⟨envHyp_mono_size hom h2,
        envHyp_mono_size hom (h2.trans h3)⟩
  set D₁ := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (Z j).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (Def46.sumTo Z j).om)) with hD₁
  set D₂ := Analysis.Pres.dot (fun q ↦ uMpres Mβ R.X p.N (Def46.sumTo Z (j - 1)).om q)
    (fun q ↦ presGrad R.X p.N q (omToTrig (Z j).om)) with hD₂
  obtain ⟨hz1, ⟨-, hL1⟩, hE1Q⟩ := hsumE p hp hN₂ R K Nprev hG hS hA Cs j mtop hEnv j le_rfl t ht
  obtain ⟨hQ1L, hQ1z⟩ := omToTrig_harmonic_zero (Def46.sumTo Z j).om t (fun q ↦ (hz1 q).2)
  have hb1 := hquad R.X t p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1 (Z j).om
      (omToTrig (Def46.sumTo Z j).om)
    (p.N * sq * (1 * (Cp * E1))) (p.N * sq * (j * (Cp * E1)) * L) (p.N ^ (2 * p.β)) (by positivity)
      (by positivity)
    (by rw [hZj]; exact hLom_j.trans hpow) (by rw [hQ1L]; exact hL1.trans hpow)
      (by rw [hZj]; exact fun s ↦ hzom_j s t)
    hQ1z (fun l hl hlL s ↦ by rw [hZj] at hlL ⊢; exact (hPjE l hl hlL s).1)
    (fun l hl hlL s ↦ by
      have hlR : (l : ℝ) ≤ L := by rw [hQ1L] at hlL; exact_mod_cast hlL.trans (hL1.trans hpow)
      have hq := fun q ↦ envHyp_mono_size ((hE1Q l hl q).2)
        (show B.nu κ p.N * (↑j * (max 0 (Cs * Real.log p.N ^ Cs) * envScale p R 1 t)) * ↑l ≤
          p.N * sq * (↑j * (Cp * E1)) * ↑L from by
            rw [hν]; exact mul_le_mul_of_nonneg_left hlR (by positivity))
      exact envHyp_omToTrig _ l t hq s) 0 1
  obtain ⟨hz2, ⟨-, hL2⟩, hE2P⟩ :=
    hsumE p hp hN₂ R K Nprev hG hS hA Cs j mtop hEnv (j - 1) (Nat.sub_le j 1) t ht
  obtain ⟨hQ2L, hQ2z⟩ := omToTrig_harmonic_zero (piece Pr p R Nprev j).om t (fun q ↦ hzom_j q t)
  have hb2 := hquad R.X t p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1
      (Def46.sumTo Z (j - 1)).om
    (omToTrig (Z j).om)
    (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1))) (p.N * sq * (1 * (Cp * E1)) * L) (p.N ^ (2 * p.β))
    (by positivity) (by positivity)
    (hL2.trans hpow') (by rw [hZj, hQ2L]; exact hLom_j.trans hpow) (fun s ↦ (hz2 s).2)
    (by rw [hZj]; exact hQ2z)
    (fun l hl _ s ↦ by
      have := (hE2P l hl s).2
      rw [hν] at this
      have heq : p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) * l =
          p.N * sq * (((j - 1 : ℕ) : ℝ) *
            (max 0 (Cs * Real.log p.N ^ Cs) * envScale p R 1 t)) * l := by
        rfl
      rw [heq]; exact this)
    (fun l hl hlL s ↦ by
      rw [hZj] at hlL ⊢
      rw [hQ2L] at hlL
      exact envHyp_omToTrig _ l t (fun q ↦ (hPjE l hl hlL q).2) s) 0 1
  have hUM : ∀ (P : Analysis.Pres) (q : Fin 2), uMpres p.M R.X p.N P q = uMpres Mβ R.X p.N P q :=
    fun P q ↦ congrArg (fun M' : ℕ ↦ uMpres M' R.X p.N P q) hM
  have hF : Def46.FgOm_quad R p.N Z j t = fun x ↦ D₁.g 0 1 t x + D₂.g 0 1 t x := by
    funext x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ uMpres p.M R.X p.N (Z j).om q)
        (fun q ↦ presGrad R.X p.N q (omToTrig (Def46.sumTo Z j).om))) 0 1 t x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        uMpres p.M R.X p.N (Def46.sumTo Z (j - 1)).om q)
        (fun q ↦ presGrad R.X p.N q (omToTrig (Z j).om))) 0 1 t x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₁, hD₂]
  have hTsupp := tsupport_FgOm_quad_subset Pr p R K Nprev hS j t ht
  have hsmF : ContDiff ℝ ∞ (Def46.FgOm_quad R p.N Z j t) := by rw [hF]; exact hb1.1.add hb2.1
  refine ⟨hsmF, hTsupp, ?_⟩
  rw [hF, hm0]
  have hsm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ k F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le (hsm hb1.1) (hsm hb2.1)).trans ?_
  refine (add_le_add hb1.2 hb2.2).trans ?_
  have hjR : (1 : ℝ) * j ≤ Mβ := by rw [one_mul]; exact_mod_cast hjMβ
  have hjR' : ((j - 1 : ℕ) : ℝ) * 1 ≤ Mβ := by
    rw [mul_one]; exact_mod_cast (Nat.sub_le j 1).trans hjMβ
  have a1 := quad_vorticity_arith p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    1 j eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs zero_le_one
    (Nat.cast_nonneg j) hjR (hp ▸ hβ0) (hp ▸ hk)
  have a2 := quad_vorticity_arith p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    ((j - 1 : ℕ) : ℝ) 1 eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs
    (Nat.cast_nonneg _) zero_le_one hjR' (hp ▸ hβ0) (hp ▸ hk)
  set T : ℝ := A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) * (sq * sq) * p.N ^
      (-(3 / 4 : ℝ) - 16 * p.β) with hT
  have hx1 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq *
      (p.N * sq * (1 * (Cp * E1)) * (p.N * sq * (↑j * (Cp * E1)) * ↑L) *
      ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by positivity
  have hx2 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq * (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) *
      (p.N * sq * (1 * (Cp * E1)) * ↑L) * ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^
        (k + 1)) := by positivity
  rw [← ENNReal.ofReal_add hx1 hx2]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ T + T := add_le_add a1 a2
    _ = 2 * A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) *
        (Real.sqrt (κ / B.Aflat) * Real.sqrt (κ / B.Aflat)) *
          p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) := by rw [hT, hsq]; ring

/-- Lemma 4.8(c), the quadratic vorticity term. Above a threshold, for each piece `1 ≤ j ≤ M` the
term `FgOm_quad` is at most `C (log N) ^ C (κ/Aflat) N ^ (-3/4 - 16β)` in `C^m₀`, and its velocity
force norm is at most `N ^ (-1/2)/10`. -/
theorem cnorm_quad_vorticity_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * (κ / B.Aflat) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) ∧
        velCnorm p.m0 (biotSavart (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10) := by
  obtain ⟨N₀, A, a, hA0, hcore⟩ := quad_vorticity_smooth_bound Pr β Cg
  obtain ⟨N₁, hN₁⟩ := polylog_absorb (40 * A) (a + Cg) (1 / 4) (by norm_num)
  obtain ⟨N₂, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨max (max N₀ N₁) N₂, max A a, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA hP j hj hjM t ht
  have hN₀ : N₀ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1' := hN₁ p.N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN₂ : N₂ ≤ p.N := le_trans (le_max_right _ _) hN
  obtain ⟨hsm, hsupp, h⟩ := hcore p hp hN₀ R K Nprev hG hS hA j hj hjM t ht
  have hPH := hph p hp hN₂ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  obtain ⟨hκ0, hκG, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hκA0 : 0 ≤ κ / B.Aflat := by positivity
  have hsqsq : Real.sqrt (κ / B.Aflat) * Real.sqrt (κ / B.Aflat) = κ / B.Aflat :=
    Real.mul_self_sqrt hκA0
  rw [hsqsq] at h
  have hκAG : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hκ0.le hA1).trans hκG
  have hX0 : 0 ≤ κ / B.Aflat * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) := by positivity
  constructor
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : A ≤ max A a := le_max_left _ _
    have h2 : Real.log p.N ^ a ≤ Real.log p.N ^ (max A a) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
    calc A * Real.log p.N ^ a * (κ / B.Aflat) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)
        = (A * Real.log p.N ^ a) * (κ / B.Aflat * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) := by ring
      _ ≤ (max A a * Real.log p.N ^ (max A a)) * (κ / B.Aflat * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0 _) (hA0.trans h1)) hX0
      _ = _ := by ring
  · have hℓpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
    have hℓ1 : p.gammaStar * p.ell ≤ 1 := hPH.ℓ'_le.trans (min_le_left _ _)
    refine (velCnorm_biotSavart_le_cn _ hℓpos _ hsm hsupp p.m0).trans
        (ENNReal.ofReal_le_ofReal ?_)
    have hXr : 0 ≤ A * Real.log p.N ^ a * (κ / B.Aflat) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) := by
      positivity
    have hcn : Analysis.cn p.m0 (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ≤
        A * Real.log p.N ^ a * (κ / B.Aflat) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) :=
      cn_le_of_cnorm_le hXr h
    have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
    have h3 : Real.log p.N ^ a * p.gauge Cg = Real.log p.N ^ (a + Cg) := by
      rw [hGdef, ← Real.rpow_add (by linarith)]
    have hNe : p.N ^ (1 / 4 : ℝ) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) ≤ p.N ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
    calc 4 * (p.gammaStar * p.ell) * Analysis.cn p.m0 (Def46.FgOm_quad R p.N
        (pieceFam Pr p R Nprev j) j t)
        ≤ 4 * 1 * (A * Real.log p.N ^ a * (κ / B.Aflat) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) :=
          mul_le_mul (by linarith) hcn (Analysis.cn_nonneg _ _) (by norm_num)
      _ ≤ 4 * 1 * (A * Real.log p.N ^ a * p.gauge Cg * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) := by gcongr
      _ = (1 / 10) * ((40 * A * Real.log p.N ^ (a + Cg)) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) := by
          grind
      _ ≤ (1 / 10) * (p.N ^ (1 / 4 : ℝ) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hN1' (by positivity)
      _ ≤ (1 / 10) * p.N ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hNe (by norm_num)
      _ = p.N ^ (-(1 / 2 : ℝ)) / 10 := by ring

/-- The Taylor bracket at the base point 0 is the Taylor polynomial at the origin. -/
private theorem taylor_rem_ball_aux_bracket (K : ℕ) (f : R2 → ℝ) (y : R2) :
    Analysis.taylorBracket K f 0 y = Analysis.taylorTrunc K f y := by
  unfold Analysis.taylorBracket Analysis.taylorTrunc
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < i + 1 := Finset.mem_range.mp hj
  have h1 : i + 1 - 1 - j = i - j := by omega
  have h2 : i - (i - j) = j := by omega
  rw [h1, h2]
  ring

/-- Taylor's theorem with a global bound: `|f y - jet_K f y| ≤ C A ‖y‖ ^ (K + 1)` when
`‖f‖_(C^(K+1)) ≤ A`, with `C` depending only on `K`. -/
private theorem taylor_rem_ball_aux_taylor_rem0 (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A →
    ContDiff ℝ ∞ f → Analysis.cnorm (K + 1) f ≤ ENNReal.ofReal A →
    ∀ y : R2, |f y - Analysis.taylorTrunc K f y| ≤ C * A * ‖y‖ ^ (K + 1) := by
  obtain ⟨C, hC⟩ := Analysis.E14_taylor_remainder K
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro f A hA hf hcn y
  have h := hC f A hA (hf.of_le (by exact_mod_cast le_top)) hcn 0 y
  rw [zero_add, taylor_rem_ball_aux_bracket] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hA

/-- `mixedPartial p q (∂₁ f) = mixedPartial p (q + 1) f`. -/
private theorem taylor_rem_ball_aux_mixed_pd1 (p q : ℕ) (f : R2 → ℝ) :
    Analysis.mixedPartial p q (pd 1 f) = Analysis.mixedPartial p (q + 1) f := by
  have : pd 1 f = iteratedPartialDeriv [1] f := rfl
  unfold Analysis.mixedPartial
  rw [this, ← Analysis.iterPartial_append, List.append_assoc, ← List.replicate_succ']

/-- `mixedPartial p q (∂₀ f) = mixedPartial (p + 1) q f` for smooth `f`. -/
private theorem taylor_rem_ball_aux_mixed_pd0 (p q : ℕ) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    Analysis.mixedPartial p q (pd 0 f) = Analysis.mixedPartial (p + 1) q f := by
  have : pd 0 f = iteratedPartialDeriv [0] f := rfl
  unfold Analysis.mixedPartial
  rw [this, ← Analysis.iterPartial_append]
  have hk : ContDiff ℝ ((List.replicate p (0 : Fin 2) ++ List.replicate q 1 ++ [0]).length) f :=
    hf.of_le (by exact_mod_cast le_top)
  rw [Analysis.iterPartial_eq_mixedPartial hk _ le_rfl]
  unfold Analysis.mixedPartial
  congr 1
  simp [List.count_replicate]

/-- A partial derivative of the degree `M + 1` Taylor polynomial is the degree `M` Taylor polynomial
of the partial derivative. -/
private theorem taylor_rem_ball_aux_taylor_pd (M : ℕ) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    pd i (Analysis.taylorTrunc (M + 1) f) = Analysis.taylorTrunc M (pd i f) := by
  rw [pd_eq_partialDeriv, Analysis.taylorTrunc_eq_sum_monom, Analysis.taylorTrunc_eq_sum_monom]
  have hsm : ∀ (i' j : ℕ), ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦
      (Analysis.mixedPartial j (i' - j) f 0 /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i' - j) : ℝ))) *
        Analysis.monom j (i' - j) x) := fun i' j ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [Analysis.partialDeriv_finset_sum _ _ (fun i' _ ↦ by
    exact (ContDiff.sum fun j _ ↦ hsm i' j).differentiable (by simp))]
  funext x
  have hinner : ∀ i', ∂[i] (fun x ↦ ∑ j ∈ Finset.range (i' + 1),
      (Analysis.mixedPartial j (i' - j) f 0 /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i' - j) : ℝ))) *
        Analysis.monom j (i' - j) x) = fun x ↦ ∑ j ∈ Finset.range (i' + 1), ∂[i] (fun x ↦
      (Analysis.mixedPartial j (i' - j) f 0 /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i' - j) : ℝ))) *
        Analysis.monom j (i' - j) x) x := by
    intro i'
    exact Analysis.partialDeriv_finset_sum _ _ (fun j _ ↦ (hsm i' j).differentiable (by simp)) i
  simp only [hinner, Analysis.partialDeriv_const_mul]
  have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi2 with rfl | rfl
  · simp only [Analysis.partialDeriv_zero_monom]
    rw [Finset.sum_range_succ']
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i' _
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < i' + 1 := Finset.mem_range.mp hj
    rw [taylor_rem_ball_aux_mixed_pd0 _ _ _ hf, show i' + 1 - (j + 1) = i' - j by omega,
      show j + 1 - 1 = j by omega, Nat.factorial_succ]
    push_cast
    have : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have : (Nat.factorial (i' - j) : ℝ) ≠ 0 := by positivity
    field_simp
  · simp only [Analysis.partialDeriv_one_monom]
    rw [Finset.sum_range_succ']
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero,
      add_zero]
    apply Finset.sum_congr rfl
    intro i' _
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < i' + 1 := Finset.mem_range.mp hj
    rw [taylor_rem_ball_aux_mixed_pd1, show i' + 1 - j = (i' - j) + 1 by omega, Nat.factorial_succ,
      show i' - j + 1 - 1 = i' - j by omega]
    push_cast
    have : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have : (Nat.factorial (i' - j) : ℝ) ≠ 0 := by positivity
    field_simp

/-- The degree 0 Taylor polynomial is the constant `g 0`. -/
theorem taylor_rem_ball_aux_taylor_zero (g : R2 → ℝ) : Analysis.taylorTrunc 0 g = fun _ ↦ g 0 := by
  funext x
  simp [Analysis.taylorTrunc, Analysis.mixedPartial, iteratedPartialDeriv_word]

/-- Derivatives of order `|w|` of the Taylor polynomial of degree `K + |w|` are the degree `K`
Taylor polynomials of the derivatives. -/
private theorem taylor_rem_ball_aux_taylor_iter (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∀ (w : List (Fin 2)) (K : ℕ),
      iteratedPartialDeriv w (Analysis.taylorTrunc (K + w.length) f) =
        Analysis.taylorTrunc K (iteratedPartialDeriv w f)
  | [], K => rfl
  | i :: w, K => by
      change ∂[i] (iteratedPartialDeriv w (Analysis.taylorTrunc (K + (w.length + 1)) f)) =
        Analysis.taylorTrunc K (∂[i] (iteratedPartialDeriv w f))
      rw [show K + (w.length + 1) = (K + 1) + w.length by ring,
        taylor_rem_ball_aux_taylor_iter f hf w (K + 1)]
      exact taylor_rem_ball_aux_taylor_pd K _ (contDiff_top_iteratedPartialDeriv hf w) i

/-- A derivative of order `|w| + 1` of the Taylor polynomial of degree `|w|` vanishes. -/
private theorem taylor_rem_ball_aux_taylor_top (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 2)
    (w : List (Fin 2)) :
    iteratedPartialDeriv (i :: w) (Analysis.taylorTrunc w.length f) = fun _ ↦ 0 := by
  change ∂[i] (iteratedPartialDeriv w (Analysis.taylorTrunc w.length f)) = _
  have h := taylor_rem_ball_aux_taylor_iter f hf w 0
  rw [zero_add] at h
  rw [h, taylor_rem_ball_aux_taylor_zero, Analysis.partialDeriv_const]

/-- Iterated partial derivatives of a difference of smooth functions. -/
theorem taylor_rem_ball_aux_iter_sub (f g : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List (Fin 2)) :
    iteratedPartialDeriv w (fun x ↦ f x - g x) = fun x ↦
      iteratedPartialDeriv w f x - iteratedPartialDeriv w g x := by
  apply iteratedPartialDeriv_sub_of_contDiff <;>
      (apply ContDiff.of_le <;> first | assumption | simp)

/-- `‖∂^w f‖_(C^k) ≤ ‖f‖_(C^(k + |w|))`. -/
theorem taylor_rem_ball_aux_cnorm_iter (k : ℕ) (w : List (Fin 2)) (f : R2 → ℝ) :
    Analysis.cnorm k (iteratedPartialDeriv w f) ≤ Analysis.cnorm (k + w.length) f := by
  unfold Analysis.cnorm
  refine iSup₂_le fun v hv ↦ iSup_le fun x ↦ ?_
  rw [← Analysis.iterPartial_append]
  exact le_iSup₂_of_le (v ++ w) (by simp; omega)
    (le_iSup (fun y ↦ (‖iteratedPartialDeriv (v ++ w) f y‖₊ : ℝ≥0∞)) x)

/-- Derivatives of the Taylor remainder with a global bound:
`|∂^w (f - jet_M f)(y)| ≤ C A ‖y‖ ^ (M + 1 - |w|)` for `|w| ≤ M + 1` when `‖f‖_(C^(M+1)) ≤ A`. -/
private theorem taylor_rem_ball_aux_taylor_rem (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A →
    ContDiff ℝ ∞ f → Analysis.cnorm (M + 1) f ≤ ENNReal.ofReal A →
    ∀ w : List (Fin 2), w.length ≤ M + 1 → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc M f x) y| ≤
          C * A * ‖y‖ ^ (M + 1 - w.length) := by
  choose C hC0 hC using taylor_rem_ball_aux_taylor_rem0
  have hs : 0 ≤ ∑ K' ∈ Finset.range (M + 1), C K' := Finset.sum_nonneg fun K' _ ↦ hC0 K'
  refine ⟨1 + ∑ K' ∈ Finset.range (M + 1), C K', by linarith, ?_⟩
  intro f A hA hf hcn w hw y
  rw [taylor_rem_ball_aux_iter_sub f _ hf (brace_split_aux_taylor M f) w]
  dsimp only
  rcases Nat.lt_or_ge w.length (M + 1) with hlt | hge
  · obtain ⟨K, hK⟩ : ∃ K, M = K + w.length := ⟨M - w.length, by omega⟩
    subst hK
    rw [taylor_rem_ball_aux_taylor_iter f hf w K]
    have hcnK : Analysis.cnorm (K + 1) (iteratedPartialDeriv w f) ≤ ENNReal.ofReal A := by
      refine (taylor_rem_ball_aux_cnorm_iter (K + 1) w f).trans ?_
      rw [show K + 1 + w.length = K + w.length + 1 by ring]
      exact hcn
    have h := hC K (iteratedPartialDeriv w f) A hA (contDiff_top_iteratedPartialDeriv hf w) hcnK y
    rw [show K + w.length + 1 - w.length = K + 1 by omega]
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
    apply mul_le_mul_of_nonneg_right _ hA
    have : C K ≤ ∑ K' ∈ Finset.range (K + w.length + 1), C K' :=
      Finset.single_le_sum (fun K' _ ↦ hC0 K') (Finset.mem_range.mpr (by omega))
    linarith
  · have hlen : w.length = M + 1 := le_antisymm hw hge
    obtain ⟨i, w', rfl⟩ : ∃ i w', w = i :: w' := by
      cases w with
      | nil => simp at hlen
      | cons i w' => exact ⟨i, w', rfl⟩
    have hw' : w'.length = M := by simpa using hlen
    have htop := taylor_rem_ball_aux_taylor_top f hf i w'
    rw [hw'] at htop
    simp only [htop, sub_zero, hlen, Nat.sub_self, pow_zero, mul_one]
    have := Analysis.abs_iterPartial_le_of_cnorm_le hA hcn (i :: w') (by simp [hw']) y
    nlinarith

/-- A smooth function with `C^k` bounds `A` on the ball of radius 2 agrees on the ball of radius
`3/2` with a smooth function of global `C^n` norm at most `C A`. -/
private theorem taylor_rem_ball_aux_localize (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A →
    ContDiff ℝ ∞ f → (∀ k ≤ n, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
    ∃ g : R2 → ℝ, ContDiff ℝ ∞ g ∧ Analysis.cnorm n g ≤ ENNReal.ofReal (C * A) ∧
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2), g y = f y := by
  let χ : ContDiffBump (0 : R2) := ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  have hχc : HasCompactSupport χ := χ.hasCompactSupport
  have hχtop : Analysis.cnorm n χ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  have hCχ0 : 0 ≤ Analysis.cn n χ := ENNReal.toReal_nonneg
  refine ⟨2 ^ n * Analysis.cn n χ, by positivity, ?_⟩
  intro f A hA hf hcn
  refine ⟨fun y ↦ χ y * f y, hχs.mul hf, ?_, ?_⟩
  · apply Analysis.cnorm_le_of_forall_le
    intro w hw x
    by_cases hx : x ∈ Metric.ball (0 : R2) 2
    · have hAχ : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) 2,
          |iteratedPartialDeriv v χ y| ≤ Analysis.cn n χ :=
        fun v hv y _ ↦ Analysis.abs_iterPartial_le_cn hχtop v hv y
      have hAf : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) 2,
          |iteratedPartialDeriv v f y| ≤ A :=
        fun v hv y hy ↦ Evolution.abs_iterPartial_le_of_cnormOn hA (hcn v.length hv) v le_rfl y hy
      exact abs_iteratedPartialDeriv_mul_le (Metric.ball 0 2) n χ f (Analysis.cn n χ) A hχs hf
          hAχ hAf w hw x hx
    · have hV :
          IsOpen (Metric.closedBall (0 : R2) (7 / 4))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hxV : x ∈ (Metric.closedBall (0 : R2) (7 / 4))ᶜ :=
        fun hx' ↦ hx (Metric.closedBall_subset_ball (by norm_num) hx')
      have hzero : ∀ y ∈ (Metric.closedBall (0 : R2) (7 / 4))ᶜ,
          (fun y ↦ χ y * f y) y = (fun _ ↦ (0 : ℝ)) y := by
        intro y hy
        have hy' : χ.rOut ≤ dist y 0 := by
          have : ¬ dist y 0 ≤ 7 / 4 := fun h ↦ hy (Metric.mem_closedBall.mpr h)
          change (7 / 4 : ℝ) ≤ dist y 0
          linarith
        simp [χ.zero_of_le_dist hy']
      rw [iteratedPartialDeriv_congr_of_eqOn hV hzero w x hxV, Analysis.iterPartial_zero]
      simp only [abs_zero]
      positivity
  · intro y hy
    change χ y * f y = f y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

/-- Functions that agree near the origin have the same Taylor polynomials. -/
theorem taylor_rem_ball_aux_trunc_congr (M : ℕ) {f g : R2 → ℝ} {V : Set R2} (hV : IsOpen V)
    (h0 : (0 : R2) ∈ V) (h : ∀ y ∈ V, g y = f y) : Analysis.taylorTrunc M g =
      Analysis.taylorTrunc M f := by
  funext x
  unfold Analysis.taylorTrunc Analysis.mixedPartial
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedPartialDeriv_congr_of_eqOn hV h _ 0 h0]

/-- Taylor remainder on a ball. If `‖f‖_(C^k)` on the ball of radius 2 is at most `A` for
`k ≤ M + 1`, then on the unit ball `|∂^w (f - jet_M f)(y)| ≤ C A ‖y‖ ^ (M + 1 - |w|)` for
`|w| ≤ M + 1`, with `C` depending only on `M`. -/
theorem taylor_rem_ball : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
    (∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
    ∀ w : List (Fin 2), w.length ≤ M + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
      |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc M f x) y| ≤
          C * A * ‖y‖ ^ (M + 1 - w.length) := by
  intro M
  obtain ⟨Cl, hCl0, hCl⟩ := taylor_rem_ball_aux_localize (M + 1)
  obtain ⟨Cr, hCr0, hCr⟩ := taylor_rem_ball_aux_taylor_rem M
  refine ⟨Cr * Cl, mul_nonneg hCr0 hCl0, ?_⟩
  intro f A hA hf hcn w hw y hy
  obtain ⟨g, hg, hgcn, hgf⟩ := hCl f A hA hf hcn
  have hV : IsOpen (Metric.ball (0 : R2) (3 / 2)) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (3 / 2) := Metric.mem_ball_self (by norm_num)
  have hyV : y ∈ Metric.ball (0 : R2) (3 / 2) := by rw [mem_ball_zero_iff]; linarith
  have htr : Analysis.taylorTrunc M g = Analysis.taylorTrunc M f :=
    taylor_rem_ball_aux_trunc_congr M hV h0 hgf
  have heq : ∀ z ∈ Metric.ball (0 : R2) (3 / 2),
      (fun x ↦ g x - Analysis.taylorTrunc M g x) z =
        (fun x ↦ f x - Analysis.taylorTrunc M f x) z := by
    intro z hz
    simp only [htr, hgf z hz]
  rw [← iteratedPartialDeriv_congr_of_eqOn hV heq w y hyV]
  calc _ ≤ Cr * (Cl * A) * ‖y‖ ^ (M + 1 - w.length) := hCr g (Cl * A)
        (mul_nonneg hCl0 hA) hg hgcn w hw y
    _ = Cr * Cl * A * ‖y‖ ^ (M + 1 - w.length) := by ring

/-- For `0 < β ≤ 1/80` and the orders of the layer, `m₀ + 1 - 2βM ≤ -2 - 4β`. -/
theorem m0_add_one_sub_le (β : ℝ) (hβ0 : 0 < β) (hβ80 : β ≤ 1 / 80) (m0 M : ℕ)
    (hm0 : m0 = Nat.floor (1 / (8 * β)) - 10) (hM : M = Nat.ceil (1 / β ^ 2)) :
    (m0 : ℝ) + 1 - 2 * β * M ≤ -2 - 4 * β := by
  have h1 : (m0 : ℝ) ≤ 1 / (8 * β) := by
    have : (m0 : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by rw [hm0]; exact_mod_cast Nat.sub_le _ _
    exact this.trans (Nat.floor_le (by positivity))
  have h2 : 1 / β ^ 2 ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  have h3 : 2 / β ≤ 2 * β * M := by
    have : 2 * β * (1 / β ^ 2) = 2 / β := by field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / (8 * β) + 3 + 4 * β - 2 / β ≤ 0 := by
    rw [show 1 / (8 * β) + 3 + 4 * β - 2 / β = (1 + (3 + 4 * β) * (8 * β) - 16) / (8 * β) by
      field_simp; ring]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  linarith

/-- Each component of the degree `M` Taylor polynomial `B.PMU M t` of the background velocity is the
Taylor polynomial of the component. -/
theorem PMU_apply_eq_taylorTrunc (B : Background) (M : ℕ) (t : ℝ) (y : R2) (i : Fin 2) :
    B.PMU M t y i = Analysis.taylorTrunc M (fun z ↦ B.U t z i) y := by
  unfold Background.PMU Analysis.taylorTruncVec
  fin_cases i <;> simp

/-- For a smooth compactly supported `F`, `cn n (∂ᵢ F) ≤ cn (n + 1) F`. -/
private theorem cn_pd_le {F : R2 → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (i : Fin 2) (n : ℕ) :
    Analysis.cn n (pd i F) ≤ Analysis.cn (n + 1) F := by
  have htop : Analysis.cnorm (n + 1) F ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hF.of_le (by exact_mod_cast le_top)) hc).ne
  refine Analysis.cn_le_of_forall_le (Analysis.cn_nonneg _ _) fun w hw x ↦ ?_
  have h1 : iteratedPartialDeriv w (pd i F) x = iteratedPartialDeriv (w ++ [i]) F x := by
    rw [Analysis.iterPartial_append]; rfl
  rw [h1]
  exact Analysis.abs_iterPartial_le_cn htop _ (by simp; omega) x

/-- The Taylor remainder `V - T_M V` of a smooth function whose `C^k` norms on the ball of radius
`2` are at most `A` for `k ≤ M + 1`, from a remainder estimate `hCT` of the form
`CT * A * ‖y‖ ^ (M + 1 - |w|)`: on the ball of radius `2 * ℓ' ≤ 1` its `w`-th derivatives are at
most `CT * A * (2 * ℓ') ^ (M + 1) * (2 * ℓ')⁻¹ ^ |w|`. -/
theorem taylor_remainder_ball_le (Mβ : ℕ) (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (V : R2 → ℝ) (hUs : ContDiff ℝ ∞ V) {A : ℝ} (hA0 : 0 ≤ A)
    (hbd : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k V ≤ ENNReal.ofReal A)
    (ℓ' : ℝ) (hℓ0 : 0 < ℓ') (hℓ : 2 * ℓ' ≤ 1) (m : ℕ) (hm : m ≤ Mβ + 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ V x - Analysis.taylorTrunc Mβ V x) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ V x - Analysis.taylorTrunc Mβ V x) y| ≤
        (CT * A * (2 * ℓ') ^ (Mβ + 1)) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hTs : ContDiff ℝ ∞ (Analysis.taylorTrunc Mβ V) := brace_split_aux_taylor Mβ _
  have hrem := hCT _ A hA0 hUs hbd
  refine ⟨hUs.sub hTs, fun v hv y hy ↦ ?_⟩
  have hy2 : ‖y‖ < 2 * ℓ' := by simpa using hy
  have hy1 : ‖y‖ ≤ 1 := by linarith
  have hvM : v.length ≤ Mβ + 1 := hv.trans hm
  have hpow : ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
    calc ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * ℓ') ^ (Mβ + 1 - v.length) :=
          pow_le_pow_left₀ (norm_nonneg _) hy2.le _
      _ = (2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
              Nat.sub_add_cancel hvM]
  calc |iteratedPartialDeriv v (fun x ↦ V x - Analysis.taylorTrunc Mβ V x) y|
      ≤ CT * A * ‖y‖ ^ (Mβ + 1 - v.length) := hrem v hvM y hy1
    _ ≤ CT * A * ((2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- On the ball of radius `2ℓ'`, `2ℓ' ≤ 1`, the Taylor remainder of order `Mβ` of each background
velocity component is smooth with derivatives at most
`CT K.P ^ (Mβ + 2) (2ℓ') ^ (Mβ + 1) (2ℓ') ^ (-k)` in order `k ≤ m`, from the Taylor bounds of
`S4Hyp`. -/
theorem velocity_taylor_remainder_ball_le (Mβ : ℕ) (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (p : LayerParams) {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const)
            (hS : S4Hyp R p K)
    (hM : p.M = Mβ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (i : Fin 2) (ℓ' : ℝ) (hℓ0 : 0 < ℓ')
            (hℓ : 2 * ℓ' ≤ 1)
    (m : ℕ) (hm : m ≤ Mβ + 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ B.U t x i - Analysis.taylorTrunc Mβ (fun z ↦ B.U t z i) x) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦
          B.U t x i - Analysis.taylorTrunc Mβ (fun z ↦ B.U t z i) x) y| ≤
        (CT * K.P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hbd : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ B.U t x i) ≤
      ENNReal.ofReal (K.P ^ (Mβ + 2)) := fun k hk ↦
    (hS.taylorU t ht i k (by rw [hM]; nlinarith)).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ K.P_one (by omega)))
  exact taylor_remainder_ball_le Mβ CT hCT0 hCT _
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp (contDiff_U B hS.wf t ht))
    (pow_nonneg (zero_le_one.trans K.P_one) _) hbd ℓ' hℓ0 hℓ m hm

/-- Above a threshold, the quadratic temperature term of piece `1 ≤ j ≤ M` is smooth and supported
in the ball of radius `γ* ℓ`. -/
private theorem contDiff_quad_temperature (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ContDiff ℝ ∞ (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ∧
        tsupport (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  obtain ⟨N, A, a, -, h⟩ := quad_temperature_smooth_bound Pr β Cg
  exact ⟨N, fun p hp hN κ B R K Nprev hG hS hA j hj hjM t ht ↦
    ⟨(h p hp hN R K Nprev hG hS hA j hj hjM t ht).1,
      (h p hp hN R K Nprev hG hS hA j hj hjM t ht).2.1⟩⟩

/-- Above a threshold, the quadratic temperature and vorticity terms of piece `1 ≤ j ≤ M` are smooth
and supported in the ball of radius `γ* ℓ`. -/
theorem contDiff_quad_terms (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
        (ContDiff ℝ ∞ (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ∧
          tsupport (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
  obtain ⟨N₁, hth⟩ := contDiff_quad_temperature Pr β Cg
  obtain ⟨N₂, A, a, -, hom⟩ := quad_vorticity_smooth_bound Pr β Cg
  refine ⟨max N₁ N₂, fun p hp hN κ B R K Nprev hG hS hA j hj hjM t ht ↦ ⟨?_, ?_⟩⟩
  · exact hth p hp (le_trans (le_max_left _ _) hN) R K Nprev hG hS hA j hj hjM t ht
  · obtain ⟨h1, h2, -⟩ := hom p hp (le_trans (le_max_right _ _) hN) R K Nprev hG hS hA j hj hjM t ht
    exact ⟨h1, h2⟩

/-- A product `T ∂ᵢF` with `F` smooth, supported in the ball of radius `ℓ'` with
`cn n F ≤ Gz Λ ^ n`, and `T` with derivative bounds `KT L ^ k` on the ball of radius `2ℓ'` is
smooth, supported in that ball, and bounded in `C^m`. -/
theorem cnorm_mul_pd_envelope_le (m : ℕ) (F T : R2 → ℝ) (ℓ' KT L Gz Λ : ℝ)
    (hF : ContDiff ℝ ∞ F) (hFs : tsupport F ⊆ Metric.ball (0 : R2) ℓ')
    (hT : ContDiff ℝ (⊤ : ℕ∞) T) (hKT : 0 ≤ KT) (hL : 1 ≤ L) (hLΛ : L ≤ Λ) (hGz : 0 ≤ Gz)
    (hTb : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v T y| ≤ KT * L ^ v.length)
    (hFb : ∀ n ≤ m + 1, Analysis.cn n F ≤ Gz * Λ ^ n) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x ↦ T x * pd i F x) ∧
    tsupport (fun x ↦ T x * pd i F x) ⊆ Metric.ball (0 : R2) ℓ' ∧
    Analysis.cnorm m (fun x ↦ T x * pd i F x) ≤
          ENNReal.ofReal (2 ^ m * KT * (((m : ℝ) + 1) * (Gz * Λ ^ (m + 1)))) := by
  have hΛ1 : 1 ≤ Λ := hL.trans hLΛ
  have hFc : HasCompactSupport F :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      (hFs.trans Metric.ball_subset_closedBall)
  have hg : ContDiff ℝ ∞ (pd i F) := contDiff_top_iteratedPartialDeriv hF [i]
  have hgs : tsupport (pd i F) ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_iteratedPartialDeriv_subset [i] _).trans hFs
  have hfun : (fun x ↦ T x * pd i F x) = fun x ↦ pd i F x * T x := by funext x; ring
  rw [hfun]
  refine ⟨hg.mul hT, ?_, ?_⟩
  · exact (tsupport_subset_tsupport_of_eq_zero (g := pd i F) fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]).trans hgs
  · have h1 := cnorm_mul_le_of_deriv_bound m (pd i F) T ℓ' KT L hg hgs hT hKT hL hTb
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have heach : ∀ n ∈ Finset.range (m + 1), Analysis.cn n (pd i F) * L ^ (m - n) ≤
        Gz * Λ ^ (m + 1) := by
      intro n hn
      have hn' : n ≤ m := by have := Finset.mem_range.mp hn; omega
      calc Analysis.cn n (pd i F) * L ^ (m - n) ≤ (Gz * Λ ^ (n + 1)) * Λ ^ (m - n) :=
            mul_le_mul ((cn_pd_le hF hFc i n).trans (hFb (n + 1) (by omega)))
              (pow_le_pow_left₀ (by linarith) hLΛ _) (by positivity) (by positivity)
        _ = Gz * Λ ^ (m + 1) := by rw [mul_assoc, ← pow_add]; congr 2; omega
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Arithmetic for the transport term: the Taylor remainder of the velocity times the gradient of a
piece is at most a gauge power times `N ^ (-2 - 4β)`. -/
theorem transport_term_arith (m Mβ : ℕ) (N G β Cg CT P γs Cz Gz lgN : ℝ) (hN : 1 ≤ N)
    (hGdef : G = lgN ^ Cg) (hlg : 1 ≤ lgN) (hCT : 0 ≤ CT) (hP1 : 1 ≤ P) (hPG : P ≤ G) (hγ1 : 1 ≤ γs)
    (hγG : γs ≤ G) (hCz : 0 ≤ Cz) (hGz0 : 0 ≤ Gz) (hGz : Gz ≤ Cz * lgN ^ Cz * N ^ β) (hβ : 0 < β)
    (hexpo : (m : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β) :
    2 * (2 ^ m * (CT * P ^ (Mβ + 2) * (2 * (γs * N ^ (-(2 * β)))) ^ (Mβ + 1)) *
        (((m : ℝ) + 1) * (Gz * N ^ (m + 1)))) ≤
      (2 * 2 ^ m * CT * (((m : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) * lgN ^ (Cg * (2 * Mβ + 3) + Cz) *
        N ^ (-2 - 4 * β) := by
  have hG : 1 ≤ G := by linarith
  have hN0 : 0 < N := by linarith
  have hlg0 : 0 ≤ lgN := by linarith
  have hlgpos : 0 < lgN := by linarith
  have hNpow : (N ^ (-(2 * β))) ^ (Mβ + 1) * (N ^ β * N ^ (m + 1)) ≤ N ^ (-2 - 4 * β) := by
    rw [← Real.rpow_natCast (N ^ (-(2 * β))), ← Real.rpow_mul hN0.le, ← Real.rpow_natCast N (m + 1),
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    push_cast
    nlinarith
  have hPpow : P ^ (Mβ + 2) ≤ G ^ (Mβ + 2) := pow_le_pow_left₀ (by linarith) hPG _
  have hγpow : γs ^ (Mβ + 1) ≤ G ^ (Mβ + 1) := pow_le_pow_left₀ (by linarith) hγG _
  have hGG : G ^ (Mβ + 2) * G ^ (Mβ + 1) = lgN ^ (Cg * (2 * Mβ + 3)) := by
    rw [← pow_add, hGdef, ← Real.rpow_natCast, ← Real.rpow_mul hlg0]; congr 1; push_cast; ring
  have e : 2 * (2 ^ m * (CT * P ^ (Mβ + 2) * (2 * (γs * N ^ (-(2 * β)))) ^ (Mβ + 1)) *
      (((m : ℝ) + 1) * (Gz * N ^ (m + 1)))) =
      (2 * 2 ^ m * CT * ((m : ℝ) + 1) * 2 ^ (Mβ + 1)) * (P ^ (Mβ + 2) * γs ^ (Mβ + 1)) * Gz *
        ((N ^ (-(2 * β))) ^ (Mβ + 1) * N ^ (m + 1)) := by ring
  rw [e]
  calc (2 * 2 ^ m * CT * ((m : ℝ) + 1) * 2 ^ (Mβ + 1)) * (P ^ (Mβ + 2) * γs ^ (Mβ + 1)) * Gz *
        ((N ^ (-(2 * β))) ^ (Mβ + 1) * N ^ (m + 1))
      ≤ (2 * 2 ^ m * CT * ((m : ℝ) + 1) * 2 ^ (Mβ + 1)) * (G ^ (Mβ + 2) * G ^ (Mβ + 1)) *
          (Cz * lgN ^ Cz * N ^ β) * ((N ^ (-(2 * β))) ^ (Mβ + 1) * N ^ (m + 1)) := by
        gcongr
    _ = (2 * 2 ^ m * CT * (((m : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) *
        (lgN ^ (Cg * (2 * Mβ + 3)) * lgN ^ Cz) *
          ((N ^ (-(2 * β))) ^ (Mβ + 1) * (N ^ β * N ^ (m + 1))) := by rw [hGG]; ring
    _ ≤ (2 * 2 ^ m * CT * (((m : ℝ) + 1) * Cz) * 2 ^ (Mβ + 1)) *
        (lgN ^ (Cg * (2 * Mβ + 3)) * lgN ^ Cz) *
          N ^ (-2 - 4 * β) := by
        apply mul_le_mul_of_nonneg_left hNpow; positivity
    _ = _ := by rw [← Real.rpow_add hlgpos]

end Layer
end BoussinesqBlowup
