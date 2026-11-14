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
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.Force.Targets.PieceSums
import EulerBlowup.Layer.Products
import EulerBlowup.Layer.Recipe.Tables
import EulerBlowup.Layer.Velocity.Bounds

public import EulerBlowup.Layer.Force.Bound.InsertionLeaks

/-!
# Lemma 4.8 for the ring

The remaining parts of Lemma 4.8: the transport terms (`lemma48_f_ring`) and the `RX` terms
(`cnorm_phase_remainder_forces_le_ring`). Together with the insertion force and the leaks they
bound the good force of every piece by `N ^ (-1 / 2)` and the force of the last piece by `N ^ (-1)`
(`cnorm_good_forces_le_ring`). The insertion force `lemma48_a_ring`, the quadratic swirl part
`lemma48_b_ring` and the leaks `lemma48_d_ring` are in
`EulerBlowup.Layer.Force.Bound.InsertionLeaks`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {g : RingGeom}

/-- Arithmetic step of Lemma 4.8 (f): the product of the factor bounds is at most an explicit
constant times a power of `log N` times `N ^ (-2 - 4β)`. -/
private theorem lemma48_f_ring_s_pot_10_aux_arithE (k Mβ : ℕ)
    (N G β Cg CT Cr' Cw P γs Ts Gz lgN ℓ' cμ : ℝ)
    (hN : 1 ≤ N) (hG : 1 ≤ G) (hGdef : G = lgN ^ Cg) (hlg : 1 ≤ lgN) (hCT : 0 ≤ CT)
    (hCr : 0 ≤ Cr') (hCw : 0 ≤ Cw)
    (hP1 : 1 ≤ P) (hPG : P ≤ G) (hγ1 : 1 ≤ γs) (hγG : γs ≤ G) (hTs0 : 0 ≤ Ts) (hGz0 : 0 ≤ Gz)
    (hGz : Gz ≤ Ts * lgN ^ Ts * N ^ β) (hβ : 0 < β) (hexpo : (k : ℝ) + 1 - 2 * β * Mβ ≤ -2 - 4 * β)
    (hℓ : ℓ' = γs * N ^ (-(2 * β))) (hℓpos : 0 < ℓ') (h2ℓ : 2 * ℓ' ≤ 1) (hcμ : |cμ| ≤ 2 * G ^ 2) :
    2 * (2 ^ k * ((2 ^ k * (CT * P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) * (Cr' * G ^ (k + 1))
        + 2 ^ k * P ^ (k + 1) * (Cw * (2 * ℓ') ^ (Mβ + 1)))
        + 2 ^ k * (|(-1 : ℝ)| * (CT * P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1))) *
          (Cw * (2 * ℓ') ^ (Mβ + 1))
        + |cμ| * (Cw * (2 * ℓ') ^ (Mβ + 1))) * (((k : ℝ) + 1) * (Gz * N ^ k))) ≤
      (2 * 2 ^ k * ((2 ^ k * CT * Cr' + 2 ^ k * Cw + 2 ^ k * CT * Cw + 2 * Cw)) *
        (((k : ℝ) + 1) * Ts) * 2 ^ (Mβ + 1)) *
        lgN ^ (Cg * (2 * Mβ + 3) + Ts + Cg * (k + 1)) * N ^ (-2 - 4 * β) := by
  have hlg0 : 0 ≤ lgN := by linarith
  have hlgpos : 0 < lgN := by linarith
  have hP0 : 0 ≤ P := by linarith
  have h2ℓ0 : 0 ≤ 2 * ℓ' := by linarith
  set CE : ℝ := 2 ^ k * CT * Cr' + 2 ^ k * Cw + 2 ^ k * CT * Cw + 2 * Cw with hCE
  have hGk : 1 ≤ G ^ (k + 1) := one_le_pow₀ hG
  have hPM : P ^ (Mβ + 2) ≤ G ^ (Mβ + 2) := pow_le_pow_left₀ hP0 hPG _
  have hPk : P ^ (k + 1) ≤ G ^ (k + 1) := pow_le_pow_left₀ hP0 hPG _
  have hG2 : G ^ 2 ≤ G ^ (Mβ + 2) := pow_le_pow_right₀ hG (by omega)
  have hGM : 1 ≤ G ^ (Mβ + 2) := one_le_pow₀ hG
  have hS1 : (2 * ℓ') ^ (Mβ + 1) ≤ 1 := pow_le_one₀ h2ℓ0 h2ℓ
  have e1 : |(-1 : ℝ)| = 1 := by norm_num
  rw [e1, one_mul]
  have hKEle : (2 ^ k * (CT * P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) * (Cr' * G ^ (k + 1))
        + 2 ^ k * P ^ (k + 1) * (Cw * (2 * ℓ') ^ (Mβ + 1)))
        + 2 ^ k * (CT * P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) * (Cw * (2 * ℓ') ^ (Mβ + 1))
        + |cμ| * (Cw * (2 * ℓ') ^ (Mβ + 1))
      ≤ (CE * G ^ (k + 1)) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by
    have t1 : 2 ^ k * (CT * P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) * (Cr' * G ^ (k + 1))
        ≤ (2 ^ k * CT * Cr') * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by
      calc _ = (2 ^ k * CT * Cr') * G ^ (k + 1) * P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by ring
        _ ≤ _ := by gcongr
    have t2 : 2 ^ k * P ^ (k + 1) * (Cw * (2 * ℓ') ^ (Mβ + 1))
        ≤ (2 ^ k * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by
      calc _ = (2 ^ k * Cw) * P ^ (k + 1) * 1 * (2 * ℓ') ^ (Mβ + 1) := by ring
        _ ≤ _ := by gcongr
    have t3 : 2 ^ k * (CT * P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) * (Cw * (2 * ℓ') ^ (Mβ + 1))
        ≤ (2 ^ k * CT * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by
      calc _ = (2 ^ k * CT * Cw) * ((2 * ℓ') ^ (Mβ + 1)) * P ^ (Mβ + 2) * (2 * ℓ') ^
            (Mβ + 1) := by ring
        _ ≤ (2 ^ k * CT * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by
            gcongr
            exact hS1.trans hGk
    have t4 : |cμ| * (Cw * (2 * ℓ') ^ (Mβ + 1)) ≤ (2 * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) *
        (2 * ℓ') ^ (Mβ + 1) := by
      calc |cμ| * (Cw * (2 * ℓ') ^ (Mβ + 1)) ≤ (2 * G ^ 2) * (Cw * (2 * ℓ') ^ (Mβ + 1)) :=
            mul_le_mul_of_nonneg_right hcμ (by positivity)
        _ = (2 * Cw) * 1 * G ^ 2 * (2 * ℓ') ^ (Mβ + 1) := by ring
        _ ≤ (2 * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by gcongr
    calc _ ≤ (2 ^ k * CT * Cr') * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)
          + (2 ^ k * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)
          + (2 ^ k * CT * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)
          + (2 * Cw) * G ^ (k + 1) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) :=
          add_le_add (add_le_add (add_le_add t1 t2) t3) t4
      _ = _ := by rw [hCE]; ring
  have hNk : N ^ k ≤ N ^ (k + 1) := pow_le_pow_right₀ hN (by omega)
  have harith := Layer.transport_term_arith k Mβ N G β Cg (CE * G ^ (k + 1)) G γs Ts Gz lgN
      hN hGdef hlg
    (by positivity) hG le_rfl hγ1 hγG hTs0 hGz0 hGz hβ hexpo
  have e2 : (CE * G ^ (k + 1)) = CE * lgN ^ (Cg * ((k : ℝ) + 1)) := by
    rw [hGdef, ← Real.rpow_natCast (lgN ^ Cg) (k + 1), ← Real.rpow_mul hlg0]; push_cast; ring
  calc _ ≤ 2 * (2 ^ k * ((CE * G ^ (k + 1)) * G ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) *
        (((k : ℝ) + 1) * (Gz * N ^ (k + 1)))) := by
        gcongr
    _ = 2 * (2 ^ k * ((CE * G ^ (k + 1)) * G ^ (Mβ + 2) * (2 * (γs * N ^ (-(2 * β)))) ^ (Mβ + 1)) *
          (((k : ℝ) + 1) * (Gz * N ^ (k + 1)))) := by rw [hℓ]
    _ ≤ (2 * 2 ^ k * (CE * G ^ (k + 1)) * (((k : ℝ) + 1) * Ts) * 2 ^ (Mβ + 1)) *
          lgN ^ (Cg * (2 * Mβ + 3) + Ts) * N ^ (-2 - 4 * β) := harith
    _ = (2 * 2 ^ k * CE * (((k : ℝ) + 1) * Ts) * 2 ^ (Mβ + 1)) *
          (lgN ^ (Cg * ((k : ℝ) + 1)) * lgN ^ (Cg * (2 * Mβ + 3) + Ts)) * N ^ (-2 - 4 * β) := by
            rw [e2]; ring_nf
    _ = _ := by rw [← Real.rpow_add hlgpos]; congr 2; ring_nf

/-- The vorticity transport part of the force of piece `j` is the advection by the Taylor remainder
of the velocity plus a smooth function `G` supported in the ball of radius `γ* ℓ` with `C^{m0}` norm
at most `A (log N) ^ e N ^ (-2 - 4β)`. -/
private theorem lemma48_f_ring_s_pot_10_aux_coreE (g : RingGeom)
    (hball : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4))
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (htar : (∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))))) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧ tsupport G ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm p.m0 G ≤ ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) ∧
          ∀ x, Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t x =
            advect (fun y ↦ B.U t y - B.PMU p.M t y)
              (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x + G x := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hR := g.R₀_pos
  have hr0 := g.r₀_pos
  obtain ⟨CT, hCT0, hCT⟩ := Layer.taylor_rem_ball Mβ
  have hexpo := Layer.m0_add_one_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ + 1 := by
    have : (k : ℝ) ≤ (Mβ : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  obtain ⟨Cw, hCw0, hCw⟩ :=
    exists_smooth_radial_weight g Mβ k hkM (-1) (Or.inr (Or.inl rfl))
  choose Cr hCr0 hCr using fun i ↦ radN_weight_bounds i
  set Cr' : ℝ := ∑ i ∈ Finset.range (k + 1), Cr i
  have hCr'0 : 0 ≤ Cr' := Finset.sum_nonneg fun i _ ↦ hCr0 i
  have hCri : ∀ i ≤ k, Cr i ≤ Cr' := fun i hi ↦
    Finset.single_le_sum (f := Cr) (fun i _ ↦ hCr0 i) (Finset.mem_range.mpr (by omega))
  obtain ⟨N₁, htar'⟩ := htar
  choose T hT1 hT using htar'
  set Ts : ℝ := ∑ n ∈ Finset.range (k + 2), T n with hTsdef
  have hTn : ∀ n ≤ k + 1, T n ≤ Ts := fun n hn ↦ by
    rw [hTsdef]
    exact Finset.single_le_sum (f := T) (fun i _ ↦ zero_le_one.trans (hT1 i))
      (Finset.mem_range.mpr (by omega))
  have hTs1 : 1 ≤ Ts := (hT1 0).trans (hTn 0 (by omega))
  have hTs0 : 0 ≤ Ts := by linarith
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by linarith)
  obtain ⟨N₄, hN₄⟩ := Layer.polylog_absorb (4 / g.R₀) Cg (2 * β) (by linarith)
  set CE : ℝ := 2 ^ k * CT * Cr' + 2 ^ k * Cw + 2 ^ k * CT * Cw + 2 * Cw
  set A : ℝ := 2 * 2 ^ k * CE * (((k : ℝ) + 1) * Ts) * 2 ^ (Mβ + 1) with hAdef
  refine ⟨max (max N₁ N₃) N₄, A, Cg * (2 * Mβ + 3) + Ts + Cg * (k + 1), by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₄' : N₄ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hS.gauge
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hS.phase t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1 : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := h1
  have h4ℓ : 4 * ℓ' ≤ g.R₀ := by
    have h1 := hN₄ p.N hN₄'
    rw [← hGdef] at h1
    have hNb : 0 < p.N ^ (2 * β) := Real.rpow_pos_of_pos hNpos _
    have e1 : 4 * ℓ' = (4 * p.gammaStar) * (p.N ^ (2 * β))⁻¹ := by
      rw [hℓ'def, hell, Real.rpow_neg hNpos.le]; ring
    rw [e1, ← div_eq_mul_inv, div_le_iff₀ hNb]
    have h2 : 4 * p.gammaStar ≤ 4 * p.gauge Cg := by linarith
    have h3 : 4 / g.R₀ * p.gauge Cg * g.R₀ = 4 * p.gauge Cg := by field_simp
    calc 4 * p.gammaStar ≤ 4 * p.gauge Cg := h2
      _ = 4 / g.R₀ * p.gauge Cg * g.R₀ := h3.symm
      _ ≤ p.N ^ (2 * β) * g.R₀ := mul_le_mul_of_nonneg_right h1 hR.le
      _ = g.R₀ * p.N ^ (2 * β) := mul_comm _ _
  have hL1' : 1 ≤ (2 * ℓ')⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN' : (2 * ℓ')⁻¹ ≤ p.N := by
    rw [inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  have hxc : g.NodeOK (B.xc t) := hS.wf.node_ok t ht
  obtain ⟨W, hWs, hWeq, hWtay, -, hWrem⟩ := hCw (B.xc t) hxc ℓ' hℓpos h2ℓ h4ℓ
  obtain ⟨U2, hU2s, hU2eq, hU2tay, hU2cn⟩ := lemma48_f_ring_s_pot_10_aux_Ucut B hS.wf t ht hball 1
  obtain ⟨Tc, hTc⟩ : ∃ f : R2 → ℝ, f = fun x ↦ U2 x - Analysis.taylorTrunc Mβ U2 x := ⟨_, rfl⟩
  obtain ⟨Rw, hRw⟩ : ∃ f : R2 → ℝ, f = fun x ↦ W x - Analysis.taylorTrunc Mβ W x := ⟨_, rfl⟩
  obtain ⟨Fω, hFω⟩ : ∃ f : R2 → ℝ, f = Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t :=
    ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ r : ℝ, r = (2 * ℓ')⁻¹ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; exact hL1'
  have hLN : L ≤ p.N := by rw [hLdef]; exact hLN'
  obtain ⟨KT, hKT⟩ : ∃ r : ℝ, r = CT * K.P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := ⟨_, rfl⟩
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  obtain ⟨KW, hKW⟩ : ∃ r : ℝ, r = Cr' * p.gauge Cg ^ (k + 1) := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; positivity
  obtain ⟨KR, hKR⟩ : ∃ r : ℝ, r = Cw * (2 * ℓ') ^ (Mβ + 1) := ⟨_, rfl⟩
  have hKR0 : 0 ≤ KR := by rw [hKR]; positivity
  obtain ⟨PU, hPU⟩ : ∃ r : ℝ, r = K.P ^ (k + 1) := ⟨_, rfl⟩
  have hPU0 : 0 ≤ PU := by rw [hPU]; positivity
  obtain ⟨cμ, hcμ⟩ : ∃ r : ℝ, r = B.mu t * B.rc t := ⟨_, rfl⟩
  obtain ⟨hTcs, hTcb⟩ := lemma48_f_ring_s_pot_10_aux_rem Mβ CT hCT0 hCT p R K Nprev Cg hS hM t ht 1
      U2 hU2s hU2cn ℓ' hℓpos h2ℓ k hkM
  rw [← hTc] at hTcs hTcb
  have hRws : ContDiff ℝ ∞ Rw := by rw [hRw]; exact hWs.sub (Layer.brace_split_aux_taylor Mβ W)
  have hr0G : g.r₀⁻¹ ≤ p.gauge Cg := hS.r0_gauge.2
  have hWb : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v W y| ≤ KW * L ^ v.length := by
    intro v hv y hy
    have hyR : y ∈ Metric.ball (0 : R2) g.R₀ := by
      rw [mem_ball_zero_iff] at hy ⊢; linarith
    have heq := (Filter.EventuallyEq.iteratedPartialDeriv (f := W)
        (g := fun y ↦ g.radN (B.xc t) y ^ (-1 : ℤ)) (x := y)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun u hu ↦ hWeq u hu) v).eq_of_nhds
    rw [heq]
    refine (hCr v.length g (B.xc t) hxc (-1) (Or.inr (Or.inl rfl)) v rfl y hyR).trans ?_
    have hz : g.r₀ ^ ((-1 : ℤ) - (v.length : ℤ)) = (g.r₀⁻¹) ^ (v.length + 1) := by
      rw [show ((-1 : ℤ) - (v.length : ℤ)) = -((v.length + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
          zpow_natCast, inv_pow]
    rw [hz]
    have h1 : (g.r₀⁻¹) ^ (v.length + 1) ≤ p.gauge Cg ^ (v.length + 1) :=
      pow_le_pow_left₀ (by positivity) hr0G _
    have h2 : p.gauge Cg ^ (v.length + 1) ≤ p.gauge Cg ^ (k + 1) := pow_le_pow_right₀ hG1 (by omega)
    have h3 : (1 : ℝ) ≤ L ^ v.length := one_le_pow₀ hL1
    calc Cr v.length * (g.r₀⁻¹) ^ (v.length + 1) ≤ Cr' * p.gauge Cg ^ (k + 1) :=
          mul_le_mul (hCri _ hv) (h1.trans h2) (by positivity) hCr'0
      _ = KW * 1 := by rw [hKW, mul_one]
      _ ≤ KW * L ^ v.length := mul_le_mul_of_nonneg_left h3 hKW0
  have hU2b : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v U2 y| ≤ PU * L ^ v.length := by
    intro v hv y hy
    have hy2 : y ∈ Metric.ball (0 : R2) 2 := by rw [mem_ball_zero_iff] at hy ⊢; linarith
    have hk' : k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm0]; nlinarith
    have h0 := hS.taylorU t ht 1 k hk'
    rw [← hU2cn k] at h0
    have h1 : |iteratedPartialDeriv v U2 y| ≤ K.P ^ (k + 1) :=
      BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (pow_nonneg (by linarith) _) h0 v hv y hy2
    have h3 : (1 : ℝ) ≤ L ^ v.length := one_le_pow₀ hL1
    calc |iteratedPartialDeriv v U2 y| ≤ K.P ^ (k + 1) := h1
      _ = PU * 1 := by rw [hPU, mul_one]
      _ ≤ PU * L ^ v.length := mul_le_mul_of_nonneg_left h3 hPU0
  have hRwb : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v Rw y| ≤ KR * L ^ v.length := by
    intro v hv y hy; rw [hRw, hKR, hLdef]; exact hWrem v hv y hy
  have hTcb' : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v Tc y| ≤ KT * L ^ v.length := by
    intro v hv y hy; rw [hKT, hLdef]; exact hTcb v hv y hy
  obtain ⟨hEs, hEb⟩ := lemma48_f_ring_s_pot_10_aux_E k U2 Tc W Rw ℓ' L KT KW KR PU cμ hL1
      hU2s hTcs hWs hRws
    hKT0 hKW0 hKR0 hPU0 hTcb' hWb hRwb hU2b
  obtain ⟨KE, hKE⟩ : ∃ r : ℝ, r = (2 ^ k * KT * KW + 2 ^ k * PU * KR) + 2 ^ k * (|(-1 : ℝ)| * KT) *
      KR + |cμ| * KR :=
    ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKE]; positivity
  obtain ⟨Et, hEt⟩ : ∃ f : R2 → ℝ, f = fun y ↦
      (Tc y * W y + U2 y * Rw y) + ((-1) * Tc y) * Rw y + cμ * Rw y :=
    ⟨_, rfl⟩
  rw [← hEt] at hEs hEb
  obtain ⟨hnEs, hnEb⟩ := abs_iteratedPartialDeriv_const_mul_le_pow (Metric.ball (0 : R2) (2 * ℓ')) k
      Et (-1) KE L hEs
    (by rw [hKE]; exact hEb)
  obtain ⟨-, ⟨hFωs, hFωsupp, -⟩, -, -⟩ := hT 0 p hp hN₁ R K Nprev hS hA j hj hjM t ht
  rw [← hFω] at hFωs hFωsupp
  obtain ⟨Gz, hGz⟩ : ∃ r : ℝ, r = Ts * Real.log p.N ^ Ts * p.N ^ β := ⟨_, rfl⟩
  have hGz0 : 0 ≤ Gz := by rw [hGz]; positivity
  have hFbω : ∀ n ≤ k + 1, Analysis.cn n Fω ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨-, ⟨-, -, hb⟩, -, -⟩ := hT n p hp hN₁ R K Nprev hS hA j hj hjM t ht
    rw [← hFω] at hb
    have hT0 : 0 ≤ T n := zero_le_one.trans (hT1 n)
    have h0 : 0 ≤ T n * Real.log p.N ^ T n * p.N ^ (p.β + (n : ℝ)) := by positivity
    refine (Layer.cn_le_of_cnorm_le h0 hb).trans ?_
    rw [hp, Real.rpow_add hNpos, Real.rpow_natCast, hGz]
    have h1 : T n ≤ Ts := hTn n hn
    have h2 : Real.log p.N ^ T n ≤ Real.log p.N ^ Ts := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc T n * Real.log p.N ^ T n * (p.N ^ β * p.N ^ n)
        ≤ Ts * Real.log p.N ^ Ts * (p.N ^ β * p.N ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hTs0) (by positivity)
      _ = Ts * Real.log p.N ^ Ts * p.N ^ β * p.N ^ n := by ring
  have hprod := Layer.cnorm_mul_le_of_deriv_bound k Fω (fun y ↦ (-1) * Et y) ℓ' (|(-1 : ℝ)| * KE) L
      hFωs hFωsupp hnEs
    (mul_nonneg (abs_nonneg _) hKE0) hL1 hnEb
  have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i Fω * L ^ (k - i) ≤
      ((k : ℝ) + 1) * (Gz * p.N ^ k) := by
    have heach : ∀ i ∈ Finset.range (k + 1), Analysis.cn i Fω * L ^ (k - i) ≤ Gz * p.N ^ k := by
      intro i hi
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      calc Analysis.cn i Fω * L ^ (k - i) ≤ (Gz * p.N ^ i) * p.N ^ (k - i) :=
            mul_le_mul (hFbω i (by omega)) (pow_le_pow_left₀ (by linarith) hLN _) (by positivity)
              (by positivity)
        _ = Gz * p.N ^ k := by rw [mul_assoc, ← pow_add]; congr 2; omega
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hrc : |cμ| ≤ 2 * p.gauge Cg ^ 2 := by
    have hμ := hS.mu_gauge t ht
    have hx1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by
      have h := PiLp.norm_apply_le (B.xc t) 1
      rwa [Real.norm_eq_abs] at h
    have h1 := abs_le.mp (hx1.trans hxc)
    have hRle := g.R₀_le
    have hrcv : B.rc t = g.r₀ + (B.xc t) 1 := rfl
    have hrc0 : 0 ≤ B.rc t := by rw [hrcv]; linarith
    have hrc2 : B.rc t ≤ 2 * p.gauge Cg := by rw [hrcv]; linarith [hS.r0_gauge.1]
    rw [hcμ, abs_mul, abs_of_nonneg hrc0]
    calc |B.mu t| * B.rc t ≤ p.gauge Cg * (2 * p.gauge Cg) := mul_le_mul hμ hrc2 hrc0
          (by positivity)
      _ = 2 * p.gauge Cg ^ 2 := by ring
  have harith := lemma48_f_ring_s_pot_10_aux_arithE k Mβ p.N (p.gauge Cg) β Cg CT Cr' Cw K.P
      p.gammaStar Ts Gz
    (Real.log p.N) ℓ' cμ hN1 hG1 hGdef hlog1 hCT0 hCr'0 hCw0 hP1 hPG hγs hγG hTs0 hGz0
      (le_of_eq (by rw [hGz])) hβ0
    hexpo (by rw [hℓ'def, hell]) hℓpos h2ℓ hrc
  have hfin : 2 ^ k * (|(-1 : ℝ)| * KE) * ∑ i ∈ Finset.range (k + 1), Analysis.cn i Fω * L ^ (k - i)
      ≤ A * Real.log p.N ^ (Cg * (2 * Mβ + 3) + Ts + Cg * (k + 1)) * p.N ^ (-2 - 4 * β) := by
    have e1 : |(-1 : ℝ)| = 1 := by norm_num
    have h1 : 2 ^ k * (|(-1 : ℝ)| * KE) * ∑ i ∈ Finset.range (k + 1), Analysis.cn i Fω * L ^ (k - i)
        ≤ 2 ^ k * KE * (((k : ℝ) + 1) * (Gz * p.N ^ k)) := by
      rw [e1, one_mul]
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (pow_nonneg zero_le_two _) hKE0)
    have h2 : 2 ^ k * KE * (((k : ℝ) + 1) * (Gz * p.N ^ k)) ≤
        2 * (2 ^ k * KE * (((k : ℝ) + 1) * (Gz * p.N ^ k))) := by
      have : 0 ≤ 2 ^ k * KE * (((k : ℝ) + 1) * (Gz * p.N ^ k)) :=
        mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hKE0)
          (mul_nonneg (by positivity) (mul_nonneg hGz0 (pow_nonneg hNpos.le _)))
      linarith
    refine h1.trans (h2.trans ?_)
    rw [hKE, hKT, hKW, hKR, hPU, hAdef]
    exact harith
  have hrad : ∀ x, B.rad t x = g.radN (B.xc t) x := fun x ↦ rfl
  have hWinv : ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), W x = (B.rad t x)⁻¹ := by
    intro x hx; rw [hWeq x hx, hrad, zpow_neg, zpow_one]
  have hPMinv : ∀ x, B.PMinvR p.M t x = Analysis.taylorTrunc Mβ W x := by
    intro x
    have h1 : (fun y ↦ (B.rad t y)⁻¹) = fun y ↦ g.radN (B.xc t) y ^ (-1 : ℤ) := by cas
    change Analysis.taylorTrunc p.M (fun y ↦ (B.rad t y)⁻¹) x = _
    rw [hM, h1, ← hWtay]
  have hPMrc : ∀ x, B.PMrcOverR p.M t x = B.rc t * Analysis.taylorTrunc Mβ W x := by
    intro x
    have h1 : (fun y ↦ B.rc t / B.rad t y) = fun y ↦ B.rc t * (g.radN (B.xc t) y ^ (-1 : ℤ)) := by
      cas
    change Analysis.taylorTrunc p.M (fun y ↦ B.rc t / B.rad t y) x = _
    rw [hM, h1, lemma48_f_ring_s_pot_10_aux_taylorMul, ← hWtay]
  have hPMU1 : ∀ x, B.PMU p.M t x 1 = Analysis.taylorTrunc Mβ (fun z ↦ B.U t z 1) x := by
    intro x; rw [Layer.PMU_apply_eq_taylorTrunc, hM]
  have hFωz : ∀ x, x ∉ Metric.ball (0 : R2) (2 * ℓ') → Fω x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (by
      have := hFωsupp h; rw [mem_ball_zero_iff] at this ⊢; linarith)
  have hid : ∀ x, Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t x =
      advect (fun y ↦ B.U t y - B.PMU p.M t y)
        (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x +
        Fω x * ((-1) * Et x) := by
    intro x
    have hF : Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t = Fω := hFω.symm
    change advect (fun y ↦ B.U t y - B.PMU p.M t y)
        (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x -
        ((B.U t x 1 / B.rad t x - B.PMU p.M t x 1 * B.PMinvR p.M t x) +
          B.mu t * (B.rc t / B.rad t x - B.PMrcOverR p.M t x)) * Layer.Pres2.realOm R.X
            p.N (piece Pr p
            R Nprev j) t x = _
    rw [hF]
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
    · have hx2 : x ∈ Metric.closedBall (0 : R2) (max 2 (2 * g.R₀)) := by
        rw [mem_ball_zero_iff] at hx
        rw [mem_closedBall_zero_iff]
        exact le_max_of_le_left (by linarith)
      rw [hPMinv x, hPMrc x, hPMU1 x, ← hU2tay Mβ, ← hU2eq x hx2, div_eq_mul_inv, div_eq_mul_inv,
          ← hWinv x hx, hEt, hTc, hRw, hcμ]
      ring
    · rw [hFωz x hx]; ring
  refine ⟨fun x ↦ Fω x * ((-1) * Et x), hFωs.mul hnEs, ?_, ?_, hid⟩
  · exact (tsupport_mul_subset_left (f := Fω) (g := fun x ↦ (-1) * Et x)).trans hFωsupp
  · rw [hm0, hp]
    exact hprod.trans (ENNReal.ofReal_le_ofReal hfin)

/-- Lemma 4.8 (f) on the ring: past a threshold in `N`, the transport parts of the force of piece
`j` have swirl `C^{m0}` norm and velocity-form norm at most `N ^ (-2)`. -/
private theorem lemma48_f_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  have htar := targets_ring g Pr β Cg
  obtain ⟨N₀, A, e, hA0, hcore⟩ := lemma48_f_ring_s_pot_10_aux_coreG g hgeo Pr β Cg htar
  obtain ⟨N₅, A', e', hA0', hcoreE⟩ := lemma48_f_ring_s_pot_10_aux_coreE g hgeo Pr β Cg htar
  obtain ⟨Cv, hCv⟩ := vM_ring_s_cyl_4_aux_p9_KN_cbound hK (Nat.floor (1 / (8 * β)) - 10)
  obtain ⟨N₁, hN₁⟩ := Layer.polylog_absorb (4 * A + 4 * ((Cv : ℝ) + 1) * (A + A')) (max e e')
      (4 * β) (by linarith)
  obtain ⟨N₆, hN₆⟩ := Layer.polylog_absorb (1 / g.R₀) Cg (2 * β) (by linarith)
  refine ⟨max (max (max N₀ N₅) N₁) N₆, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hN₀ : N₀ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₅ : N₅ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₁' : N₁ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₆' : N₆ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hS.gauge
  obtain ⟨hθ, hsm, hsupp, hω⟩ := hcore p hp hN₀ R K Nprev hS hA j hj hjM t ht
  obtain ⟨G, hGs, hGsupp, hGn, hid⟩ := hcoreE p hp hN₅ R K Nprev hS hA j hj hjM t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hm0 : p.m0 = Nat.floor (1 / (8 * β)) - 10 := by unfold Layer.LayerParams.m0; rw [hp]
  have hle : Real.log p.N ^ e ≤ Real.log p.N ^ (max e e') :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  have hle' : Real.log p.N ^ e' ≤ Real.log p.N ^ (max e e') :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  set Y : ℝ := Real.log p.N ^ (max e e') * p.N ^ (-2 - 4 * p.β) with hY
  have hX : A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β) ≤ A * Y := by
    rw [hY, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hA0) (by positivity)
  have hX' : A' * Real.log p.N ^ e' * p.N ^ (-2 - 4 * p.β) ≤ A' * Y := by
    rw [hY, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle' hA0') (by positivity)
  have habs := hN₁ p.N hN₁'
  have hkey : (4 * A + 4 * ((Cv : ℝ) + 1) * (A + A')) * Y ≤ p.N ^ (-(2 : ℝ)) := by
    calc (4 * A + 4 * ((Cv : ℝ) + 1) * (A + A')) * Y
        = ((4 * A + 4 * ((Cv : ℝ) + 1) * (A + A')) * Real.log p.N ^ (max e e')) * p.N ^
          (-2 - 4 * p.β) := by
          linarith
      _ ≤ p.N ^ (4 * β) * p.N ^ (-2 - 4 * p.β) := mul_le_mul_of_nonneg_right habs (by positivity)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos, hp]; congr 1; ring
  have hCv0 : (0 : ℝ) ≤ Cv := Cv.2
  constructor
  · refine hθ.trans (ENNReal.ofReal_le_ofReal (hX.trans ?_))
    have : 0 ≤ (3 * A + 4 * ((Cv : ℝ) + 1) * (A + A')) * Y := by positivity
    nlinarith
  · have hℓR : p.gammaStar * p.ell ≤ g.R₀ := by
      have h1 := hN₆ p.N hN₆'
      have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
      rw [← hGdef] at h1
      have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
      have hNb : 0 < p.N ^ (2 * β) := Real.rpow_pos_of_pos hNpos _
      rw [hell, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ hNb]
      have hR := g.R₀_pos
      have h3 : 1 / g.R₀ * p.gauge Cg * g.R₀ = p.gauge Cg := by field_simp
      calc p.gammaStar ≤ p.gauge Cg := hG.gammaStar
        _ = 1 / g.R₀ * p.gauge Cg * g.R₀ := h3.symm
        _ ≤ p.N ^ (2 * β) * g.R₀ := mul_le_mul_of_nonneg_right h1 hR.le
        _ = g.R₀ * p.N ^ (2 * β) := mul_comm _ _
    have hfun : Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t =
        fun x ↦ advect (fun y ↦ B.U t y - B.PMU p.M t y)
          (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) x + G x :=
      funext hid
    have hFs : ContDiff ℝ ∞ (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t) := by
      rw [hfun]; exact hsm.add hGs
    have hFsupp : tsupport (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t) ⊆
        Metric.closedBall (0 : R2) g.R₀ := by
      rw [hfun]
      refine (tsupport_add _ _).trans ((Set.union_subset hsupp hGsupp).trans ?_)
      exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hℓR)
    have hFc : HasCompactSupport (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) g.R₀) (isClosed_tsupport _) hFsupp
    have hcn : Analysis.cnorm p.m0 (Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev j) j t) ≤
        ENNReal.ofReal ((A + A') * Y) := by
      rw [hfun]
      have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (p.m0 : ℕ∞) f :=
        fun hf ↦ hf.of_le (by exact_mod_cast le_top)
      refine (Analysis.cnorm_add_le (hcast hsm) (hcast hGs)).trans ?_
      refine (add_le_add hω hGn).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hxc : g.NodeOK (B.xc t) := hS.wf.node_ok t ht
    have hv :=
      hCv (B.xc t) hxc _ hFs hFc
          (hFsupp.trans (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])))
    rw [← hm0] at hv
    refine hv.trans ?_
    refine (mul_le_mul_right hcn _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hCv0]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (4 * A + (3 * (Cv : ℝ) + 4) * (A + A')) * Y := by positivity
    nlinarith [hkey]

/-- Envelope hypotheses pass to any larger size `G0'`. -/
private theorem lemma48_g_ring_s_cyl_8_aux_env_mono {rg : RingGeom} {f : R2 → ℝ}
    {ℓ' G0 G0' lam Nl : ℝ} {imax : ℕ}
    (h : EnvHypRing rg f ℓ' G0 lam Nl imax) (hlam0 : 0 ≤ lam) (hG : G0 ≤ G0') :
      EnvHypRing rg f ℓ' G0' lam Nl imax where
  smooth := h.smooth
  supp := h.supp
  G0_nonneg := le_trans h.G0_nonneg hG
  r0inv_le_lam := h.r0inv_le_lam
  lam_le := h.lam_le
  lam_ell := h.lam_ell
  bound := fun i hi ↦ (h.bound i hi).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hG (pow_nonneg hlam0 i)))

/-- The `RX` slot of a presentation: `∑ Q_{l,q} N l RX trig(Φ)` has `C^k` norm at most an explicit
product of the envelope size, `N`, the bound `Brc` on `RX` and `N ^ k`. -/
private theorem lemma48_g_ring_s_cyl_8_aux_slotRX {κ : ℝ} {rg : RingGeom} {B : NodeBackground rg}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (t : ℝ)
    (hPH : PhaseRegimeRing rg (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell)) (hN1 : 1 ≤ p.N)
    (k j : ℕ) (C45 : ℝ) (e45 : ℕ) (hC45 : 0 ≤ C45)
    (h45 : ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (f : R2 → ℝ), ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      Analysis.cnorm k (fun x ↦ f x * Real.sin (Layer.phaseΦ p.N l (R.X t) ϑ x)) ≤
          ENNReal.ofReal (C45 * (p.gammaStar + K.CX) ^ e45 *
            ∑ i ∈ Finset.range (k + 1), Analysis.cn i f * (p.N * l) ^ (k - i)) ∧
        Analysis.cnorm k (fun x ↦ f x * Real.cos (Layer.phaseΦ p.N l (R.X t) ϑ x)) ≤
          ENNReal.ofReal (C45 * (p.gammaStar + K.CX) ^ e45 *
            ∑ i ∈ Finset.range (k + 1), Analysis.cn i f * (p.N * l) ^ (k - i)))
    (Q : Analysis.Pres) (trig : ℝ → ℝ) (htrig : trig = Real.sin ∨ trig = Real.cos)
    (hL : Q.L ≤ 2 ^ j) (hz : ∀ q : Fin 2, Q.g 0 q t = fun _ ↦ 0)
    (G0 : ℝ) (hG0 : 0 ≤ G0)
    (hEnvQ : ∀ (l : ℕ), 1 ≤ l → l ≤ Q.L → ∀ q : Fin 2,
      EnvHypRing rg (Q.g l q t) (p.gammaStar * p.ell) G0 (p.N ^ (2 * p.β)) (p.N * l) k)
    (hsm0 : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (Q.g l q t))
    (hsupp0 : ∀ (l : ℕ) (q : Fin 2), tsupport (Q.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell))
    (hRXs : ContDiff ℝ ∞ (R.RX t)) (Brc : ℝ) (hBrc : 0 ≤ Brc)
    (hRXb : ∀ (v : List (Fin 2)) (y : R2), y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) →
      |iteratedPartialDeriv v (R.RX t) y| ≤ Brc * (p.N ^ (2 * p.β)) ^ v.length) :
    Analysis.cnorm k (fun x ↦ ∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
        Q.g l q t x * (p.N * l * R.RX t x) * trig (Layer.Pres2.phase R.X p.N l q t x)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ j + 1) * 2 * (C45 * (p.gammaStar + K.CX) ^ e45 * (((k : ℝ) + 1) *
        ((2 ^ k * G0 * (p.N * 2 ^ j * Brc)) * (2 ^ (j * k) * p.N ^ (k : ℝ)))))) := by
  have hNpos : 0 < p.N := by linarith
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  set r : ℕ → R2 → ℝ := fun l x ↦ p.N * l * R.RX t x
  have hrs : ∀ l, ContDiff ℝ ∞ (r l) := fun l ↦ contDiff_const.mul hRXs
  have hrb : ∀ (l : ℕ) (v : List (Fin 2)), v.length ≤ k →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v (r l) y| ≤ p.N * l * Brc * (p.N ^ (2 * p.β)) ^ v.length := by
    intro l v _ y hy
    have e1 : iteratedPartialDeriv v (r l) = fun x ↦ p.N * l * iteratedPartialDeriv v (R.RX t) x :=
      Analysis.iterPartial_const_mul _ _ _
    rw [e1]
    dsimp only
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p.N * (l : ℝ))]
    calc p.N * l * |iteratedPartialDeriv v (R.RX t) y| ≤
          p.N * l * (Brc * (p.N ^ (2 * p.β)) ^ v.length) := by
          gcongr; exact hRXb v y hy
      _ = _ := by ring
  set Q' : Analysis.Pres := ⟨Q.L, fun l q s x ↦ Q.g l q s x * r l x⟩
  have hcn : ∀ i ≤ k, ∀ (l : ℕ), 1 ≤ l → l ≤ Q'.L → ∀ q : Fin 2,
      Analysis.cn i (Q'.g l q t) ≤ (2 ^ k * G0 * (p.N * 2 ^ j * Brc)) * p.N ^ (2 * p.β * i) := by
    intro i hi l hl1 hlL q
    have hE := targets_ring_s_cyl_8_aux_envG (hEnvQ l hl1 hlL q) hlam1 (hrs l)
        (by positivity : 0 ≤ p.N * l * Brc)
      (hrb l)
    have hb := hE.bound i hi
    have hlR : (l : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hlL.trans hL
    have hrhs0 : 0 ≤ (2 ^ k * G0 * (p.N * 2 ^ j * Brc)) * p.N ^ (2 * p.β * i) := by positivity
    have hle : 2 ^ k * G0 * (p.N * l * Brc) * (p.N ^ (2 * p.β)) ^ i ≤
        (2 ^ k * G0 * (p.N * 2 ^ j * Brc)) * p.N ^ (2 * p.β * i) := by
      rw [← Real.rpow_natCast (p.N ^ (2 * p.β)) i, ← Real.rpow_mul hNpos.le]
      gcongr
    by_cases htop : Analysis.cnorm i (Q'.g l q t) = ⊤
    · have : ENNReal.ofReal (2 ^ k * G0 * (p.N * l * Brc) * (p.N ^ (2 * p.β)) ^ i) = ⊤ :=
        eq_top_iff.mpr (htop ▸ hb)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (hb.trans (ENNReal.ofReal_le_ofReal hle))
  have hz' : ∀ q : Fin 2, Q'.g 0 q t = fun _ ↦ 0 := by
    intro q; funext x
    change Q.g 0 q t x * r 0 x = 0
    rw [hz q]; simp
  have hsm' : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (Q'.g l q t) := fun l q ↦ (hsm0 l q).mul (hrs l)
  have hsupp' : ∀ (l : ℕ) (q : Fin 2), tsupport (Q'.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun l q ↦ (tsupport_mul_subset_left (f := Q.g l q t) (g := r l)).trans (hsupp0 l q)
  have h := targets_ring_s_cyl_8_aux_slot p R K t hPH hN1 k j C45 e45 hC45 h45 Q' trig htrig hL
      hz' hsm' hsupp'
    _ (by positivity) hcn
  exact h

/-- The envelope bound passes from `C` to any `Cs ≥ max |C| 1`. -/
private theorem lemma48_g_ring_s_cyl_8_aux_envAt_abs (Z : ℕ → Layer.Pres2)
    (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) {C Cs : ℝ} (hCabs : |C| ≤ Cs)
    (hCs1 : 1 ≤ Cs)
    (hlog1 : 1 ≤ Real.log p.N) (hN : 0 < p.N) (hν : 0 ≤ B.nu κ p.N) (i m : ℕ) (t : ℝ)
    (hE0 : 0 ≤ envScale p R i t) (h : EnvBoundAt Z p κ B R C i m t) :
      EnvBoundAt Z p κ B R Cs i m t := by
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hs : 0 ≤ envScale p R i t * Layer.lamPow p m := by
    unfold Layer.lamPow; exact mul_nonneg hE0 (Real.rpow_nonneg hN.le _)
  have hCC : C * Real.log p.N ^ C ≤ Cs * Real.log p.N ^ Cs := by
    rcases le_or_gt C 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · have h1 : C ≤ Cs := le_trans (le_abs_self _) hCabs
      exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
  have hc : C * Real.log p.N ^ C * (envScale p R i t * Layer.lamPow p m) ≤
      Cs * Real.log p.N ^ Cs * (envScale p R i t * Layer.lamPow p m) :=
        mul_le_mul_of_nonneg_right hCC hs
  constructor
  · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m
        = C * Real.log p.N ^ C * (envScale p R i t * Layer.lamPow p m) := by ring
      _ ≤ Cs * Real.log p.N ^ Cs * (envScale p R i t * Layer.lamPow p m) := hc
      _ = _ := by ring
  · refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    have hl : 0 ≤ B.nu κ p.N * l := by positivity
    calc B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R i t * Layer.lamPow p m)
        = B.nu κ p.N * l * (C * Real.log p.N ^ C * (envScale p R i t * Layer.lamPow p m)) := by ring
      _ ≤ B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * (envScale p R i t * Layer.lamPow p m)) :=
          mul_le_mul_of_nonneg_left hc hl
      _ = _ := by ring

/-- Arithmetic step of Lemma 4.8 (g): the product of the factor bounds is at most an explicit
constant times a power of `log N` times `N ^ (-3)`. -/
private theorem lemma48_g_ring_s_cyl_8_aux_arith (N L β γs CX C45 C₁ CR W Cg : ℝ)
    (k Mβ j e45 eR : ℕ)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ L)
    (hγs0 : 0 ≤ γs) (hγs : γs ≤ L ^ Cg) (hCX0 : 0 ≤ CX) (hCX : CX ≤ L ^ Cg)
    (hC45 : 0 ≤ C45) (hC₁ : 1 ≤ C₁) (hCR : 0 ≤ CR) (hW0 : 0 ≤ W) (hW : W ≤ N * L ^ Cg * 2 ^ Mβ)
    (hj : j ≤ Mβ) (hexp : 1 + β + k - 2 * β * ((Mβ : ℝ) + 1) ≤ -3) :
    ((2 : ℝ) ^ j + 1) * 2 * (C45 * (γs + CX) ^ e45 * (((k : ℝ) + 1) *
        ((2 ^ k * (W * (C₁ * L ^ C₁ * (64 * N ^ (-1 + β)))) *
          (N * 2 ^ j * (CR * (L ^ Cg) ^ eR * (γs * N ^ (-(2 * β))) ^ (Mβ + 1)))) * (2 ^ (j * k) *
            N ^ (k : ℝ))))) ≤
      (((2 : ℝ) ^ Mβ + 1) * 2 * C45 * 2 ^ e45 * ((k : ℝ) + 1) * 2 ^ k * 2 ^ Mβ * C₁ * 64 * 2 ^
        Mβ * CR * 2 ^ (Mβ * k)) *
        L ^ (Cg * e45 + Cg + C₁ + Cg * eR + Cg * ((Mβ : ℝ) + 1)) * N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hgauge := Layer.piece_size_th_aux_gauge L Cg γs CX e45 hL0 hγs0 hCX0 hγs hCX
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) hj
  have h2jk : (2 : ℝ) ^ (j * k) ≤ 2 ^ (Mβ * k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k hj)
  have hρ : (γs * N ^ (-(2 * β))) ^ (Mβ + 1) ≤
      (L ^ Cg) ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
    rw [mul_pow]
    have : (N ^ (-(2 * β))) ^ (Mβ + 1) = N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγs0 hγs _) (by positivity)
  have hNprod : N * N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ) ≤
      N ^ (-3 : ℝ) := by
    have e : N * N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ) =
        N ^ (1 : ℝ) * N ^ (-1 + β) * N ^ (1 : ℝ) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) *
          N ^ (k : ℝ) := by
      norm_num
    rw [e, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hLprod : L ^ (Cg * e45) * L ^ Cg * L ^ C₁ * ((L ^ Cg) ^ eR * (L ^ Cg) ^ (Mβ + 1)) =
      L ^ (Cg * e45 + Cg + C₁ + Cg * eR + Cg * ((Mβ : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (L ^ Cg) eR, ← Real.rpow_natCast (L ^ Cg) (Mβ + 1),
      ← Real.rpow_mul hL0, ← Real.rpow_mul hL0, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
      ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1; push_cast; ring
  calc ((2 : ℝ) ^ j + 1) * 2 * (C45 * (γs + CX) ^ e45 * (((k : ℝ) + 1) *
        ((2 ^ k * (W * (C₁ * L ^ C₁ * (64 * N ^ (-1 + β)))) *
          (N * 2 ^ j * (CR * (L ^ Cg) ^ eR * (γs * N ^ (-(2 * β))) ^ (Mβ + 1)))) * (2 ^ (j * k) *
            N ^ (k : ℝ)))))
      ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * (C45 * (2 ^ e45 * L ^ (Cg * e45)) * (((k : ℝ) + 1) *
        ((2 ^ k * ((N * L ^ Cg * 2 ^ Mβ) * (C₁ * L ^ C₁ * (64 * N ^ (-1 + β)))) *
          (N * 2 ^ Mβ * (CR * (L ^ Cg) ^ eR *
            ((L ^ Cg) ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)))))) *
            (2 ^ (Mβ * k) * N ^ (k : ℝ))))) := by
        gcongr
    _ = (((2 : ℝ) ^ Mβ + 1) * 2 * C45 * 2 ^ e45 * ((k : ℝ) + 1) * 2 ^ k * 2 ^ Mβ * C₁ * 64 * 2 ^
        Mβ * CR * 2 ^ (Mβ * k)) *
          (L ^ (Cg * e45) * L ^ Cg * L ^ C₁ * ((L ^ Cg) ^ eR * (L ^ Cg) ^ (Mβ + 1))) *
          (N * N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ)) := by ring
    _ ≤ (((2 : ℝ) ^ Mβ + 1) * 2 * C45 * 2 ^ e45 * ((k : ℝ) + 1) * 2 ^ k * 2 ^ Mβ * C₁ * 64 * 2 ^
        Mβ * CR * 2 ^ (Mβ * k)) *
          L ^ (Cg * e45 + Cg + C₁ + Cg * eR + Cg * ((Mβ : ℝ) + 1)) * N ^ (-3 : ℝ) := by
        rw [hLprod]
        gcongr

/-- Lemma 4.8 (g) on the ring: past a threshold in `N`, the `RX` parts of the force of piece `j`
have swirl `C^{m0}` norm and velocity-form norm at most `N ^ (-2)`. -/
theorem cnorm_phase_remainder_forces_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set Cg' : ℝ := max Cg 0
  have hCg'0 : 0 ≤ Cg' := le_max_right _ _
  obtain ⟨N₁, hE⟩ := envBound_recipe_ring g Pr β Cg' hCg'0
  obtain ⟨N₂, hEH⟩ := row_G3_aux_envHyp g Pr β Cg'
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le_ring g k
  obtain ⟨CR, hCR0, eR, hRX⟩ := targets_ring_s_cyl_8_aux_RX g Mβ Cg'
  obtain ⟨CK, hCK⟩ := vM_ring_s_cyl_4_aux_p9_KN_cbound hK k
  have hex : ∀ i j : ℕ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg' → AmpBound p R → j + 1 ≤ p.M + 1 → ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R C (j + 1) i t :=
          fun i j ↦ hE i (j + 1) (Nat.le_add_left 1 j)
  choose Cenv hCenv using hex
  set Cs : ℝ := 1 + ∑ j ∈ Finset.range Mβ, ∑ i ∈ Finset.range (k + 1), |Cenv i j| with hCsdef
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range Mβ, ∑ i ∈ Finset.range (k + 1), |Cenv i j| :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hCs1 : 1 ≤ Cs := by rw [hCsdef]; linarith
  have hCi : ∀ i ≤ k, ∀ j < Mβ, |Cenv i j| ≤ Cs := by
    intro i hi j hj
    have h1 : |Cenv i j| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i j| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i j)) (Finset.mem_range.mpr (by omega))
    have h2 : ∑ i ∈ Finset.range (k + 1), |Cenv i j| ≤ ∑ j ∈ Finset.range Mβ,
        ∑ i ∈ Finset.range (k + 1), |Cenv i j| :=
      Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (Cenv i j))
        (Finset.mem_range.mpr hj)
    rw [hCsdef]; linarith
  set A : ℝ := ((2 : ℝ) ^ Mβ + 1) * 2 * C45 * 2 ^ e45 * ((k : ℝ) + 1) * 2 ^ k * 2 ^ Mβ * Cs * 64 *
      2 ^ Mβ * CR * 2 ^ (Mβ * k)
  set a : ℝ := Cg' * e45 + Cg' + Cs + Cg' * eR + Cg' * ((Mβ : ℝ) + 1)
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨N₃, habsorb⟩ := Layer.polylog_absorb (A + (CK : ℝ) * A) a 1 zero_lt_one
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro p hp hpN κ B R K Nprev hR0 hA j hj1 hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hpN
  have hR := targets_ring_s_cyl_8_aux_recipeMono p R K Nprev (le_max_left Cg 0) hR0
  have hG := hR.gauge
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hPH := hR.phase t ht
  have hγ1 : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hCX0 : 0 ≤ K.CX := K.CX_pos.le
  have hρpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
  have hρ1 : p.gammaStar * p.ell ≤ 1 := le_trans hPH.ℓ'_le (min_le_left _ _)
  have hρR : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    le_trans hPH.ℓ'_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := by linarith
  have hlamell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    have : p.N ^ (2 * p.β) * p.ell = 1 := by
      unfold Layer.LayerParams.ell; rw [← Real.rpow_add hNpos]; simp
    calc (1 : ℝ) ≤ p.gammaStar := hγ1
      _ = p.N ^ (2 * p.β) * p.ell * p.gammaStar := by rw [this, one_mul]
      _ = p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by ring
  obtain ⟨hnu0, hnu⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg' hG
  obtain ⟨hEs0, hEs1, _, hgr⟩ := targets_ring_s_cyl_8_aux_envScale p R hA t ht j hj1 hN1
  have hEle : envScale p R j t ≤ 64 * p.N ^ (-1 + p.β) := hEs1.trans hgr
  obtain ⟨hLth, hLom, -, -, hzT, hzO, -, -⟩ := piece_bands_ring Pr p R Nprev j hj1
  have hsmp := fun l q ↦ piece_smooth_ring Pr β Cg' p hp R K Nprev hR j hj1 t ht l q
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg' hR t ht
  set P := piece Pr p R Nprev j
  have hgsT : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) := fun l q ↦ (hsmp l q).1.1
  have hgsO : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) := fun l q ↦ (hsmp l q).2.1.1
  have hspT : ∀ (l : ℕ) (q : Fin 2), tsupport (P.th.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun l q ↦ (hsuppAll j hj1 l q).1.trans hseed
  have hspO : ∀ (l : ℕ) (q : Fin 2), tsupport (P.om.g l q t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun l q ↦ (hsuppAll j hj1 l q).2.1.trans hseed
  have hcell : ∀ m ≤ k, EnvBoundAt (pieces Pr p R Nprev) p κ B R Cs j m t := by
    intro m hm
    have h := hCenv m (j - 1) p hp hN₁ R K Nprev hR hA (by omega) t ht
    rw [Nat.sub_add_cancel hj1] at h
    exact lemma48_g_ring_s_cyl_8_aux_envAt_abs _ p R (hCi m hm (j - 1) (by omega)) hCs1 hlog1 hNpos
        hnu0 j m t hEs0 h
  have hEnv := fun (l : ℕ) (hl : 1 ≤ l) (q : Fin 2) ↦
      hEH p hp hN₂ R K Nprev hR Cs j k hj1 t ht hcell l hl q
  have hG0θle : max 0 (Cs * Real.log p.N ^ Cs * envScale p R j t) ≤
      1 * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β))) := by
    rw [one_mul]; refine max_le (by positivity) ?_; gcongr
  have hEnvθ : ∀ (l : ℕ), 1 ≤ l → l ≤ P.th.L → ∀ q : Fin 2,
      EnvHypRing g (P.th.g l q t) (p.gammaStar * p.ell)
        (1 * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β))))
        (p.N ^ (2 * p.β)) (p.N * l) k := fun l hl _ q ↦
    lemma48_g_ring_s_cyl_8_aux_env_mono (hEnv l hl q).1 hlam0 hG0θle
  have hEnvω : ∀ (l : ℕ), 1 ≤ l → l ≤ P.om.L → ∀ q : Fin 2,
      EnvHypRing g (P.om.g l q t) (p.gammaStar * p.ell)
        ((B.nu κ p.N * 2 ^ j) * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β))))
          (p.N ^ (2 * p.β)) (p.N * l) k := by
    intro l hl hlL q
    refine lemma48_g_ring_s_cyl_8_aux_env_mono (hEnv l hl q).2 hlam0 (max_le (by positivity) ?_)
    have hlR : (l : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hlL.trans hLom
    calc B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R j t)
        ≤ B.nu κ p.N * 2 ^ j * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β))) := by gcongr
      _ = _ := by ring
  have hXs := src_rows_smooth_ring_aux_X R t
  have hPMU : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ B.PMU p.M t x i) := by
    intro i
    have : (fun x ↦ B.PMU p.M t x i) = Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) := by
      funext x; fin_cases i <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
    rw [this]; exact Layer.brace_split_aux_taylor _ _
  have hadv : ContDiff ℝ ∞ (advect (B.PMU p.M t) (R.X t)) := by
    change ContDiff ℝ ∞ (fun x ↦
        (B.PMU p.M t x) 0 * pd 0 (R.X t) x + (B.PMU p.M t x) 1 * pd 1 (R.X t) x)
    exact ((hPMU 0).mul (contDiff_top_partialDeriv (i := 0) hXs)).add
        ((hPMU 1).mul (contDiff_top_partialDeriv (i := 1) hXs))
  have hRXs : ContDiff ℝ ∞ (R.RX t) := by
    change ContDiff ℝ ∞ (fun x ↦ advect (B.PMU p.M t) (R.X t) x -
      Analysis.taylorTrunc p.M (advect (B.PMU p.M t) (R.X t)) x)
    exact hadv.sub (Layer.brace_split_aux_taylor _ _)
  set Brc : ℝ := CR * p.gauge Cg' ^ eR * (p.gammaStar * p.ell) ^ (p.M + 1) with hBrc
  have hG1 : 1 ≤ p.gauge Cg' := le_trans K.P_one hG.P
  have hBrc0 : 0 ≤ Brc := by positivity
  have hRXb : ∀ (v : List (Fin 2)) (y : R2), y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) →
      |iteratedPartialDeriv v (R.RX t) y| ≤ Brc * (p.N ^ (2 * p.β)) ^ v.length := by
    intro v y hy
    have h1 := hRX p hM R K Nprev hR t ht _ hρpos hρ1 v y hy
    have h2 := Layer.zpow_le_pow_mul_pow _ (p.N ^ (2 * p.β)) hρpos hlamell Mβ v.length
    rw [← hM] at h1 h2
    calc |iteratedPartialDeriv v (R.RX t) y| ≤ CR * p.gauge Cg' ^ eR * (p.gammaStar * p.ell) ^
          ((p.M : ℤ) + 1 - v.length) := h1
      _ ≤ CR * p.gauge Cg' ^ eR *
          ((p.gammaStar * p.ell) ^ (p.M + 1) * (p.N ^ (2 * p.β)) ^ v.length) := by gcongr
      _ = _ := by rw [hBrc]; ring
  have h45t := fun (l : ℕ) (hl : 1 ≤ l) (ϑ : ℝ) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
      (hfs : tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) ↦
    h45 (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl ϑ f hf hfs
  have hG0θ0 : 0 ≤ 1 * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β))) := by positivity
  have hG0ω0 : 0 ≤ (B.nu κ p.N * 2 ^ j) * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β))) := by
    positivity
  have hθ := lemma48_g_ring_s_cyl_8_aux_slotRX p R K t hPH hN1 k j C45 e45 hC45 h45t P.th
      Real.cos (Or.inr rfl)
    hLth (fun q ↦ hzT q t) (1 * (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β)))) hG0θ0
      hEnvθ hgsT hspT hRXs
    Brc hBrc0 hRXb
  have hω := lemma48_g_ring_s_cyl_8_aux_slotRX p R K t hPH hN1 k j C45 e45 hC45 h45t P.om
      Real.sin (Or.inl rfl)
    hLom (fun q ↦ hzO q t) ((B.nu κ p.N * 2 ^ j) *
      (Cs * Real.log p.N ^ Cs * (64 * p.N ^ (-1 + p.β)))) hG0ω0 hEnvω
    hgsO hspO hRXs Brc hBrc0 hRXb
  have hexpo := Layer.one_add_beta_add_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hgaugeEq : p.gauge Cg' = Real.log p.N ^ Cg' := rfl
  have hellEq : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hW1 : (1 : ℝ) ≤ p.N * Real.log p.N ^ Cg' * 2 ^ Mβ := by
    have h1 : (1 : ℝ) ≤ Real.log p.N ^ Cg' := Real.one_le_rpow hlog1 hCg'0
    have h2 : (1 : ℝ) ≤ 2 ^ Mβ := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ p.N * Real.log p.N ^ Cg' * 2 ^ Mβ := by gcongr
  have hWν : B.nu κ p.N * 2 ^ j ≤ p.N * Real.log p.N ^ Cg' * 2 ^ Mβ := by
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) hjMβ
    calc B.nu κ p.N * 2 ^ j ≤ (p.N * p.gauge Cg') * 2 ^ Mβ := by gcongr
      _ = _ := by rw [hgaugeEq]
  have harθ := lemma48_g_ring_s_cyl_8_aux_arith p.N (Real.log p.N) p.β p.gammaStar K.CX C45 Cs CR 1
      Cg' k Mβ j e45 eR
    hN1 hlog1 hγ0 hG.gammaStar hCX0 hG.CX hC45 hCs1 hCR0 zero_le_one hW1 hjMβ
      (by rw [hp]; exact hexpo)
  have harω := lemma48_g_ring_s_cyl_8_aux_arith p.N (Real.log p.N) p.β p.gammaStar K.CX C45 Cs CR
      (B.nu κ p.N * 2 ^ j)
    Cg' k Mβ j e45 eR hN1 hlog1 hγ0 hG.gammaStar hCX0 hG.CX hC45 hCs1 hCR0 (by positivity) hWν hjMβ
    (by rw [hp]; exact hexpo)
  have habs := habsorb p.N hN₃
  have hla0 : 0 ≤ Real.log p.N ^ a := Real.rpow_nonneg hlog0 _
  have hAabs : A * Real.log p.N ^ a * p.N ^ (-3 : ℝ) ≤ p.N ^ (-(2 : ℝ)) := by
    have h1 : A * Real.log p.N ^ a ≤ p.N ^ (1 : ℝ) := by
      have : A * Real.log p.N ^ a ≤ (A + (CK : ℝ) * A) * Real.log p.N ^ a :=
        mul_le_mul_of_nonneg_right (by have h0 : 0 ≤ (CK : ℝ) * A := (by positivity); linarith) hla0
      exact this.trans habs
    calc A * Real.log p.N ^ a * p.N ^ (-3 : ℝ) ≤ p.N ^ (1 : ℝ) * p.N ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
  have hCKabs : (CK : ℝ) * (A * Real.log p.N ^ a * p.N ^ (-3 : ℝ)) ≤ p.N ^ (-(2 : ℝ)) := by
    have h1 : (CK : ℝ) * A * Real.log p.N ^ a ≤ p.N ^ (1 : ℝ) := by
      have : (CK : ℝ) * A * Real.log p.N ^ a ≤ (A + (CK : ℝ) * A) * Real.log p.N ^ a :=
        mul_le_mul_of_nonneg_right (by linarith) hla0
      exact this.trans habs
    calc (CK : ℝ) * (A * Real.log p.N ^ a * p.N ^ (-3 : ℝ)) =
          ((CK : ℝ) * A * Real.log p.N ^ a) * p.N ^ (-3 : ℝ) := by ring
      _ ≤ p.N ^ (1 : ℝ) * p.N ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = p.N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num
  have hBrcEq : Brc = CR * (Real.log p.N ^ Cg') ^ eR *
      (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (Mβ + 1) := by
    cas
  rw [hm0]
  constructor
  · have hreal : Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev j) j t =
        fun x ↦ ∑ l ∈ Finset.range (P.th.L + 1), ∑ q : Fin 2,
          P.th.g l q t x * (p.N * l * R.RX t x) *
            Real.cos (Layer.Pres2.phase R.X p.N l q t x) := rfl
    rw [hreal]
    refine hθ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hBrcEq]
    exact harθ.trans hAabs
  · set F : R2 → ℝ := fun x ↦ ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
        P.om.g l q t x * (p.N * l * R.RX t x) *
          Real.sin (Layer.Pres2.phase R.X p.N l q t x) with hFdef
    have hreal : Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev j) j t = fun x ↦ -F x := rfl
    have hFcn : Analysis.cnorm k (fun x ↦ -F x) ≤
        ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-3 : ℝ)) := by
      refine Layer.cnorm_neg_le (by positivity)
          (hω.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [hBrcEq]; exact harω
    have hph := fun l q ↦ (targets_ring_s_cyl_8_aux_phaseSmooth R p.N l q t).2
    have hterm : ∀ l ∈ Finset.range (P.om.L + 1), ∀ q : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ P.om.g l q t x * (p.N * l * R.RX t x) *
          Real.sin (Layer.Pres2.phase R.X p.N l q t x)) ∧
        tsupport (fun x ↦ P.om.g l q t x * (p.N * l * R.RX t x) *
          Real.sin (Layer.Pres2.phase R.X p.N l q t x)) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      intro l _ q
      refine ⟨((hgsO l q).mul (contDiff_const.mul hRXs)).mul (hph l q), ?_⟩
      exact (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans (hspO l q)
    have hFs : ContDiff ℝ ∞ (fun x ↦ -F x) :=
      (ContDiff.sum fun l hl ↦ ContDiff.sum fun q _ ↦ (hterm l hl q).1).neg
    have hFsupp : tsupport (fun x ↦ -F x) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      rw [show (fun x ↦ -F x) = -F from rfl, tsupport_neg, hFdef]
      exact Layer.tsupport_finset_sum_subset _ _ _ fun l hl ↦
        Layer.tsupport_finset_sum_subset _ _ _ fun q _ ↦ (hterm l hl q).2
    have hFsupp' : tsupport (fun x ↦ -F x) ⊆ Metric.closedBall (0 : R2) g.R₀ :=
      hFsupp.trans (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])))
    have hFc : HasCompactSupport (fun x ↦ -F x) :=
      (isCompact_closedBall (0 : R2) g.R₀).of_isClosed_subset (isClosed_tsupport _) hFsupp'
    have hKN := hCK (B.xc t) (hR.wf.node_ok t ht) (fun x ↦ -F x) hFs hFc hFsupp'
    rw [hreal]
    change velCnormRing g (B.xc t) k (KN Kop (B.xc t) (fun x ↦ -F x)) ≤ _
    refine hKN.trans ?_
    calc (CK : ℝ≥0∞) * Analysis.cnorm k (fun x ↦ -F x)
        ≤ (CK : ℝ≥0∞) * ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-3 : ℝ)) := by gcongr
      _ = ENNReal.ofReal ((CK : ℝ) * (A * Real.log p.N ^ a * p.N ^ (-3 : ℝ))) := by norm_num
      _ ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := ENNReal.ofReal_le_ofReal hCKabs

/-- The whole swirl force of piece `j` has `C^{m0}` norm at most `N⁻¹ + 6 N ^ (-2)`, summing parts
(b) to (g). -/
private theorem lemma48_ring_s_pot_9_aux_gamma (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgG B Kop R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ))) := by
  obtain ⟨N₁, C₁, hb⟩ := lemma48_b_ring g Pr β Cg
  obtain ⟨N₂, hd⟩ := lemma48_d_ring g Kop hK Pr β Cg hCg
  obtain ⟨N₃, he⟩ := cnorm_torque_stretch_remainders_le_ring g Kop hK Pr β Cg
      (RingGeom.closedBall_two_subset g)
  obtain ⟨N₄, hf⟩ := lemma48_f_ring g Kop hK Pr β Cg (RingGeom.closedBall_two_subset g)
  obtain ⟨N₅, hg⟩ := cnorm_phase_remainder_forces_le_ring g Kop hK Pr β Cg
  have hr := FgParts_reg_ring_aux_core g Kop hK Pr β Cg
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) N₅, ?_⟩
  intro p hβ hN κ B R K Nprev hR hGl hA j hj1 hjM t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩, hN₅⟩ := hN
  have hN0 : 0 < p.N := p.N_pos
  obtain ⟨-, hquad⟩ := hb p hβ hN₁ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨hls, hlo, hbr, -, -, -⟩ := hd p hβ hN₂ R K Nprev hR hGl hA j hj1 hjM t ht
  obtain ⟨hta, -, -⟩ := he p hβ hN₃ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨htr, -⟩ := hf p hβ hN₄ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨hrx, -⟩ := hg p hβ hN₅ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨⟨hTh, hPMTh, -, -⟩, ⟨r1, -, -⟩, ⟨r2, -, -⟩, ⟨r3, -, -⟩, ⟨r4, -, -⟩, ⟨r5, -, -⟩,
      ⟨r6, -, -⟩, ⟨r7, -, -⟩, -⟩ :=
    hr p hβ R K Nprev hR hGl j hj1 hjM t ht
  set Z := pieceFam Pr p R Nprev j
  let G : ℕ → R2 → ℝ := fun i ↦ match i with
    | 0 => Def46r.FgG_quad B R p.N Z j t
    | 1 => Def46r.FgG_leakSelf B Kop R p.N Z j t
    | 2 => Def46r.FgG_leakOlder B Kop R p.N Z j t
    | 3 => advect (fun y ↦ Def46r.vEx B Kop R p.N (Z j) t y - Def46r.vMf B R p.N (Z j) t y) (B.Th t)
    | 4 => advect (Def46r.vMf B R p.N (Z j) t) (fun y ↦ B.Th t y - B.PMTh p.M t y)
    | 5 => Def46r.FgG_transport B R p.N Z j t
    | _ => Def46r.FgG_RX B R p.N Z j t
  have hdTh : ∀ x, DifferentiableAt ℝ (B.Th t) x :=
    fun x ↦ (hTh.differentiable (by simp)).differentiableAt
  have hdPM : ∀ x, DifferentiableAt ℝ (B.PMTh p.M t) x :=
    fun x ↦ (hPMTh.differentiable (by simp)).differentiableAt
  have hpd : ∀ (i : Fin 2) (x : R2), pd i (fun y ↦ B.Th t y - B.PMTh p.M t y) x =
      pd i (B.Th t) x - pd i (B.PMTh p.M t) x := by
    intro i x
    unfold pd
    rw [fderiv_fun_sub (hdTh x) (hdPM x)]
    rfl
  have hbrace : ∀ x, Def46r.FgG_brace B Kop R p.N Z j t x = G 3 x + G 4 x := by
    intro x
    simp only [G, Def46r.FgG_brace, advect, PiLp.sub_apply, hpd]
    ring
  have hsum : Def46r.FgG B Kop R p.N Z j t = fun x ↦ ∑ i ∈ Finset.range 7, G i x := by
    funext x
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    change Def46r.FgG B Kop R p.N Z j t x = G 0 x + G 1 x + G 2 x + G 3 x + G 4 x + G 5 x + G 6 x
    unfold Def46r.FgG
    rw [hbrace x]
    simp only [G]
    ring
  have hk : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ p.m0 f :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have hreg : ∀ i < 7, ContDiff ℝ p.m0 (G i) := by
    intro i hi
    interval_cases i
    · exact hk r1
    · exact hk r2
    · exact hk r3
    · exact hk r4
    · exact hk r5
    · exact hk r6
    · exact hk r7
  rw [hsum]
  refine (Analysis.cnorm_finset_sum_le p.m0 G 7 hreg).trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : 0 ≤ p.N ^ (-(1 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  have h2 : 0 ≤ p.N ^ (-(2 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  calc Analysis.cnorm p.m0 (G 0) + Analysis.cnorm p.m0 (G 1) + Analysis.cnorm p.m0 (G 2) +
        Analysis.cnorm p.m0 (G 3) +
        Analysis.cnorm p.m0 (G 4) + Analysis.cnorm p.m0 (G 5) + Analysis.cnorm p.m0 (G 6)
      ≤ ENNReal.ofReal (p.N ^ (-(1 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
          have c0 : Analysis.cnorm p.m0 (G 0) ≤ ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := hquad
          have c1 : Analysis.cnorm p.m0 (G 1) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := hls
          have c2 : Analysis.cnorm p.m0 (G 2) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := hlo
          have c3 : Analysis.cnorm p.m0 (G 3) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := hbr
          have c4 : Analysis.cnorm p.m0 (G 4) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := hta
          have c5 : Analysis.cnorm p.m0 (G 5) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := htr
          have c6 : Analysis.cnorm p.m0 (G 6) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := hrx
          gcongr
    _ = ENNReal.ofReal (p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ))) := by
          rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (by positivity) h2,
            ← ENNReal.ofReal_add (by positivity) h2, ← ENNReal.ofReal_add (by positivity) h2,
            ← ENNReal.ofReal_add (by positivity) h2, ← ENNReal.ofReal_add (by positivity) h2]
          ring_nf

/-- The velocity form of the whole vorticity force of piece `j` has norm at most
`N ^ (-1/2) / 10 + N⁻¹ + 8 N ^ (-2)`. -/
private theorem lemma48_ring_s_pot_9_aux_omega (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO B Kop R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10 + p.N ^ (-(1 : ℝ)) + 8 * p.N ^ (-(2 : ℝ))) := by
  obtain ⟨N₁, C₁, hc⟩ := cnorm_quad_vorticity_le_ring g Kop hK Pr β Cg
  obtain ⟨N₂, C₂, hb⟩ := cnorm_bilinear_zero_mode_le g Pr β Cg
  obtain ⟨N₃, hd⟩ := lemma48_d_ring g Kop hK Pr β Cg hCg
  obtain ⟨N₄, he⟩ := cnorm_torque_stretch_remainders_le_ring g Kop hK Pr β Cg
      (RingGeom.closedBall_two_subset g)
  obtain ⟨N₆, hf⟩ := lemma48_f_ring g Kop hK Pr β Cg (RingGeom.closedBall_two_subset g)
  obtain ⟨N₇, hg⟩ := cnorm_phase_remainder_forces_le_ring g Kop hK Pr β Cg
  have hr := FgParts_reg_ring_aux_core g Kop hK Pr β Cg
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hk
  obtain ⟨CK, hCK⟩ := exists_velCnormRing_KN_le hK k
  obtain ⟨N₉, hN₉⟩ := Layer.polylog_absorb ((CK : ℝ) * |C₂|) (C₂ + 3 * Cg) (3 / 4) (by norm_num)
  refine ⟨max (max (max (max N₁ N₂) (max N₃ N₄)) (max N₆ N₇)) (max N₉ (Real.exp 1)), ?_⟩
  intro p hβ hN κ B R K Nprev hR hGl hA j hj1 hjM t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩, hN₆, hN₇⟩, hN₉', hNe⟩ := hN
  have hN0 : 0 < p.N := p.N_pos
  have hm0 : p.m0 = k := by simp only [Layer.LayerParams.m0, hβ, hk]
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog1 : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hlog0 : 0 < Real.log p.N := by linarith
  obtain ⟨-, bq⟩ := hc p hβ hN₁ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨bbz1, -⟩ := hb p hβ hN₂ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨-, -, -, bls, blo, bbd⟩ := hd p hβ hN₃ R K Nprev hR hGl hA j hj1 hjM t ht
  obtain ⟨-, bbe, btq, bst⟩ := he p hβ hN₄ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨-, btr⟩ := hf p hβ hN₆ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨-, brx⟩ := hg p hβ hN₇ R K Nprev hR hA j hj1 hjM t ht
  obtain ⟨⟨-, -, hOm, hPMOm⟩, -, -, -, -, -, -, -, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ :=
    hr p hβ R K Nprev hR hGl j hj1 hjM t ht
  have hxc : g.NodeOK (B.xc t) := hR.wf.node_ok t ht
  set Z := pieceFam Pr p R Nprev j
  set xc := B.xc t
  let O : ℕ → R2 → ℝ := fun i ↦ match i with
    | 0 => Def46r.FgO_quad B R p.N Z j t
    | 1 => Def46r.FgO_bilinearZero B R p.N Z j t
    | 2 => Def46r.FgO_leakSelf B Kop R p.N Z j t
    | 3 => Def46r.FgO_leakOlder B Kop R p.N Z j t
    | 4 =>
        fun x ↦ advect (fun y ↦ Def46r.vEx B Kop R p.N (Z j) t y -
          Def46r.vMf B R p.N (Z j) t y) (B.Om t) x -
              ((Def46r.vEx B Kop R p.N (Z j) t x - Def46r.vMf B R p.N (Z j) t x) 1 / B.rad t x) *
                B.Om t x
    | 5 => fun x ↦ advect (Def46r.vMf B R p.N (Z j) t) (fun y ↦ B.Om t y - B.PMOm p.M t y) x -
              (Def46r.vMf B R p.N (Z j) t x) 1 * (B.Om t x / B.rad t x - B.PMOmOverR p.M t x)
    | 6 => Def46r.FgO_transport B R p.N Z j t
    | 7 => Def46r.FgO_torqueRem B R p.N Z j t
    | 8 => Def46r.FgO_stretchRem B R p.N Z j t
    | 9 => Def46r.FgO_RX B R p.N Z j t
    | _ => fun _ ↦ 0
  have hdOm : ∀ x, DifferentiableAt ℝ (B.Om t) x :=
    fun x ↦ (hOm.differentiable (by simp)).differentiableAt
  have hdPM : ∀ x, DifferentiableAt ℝ (B.PMOm p.M t) x :=
    fun x ↦ (hPMOm.differentiable (by simp)).differentiableAt
  have hpd : ∀ (i : Fin 2) (x : R2), pd i (fun y ↦ B.Om t y - B.PMOm p.M t y) x =
      pd i (B.Om t) x - pd i (B.PMOm p.M t) x := by
    intro i x
    unfold pd
    rw [fderiv_fun_sub (hdOm x) (hdPM x)]
    rfl
  have hbrace : ∀ x, Def46r.FgO_brace B Kop R p.N Z j t x = O 4 x + O 5 x := by
    intro x
    simp only [O, Def46r.FgO_brace, advect, PiLp.sub_apply, hpd]
    ring
  have hsum : Def46r.FgO B Kop R p.N Z j t = fun x ↦ ∑ i ∈ Finset.range 10, O i x := by
    funext x
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    change Def46r.FgO B Kop R p.N Z j t x = O 0 x + O 1 x + O 2 x + O 3 x + O 4 x + O 5 x + O 6 x +
        O 7 x + O 8 x + O 9 x
    unfold Def46r.FgO
    rw [hbrace x]
    simp only [O]
    ring
  have hadm : ∀ i, Ring3D.AdmSrc g.r₀ (fun y ↦ O i (y - xc)) := by
    intro i
    have adm : ∀ {Q : R2 → ℝ}, ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧
        tsupport Q ⊆ Metric.closedBall 0 (2 * g.R₀) →
        Ring3D.AdmSrc g.r₀ (fun y ↦ Q (y - xc)) :=
      fun h ↦ FgParts_reg_ring_aux_adm g xc hxc _ h.1 (2 * g.R₀) le_rfl h.2.2
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact adm o1
    · exact adm o2
    · exact adm o3
    · exact adm o4
    · exact adm o5
    · exact adm o6
    · exact adm o7
    · exact adm o8
    · exact adm o9
    · exact adm o10
    · exact admSrc_const_zero g.r₀
  have bbz : velCnormRing g xc p.m0 (KN Kop xc (O 1)) ≤ ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
    have hv := hCK xc hxc (O 1) o2.1 o2.2.1 o2.2.2
    rw [← hm0] at hv
    set L := Real.log p.N
    set E := p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) with hE
    have hE0 : 0 < E := Real.rpow_pos_of_pos hN0 _
    have hr0 : 0 ≤ g.r₀⁻¹ := inv_nonneg.mpr g.r₀_pos.le
    have hr3P : g.r₀⁻¹ ^ 3 ≤ (p.gauge Cg) ^ 3 := pow_le_pow_left₀ hr0 hR.r0_gauge.2 3
    have hP3 : (p.gauge Cg) ^ 3 = L ^ (3 * Cg) := by
      change (Real.log p.N ^ Cg) ^ 3 = L ^ (3 * Cg)
      rw [← Real.rpow_mul_natCast hlog0.le]; push_cast; ring_nf
    have key : (CK : ℝ) * (C₂ * L ^ C₂ * g.r₀⁻¹ ^ 3 * E) ≤ p.N ^ (-(1 : ℝ)) := by
      have s1 : (CK : ℝ) * (C₂ * L ^ C₂ * g.r₀⁻¹ ^ 3 * E) ≤
          (CK : ℝ) * (|C₂| * L ^ C₂ * g.r₀⁻¹ ^ 3 * E) := by
        have : C₂ * L ^ C₂ * g.r₀⁻¹ ^ 3 * E ≤ |C₂| * L ^ C₂ * g.r₀⁻¹ ^ 3 * E := by
          have := le_abs_self C₂
          have : 0 ≤ L ^ C₂ * g.r₀⁻¹ ^ 3 * E := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_left this CK.coe_nonneg
      have s2 : (CK : ℝ) * (|C₂| * L ^ C₂ * g.r₀⁻¹ ^ 3 * E) ≤
          (CK : ℝ) * |C₂| * L ^ (C₂ + 3 * Cg) * E := by
        rw [Real.rpow_add hlog0, ← hP3]
        have : 0 ≤ (CK : ℝ) * |C₂| * L ^ C₂ * E := by positivity
        nlinarith
      have s3 : (CK : ℝ) * |C₂| * L ^ (C₂ + 3 * Cg) * E ≤ p.N ^ (3 / 4 : ℝ) * E :=
        mul_le_mul_of_nonneg_right (hN₉ p.N hN₉') hE0.le
      have s4 : p.N ^ (3 / 4 : ℝ) * E ≤ p.N ^ (-(1 : ℝ)) := by
        rw [hE, ← Real.rpow_add hN0]
        apply Real.rpow_le_rpow_of_exponent_le hN1
        linarith [p.β_pos]
      linarith
    calc velCnormRing g xc p.m0 (KN Kop xc (O 1))
        ≤ CK * Analysis.cnorm p.m0 (O 1) := hv
      _ ≤ CK * ENNReal.ofReal (C₂ * L ^ C₂ * g.r₀⁻¹ ^ 3 * E) := by gcongr; exact bbz1
      _ = ENNReal.ofReal ((CK : ℝ) * (C₂ * L ^ C₂ * g.r₀⁻¹ ^ 3 * E)) := by norm_num
      _ ≤ ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := ENNReal.ofReal_le_ofReal key
  have hV : ∀ i, ContDiffOn ℝ ∞ (KN Kop xc (O i)) (halfPlaneN g xc) :=
    fun i ↦ vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc (O i) (hadm i)
  have hKsum := (vDiff_ring_s_cyl_4_aux_p9_KN_sum hK xc O hadm 10).2
  have hvel := (vDiff_ring_s_cyl_4_aux_p9_vel_sum g xc p.m0 (fun i ↦ KN Kop xc (O i)) hV 9).2
  unfold velFormRing
  rw [hsum, hKsum]
  refine hvel.trans ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : 0 ≤ p.N ^ (-(1 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  have h2 : 0 ≤ p.N ^ (-(2 : ℝ)) := (Real.rpow_pos_of_pos hN0 _).le
  have h12 : 0 ≤ p.N ^ (-(1 / 2:ℝ)) / 10 := by positivity
  calc velCnormRing g xc p.m0 (KN Kop xc (O 0)) + velCnormRing g xc p.m0 (KN Kop xc (O 1)) +
        velCnormRing g xc p.m0 (KN Kop xc (O 2)) + velCnormRing g xc p.m0 (KN Kop xc (O 3)) +
        velCnormRing g xc p.m0 (KN Kop xc (O 4)) + velCnormRing g xc p.m0 (KN Kop xc (O 5)) +
        velCnormRing g xc p.m0 (KN Kop xc (O 6)) + velCnormRing g xc p.m0 (KN Kop xc (O 7)) +
        velCnormRing g xc p.m0 (KN Kop xc (O 8)) + velCnormRing g xc p.m0 (KN Kop xc (O 9))
      ≤ ENNReal.ofReal (p.N ^ (-(1 / 2:ℝ)) / 10) + ENNReal.ofReal (p.N ^ (-(1 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
          have b0 : velCnormRing g xc p.m0 (KN Kop xc (O 0)) ≤
              ENNReal.ofReal (p.N ^ (-(1 / 2:ℝ)) / 10) := bq
          have b2 : velCnormRing g xc p.m0 (KN Kop xc (O 2)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := bls
          have b3 : velCnormRing g xc p.m0 (KN Kop xc (O 3)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := blo
          have b4 : velCnormRing g xc p.m0 (KN Kop xc (O 4)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := bbd
          have b5 : velCnormRing g xc p.m0 (KN Kop xc (O 5)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := bbe
          have b6 : velCnormRing g xc p.m0 (KN Kop xc (O 6)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := btr
          have b7 : velCnormRing g xc p.m0 (KN Kop xc (O 7)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := btq
          have b8 : velCnormRing g xc p.m0 (KN Kop xc (O 8)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := bst
          have b9 : velCnormRing g xc p.m0 (KN Kop xc (O 9)) ≤
              ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := brx
          gcongr
    _ = ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10 + p.N ^ (-(1 : ℝ)) + 8 * p.N ^ (-(2 : ℝ))) := by
          rw [← ENNReal.ofReal_add h12 h1, ← ENNReal.ofReal_add (by positivity) h2,
            ← ENNReal.ofReal_add (by positivity) h2, ← ENNReal.ofReal_add (by positivity) h2,
            ← ENNReal.ofReal_add (by positivity) h2, ← ENNReal.ofReal_add (by positivity) h2,
            ← ENNReal.ofReal_add (by positivity) h2, ← ENNReal.ofReal_add (by positivity) h2,
            ← ENNReal.ofReal_add (by positivity) h2]
          ring_nf

/-- For `N ≥ 16` the two bounds add up to at most `N ^ (-1/2)`. -/
private theorem lemma48_ring_s_pot_9_aux_num {N : ℝ} (hN0 : 0 < N) (hN : 16 ≤ N) :
    (N ^ (-(1 : ℝ)) + 6 * N ^ (-(2 : ℝ))) +
      (N ^ (-(1 / 2 : ℝ)) / 10 + N ^ (-(1 : ℝ)) + 8 * N ^ (-(2 : ℝ)))
      ≤ N ^ (-(1 / 2 : ℝ)) := by
  set s := N ^ (-(1 / 2 : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hN0 _
  have hs2 : N ^ (-(1 : ℝ)) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hs4 : N ^ (-(2 : ℝ)) = s ^ 4 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hinv : N ^ (-(1 : ℝ)) ≤ 1 / 16 := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN
  rw [hs2] at hinv
  have hsle : s ≤ 1 / 4 := by nlinarith
  rw [hs2, hs4]
  nlinarith [pow_pos hs0 3, pow_pos hs0 4, pow_le_pow_left₀ hs0.le hsle 3]

/-- Lemma 4.8 on the ring. Past a threshold in `N`, for every piece `j ≤ M` the good force has swirl
`C^{m0}` norm plus velocity-form norm at most `N ^ (-1/2)`, and the force left by the last piece is
at most `N⁻¹` in the same norm, at every time of the stage. -/
theorem cnorm_good_forces_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ t ∈ Icc B.tIn B.τ,
        (∀ j ≤ p.M,
          Analysis.cnorm p.m0 (FgoodG Kop Pr p R Nprev j t) +
              velCnormRing g (B.xc t) p.m0
                (velFormRing Kop (B.xc t) (FgoodO Kop Pr p R Nprev j t)) ≤
            ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)))) ∧
        Analysis.cnorm p.m0 (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) +
            velCnormRing g (B.xc t) p.m0
              (velFormRing Kop (B.xc t) (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
  obtain ⟨N₁, ha⟩ := lemma48_a_ring g Kop hK Pr β Cg
  obtain ⟨N₂, hG⟩ := lemma48_ring_s_pot_9_aux_gamma g Kop hK Pr β Cg hCg
  obtain ⟨N₃, hO⟩ := lemma48_ring_s_pot_9_aux_omega g Kop hK Pr β Cg hCg
  obtain ⟨N₄, hh⟩ := cnorm_last_error_le_ring g Kop hK Pr β Cg hCg
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) 16, ?_⟩
  intro p hβ hN κ B R K Nprev hR hGl hA hRhat hNprev t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩, h16⟩ := hN
  have hN0 : 0 < p.N := p.N_pos
  refine ⟨fun j hjM ↦ ?_, hh p hβ hN₄ R K Nprev hR hA t ht⟩
  by_cases hj : j = 0
  · subst hj
    exact ha p hβ hN₁ R K Nprev hR hA hRhat hNprev t ht
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have eG : FgoodG Kop Pr p R Nprev j t =
        Def46r.FgG B Kop R p.N (pieceFam Pr p R Nprev j) j t := by
      funext x; simp [FgoodG, hj]
    have eO : FgoodO Kop Pr p R Nprev j t =
        Def46r.FgO B Kop R p.N (pieceFam Pr p R Nprev j) j t := by
      funext x; simp [FgoodO, hj]
    rw [eG, eO]
    have h1 := hG p hβ hN₂ R K Nprev hR hGl hA j hj1 hjM t ht
    have h2 := hO p hβ hN₃ R K Nprev hR hGl hA j hj1 hjM t ht
    have hx : 0 ≤ p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ)) := by positivity
    have hy : 0 ≤ p.N ^ (-(1 / 2 : ℝ)) / 10 + p.N ^ (-(1 : ℝ)) + 8 * p.N ^ (-(2 : ℝ)) := by
      positivity
    calc Analysis.cnorm p.m0 (Def46r.FgG B Kop R p.N (pieceFam Pr p R Nprev j) j t) +
          velCnormRing g (B.xc t) p.m0
            (velFormRing Kop (B.xc t) (Def46r.FgO B Kop R p.N (pieceFam Pr p R Nprev j) j t))
        ≤ ENNReal.ofReal (p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ))) +
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10 + p.N ^ (-(1 : ℝ)) + 8 * p.N ^ (-(2 : ℝ))) :=
            add_le_add h1 h2
      _ = ENNReal.ofReal ((p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ))) +
          (p.N ^ (-(1 / 2 : ℝ)) / 10 + p.N ^ (-(1 : ℝ)) +
            8 * p.N ^ (-(2 : ℝ)))) := (ENNReal.ofReal_add hx hy).symm
      _ ≤ ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (lemma48_ring_s_pot_9_aux_num hN0 h16)

end EulerBlowup.Ring.Layer
